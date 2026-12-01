"""Check the paper entry points and optionally replay their entire union in an empty Lean kernel."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def export_fingerprint(path):
    digest = hashlib.sha256()
    theorems = 0
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"thm":'):
                theorems += 1
    if not theorems:
        raise ValueError("No theorem declarations in the lean4export 3.1 stream")
    return digest.hexdigest(), theorems


def source_sha256(path):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def lake(*args, **kwargs):
    return subprocess.run(["lake", *args], cwd=PROJECT, check=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=("paper", "estimates"), default="paper")
    parser.add_argument("--fresh", action="store_true", help="Use leanexport and leanchecker --from-export")
    parser.add_argument("--receipt", type=Path, help="Write the checked roots and export fingerprint")
    options = parser.parse_args()
    module, verify_name = {
        "paper": ("P01Proofs", "VerifyPaper.lean"),
        "estimates": ("P01Details.PaperEstimates", "VerifyEstimates.lean"),
    }[options.group]
    verify = HERE / verify_name
    roots = re.findall(r"^#print axioms (\S+)$", verify.read_text(encoding="utf-8"), re.MULTILINE)
    if not roots or len(roots) != len(set(roots)):
        raise ValueError("VerifyPaper.lean must contain distinct theorem roots")
    lake("build", module)
    checked = lake("env", "lean", str(verify), capture_output=True, encoding="utf-8").stdout
    for root in roots:
        match = re.search(r"^'" + re.escape(root) + r"' depends on axioms: \[([^\]]*)\]", checked, re.MULTILINE)
        if not match:
            if f"'{root}' does not depend on any axioms" not in checked:
                raise ValueError(f"Missing axiom report for {root}")
        elif set(filter(None, map(str.strip, match[1].split(",")))) - AXIOMS:
            raise ValueError(f"Unexpected axioms for {root}: {match[1]}")
    print(f"Verified {len(roots)} theorem roots", flush=True)
    if options.group == "paper":
        sources = [PROJECT / "P01Proofs.lean", *(PROJECT / "P01Proofs").glob("*.lean")]
    else:
        sources = sorted(source for source in (PROJECT / "P01Details").glob("*.lean")
                         if not source.name.startswith("PaperTable"))

    result = {
        "lean": lake("env", "lean", "--version", capture_output=True, encoding="utf-8").stdout.strip(),
        "roots": roots, "allowed_axioms": sorted(AXIOMS),
        "source_hash_normalization": "UTF-8 source bytes with LF line endings",
        "lake_manifest_sha256": source_sha256(PROJECT / "lake-manifest.json"),
        "review_sha256": source_sha256(verify),
        "sources_sha256": {s.relative_to(PROJECT).as_posix(): source_sha256(s) for s in sorted(sources)},
        "checks": ["Lake build", "transitive axiom audit"],
    }
    if options.fresh:
        with tempfile.TemporaryDirectory(prefix="p01-paper-") as name:
            export = Path(name) / "paper.ndjson"
            with export.open("wb") as out:
                lake("env", "leanexport", module, "--", *roots, stdout=out)
            print(f"Exported {export.stat().st_size:,} bytes", flush=True)
            lake("env", "leanchecker", "--from-export", str(export))
            result["checks"].append("Lean kernel from empty environment")
            result["export_bytes"] = export.stat().st_size
            result["export_sha256"], result["exported_theorem_declarations"] = export_fingerprint(export)
            print("Fresh Lean kernel accepted the complete paper export", flush=True)
    if options.receipt:
        options.receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
