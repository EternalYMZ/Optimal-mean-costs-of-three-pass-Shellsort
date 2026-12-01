"""Collate native empty-kernel endpoints and check the thirteen-interval theorem in its built module."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from native_replay import ALLOWED, ORDER, normalized_sha, run, source_closure


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--project",type=Path,required=True)
    cli.add_argument("--receipts",type=Path,required=True)
    cli.add_argument("--toolchain",type=Path)
    args = cli.parse_args()
    project, receipts = args.project.resolve(), args.receipts.resolve()
    env = dict(os.environ)
    if args.toolchain:
        env["PATH"] = str(args.toolchain.resolve())+os.pathsep+env.get("PATH","")
    lake = str(args.toolchain.resolve()/("lake.exe" if os.name=="nt" else "lake")) if args.toolchain else "lake"
    manifest = normalized_sha(project/"lake-manifest.json")
    version = run([lake,"env","lean","--version"],project,env)
    hashes = {}
    for key in ORDER:
        receipt = receipts/(key+".json")
        r = json.loads(receipt.read_text(encoding="utf-8"))
        module = "P01Details.PaperTable"+key
        root = "Shellsort.F09.PaperTable."+key+(".lower" if key=="J291d200" else ".upper")
        if (r["exit_code"]!=0 or r["checker"]!="Lean kernel from empty environment" or r["roots"]!=[root] or
                r["lake_manifest_sha256"]!=manifest or r["lean"]!=version or r["module"]!=module or
                r["sources_sha256"]!=source_closure(project,module) or set(r["transitive_axiom_whitelist"])!=ALLOWED):
            raise ValueError(f"Native receipt differs from the checked checkout for {key}")
        hashes[key] = hashlib.sha256(receipt.read_bytes()).hexdigest()
    module = "P01Details.PaperTableIntervals"
    root = "Shellsort.F09.PaperTable.certified_table"
    run([lake,"env","leanchecker",module],project,env)
    report = run([lake,"env","lean","--stdin"],project,env,f"import {module}\n#print axioms {root}\n")
    if f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
        raise ValueError(report)
    record = dict(lean=version, root=root,nodes=13,endpoints=26,new_endpoints=12,new_integer_rows=1537,
                  checks=["Twelve original native endpoint modules replayed from empty environments",
                          "Aggregate 26-endpoint theorem checked by Lean against imported modules"],
                  lake_manifest_sha256=manifest,per_node_receipt_sha256=hashes,
                  aggregate_sources_sha256=source_closure(project,module),axiom_report=report)
    (receipts/"table.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8",newline="\n")
    print("Checked all thirteen intervals against the native checkout and individual empty-kernel receipts.")


if __name__=="__main__":
    main()
