"""Replay the twelve complementary P01Details table endpoints from a P01 Git checkout.

Run "lake build P01Details" and then invoke this script with --project and --output.
With --wait-built, replay each endpoint as soon as its Lake build has finished.
Only the Python standard library, Git, Lake, leanexport and leanchecker are used.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

ORDER = "J1d2 J3d4 J5d4 J11d8 J23d16 J291d200 J3d2 J7d4 J2 J3 J5 J10".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def normalized_sha(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def checkout_revision(project, env):
    """A ZIP member can be unpacked inside another Git tree; only report its own HEAD."""
    if not (project/".git").exists():
        return None
    try:
        top = subprocess.run(["git","rev-parse","--show-toplevel"],cwd=project,env=env,
                             capture_output=True,text=True,check=False)
        if top.returncode or not Path(top.stdout.strip()).samefile(project):
            return None
        head = subprocess.run(["git","rev-parse","HEAD"],cwd=project,env=env,
                              capture_output=True,text=True,check=False)
        return head.stdout.strip() if head.returncode==0 else None
    except (FileNotFoundError,OSError):
        return None


def mathlib_revision(project,env):
    lock=json.loads((project/"lake-manifest.json").read_text(encoding="utf-8"))
    revisions=[p.get("rev") for p in lock["packages"] if p.get("name")=="mathlib"]
    if len(revisions)!=1 or not isinstance(revisions[0],str) or not re.fullmatch(r"[0-9a-f]{40}",revisions[0]):
        raise ValueError("The Lake manifest must give a single pinned mathlib revision")
    actual=checkout_revision(project/".lake/packages/mathlib",env)
    if actual is not None and actual!=revisions[0]:
        raise ValueError("The mathlib checkout differs from the Lake manifest")
    return revisions[0]


def run(args, cwd, env, input_text=None):
    proc = subprocess.run(args,cwd=cwd,env=env,input=input_text,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}")
    return proc.stdout.strip()


def source_closure(project, module):
    sources = {}

    def visit(name):
        rel = name.replace(".", "/") + ".lean"
        path = project / rel
        if rel in sources or not path.is_file():
            return
        sources[rel] = normalized_sha(path)
        text = path.read_text(encoding="utf-8-sig")
        for match in re.finditer(r"^(?:(?:public|private|meta|all)\s+)*import\s+([\w.'\s]+?)\s*(?:--[^\n]*|)$",text,re.M):
            for imported in match[1].split():
                visit(imported)

    visit(module)
    return dict(sorted(sources.items()))


def replay(key, project, output, env, lake, version, mathlib):
    module = "P01Details.PaperTable"+key
    root = "Shellsort.F09.PaperTable."+key+(".lower" if key=="J291d200" else ".upper")
    sources = source_closure(project,module)
    prefix = "P01Details/PaperTable"+key+"Rows"
    if sum(path.startswith(prefix) for path in sources) != (17 if key=="J291d200" else 16):
        raise ValueError(f"{module}: missing row modules in transitive source fingerprint")
    if "Shellsort/F09CertificateRows.lean" not in sources:
        raise ValueError(f"{module}: shared quadrature proof absent from source fingerprint")
    manifest_hash = normalized_sha(project/"lake-manifest.json")
    dest = output / (key+".json")
    if dest.is_file():
        old = json.loads(dest.read_text(encoding="utf-8"))
        if (old.get("sources_sha256")==sources and old.get("module")==module and old.get("roots")==[root]
                and old.get("lake_manifest_sha256")==manifest_hash and old.get("lean")==version
                and old.get("mathlib")==mathlib and old.get("exit_code")==0):
            return
    ax = run([lake,"env","lean","--stdin"],project,env,f"import {module}\n#print axioms {root}\n")
    found = re.search(re.escape("'"+root+"' depends on axioms: [")+r"([^\]]+)\]",ax)
    if not found or set(part.strip() for part in found[1].split(",")) != ALLOWED:
        raise RuntimeError(f"{root}: unexpected transitive axiom report: {ax}")
    started = time.monotonic()
    with TemporaryDirectory(prefix=key+"-",dir=output) as folder:
        stream=Path(folder)/"node.ndjson"
        with stream.open("wb") as out:
            subprocess.run([lake,"env","leanexport",module,"--",root],cwd=project,env=env,stdout=out,check=True)
        size = stream.stat().st_size
        print(f"Checking {root} from empty environment ({size:,} bytes)",flush=True)
        message = run([lake,"env","leanchecker","--from-export",str(stream)],project,env)
        if "Lean default kernel accepts the solution" not in message:
            raise RuntimeError(f"{module}: missing kernel acceptance: {message}")
        digest = hashlib.sha256()
        theorem_count=0
        with stream.open("rb") as fp:
            for line in fp:
                digest.update(line)
                if line.startswith(b'{"thm":'):
                    theorem_count+=1
        if theorem_count == 0:
            raise RuntimeError(f"{module}: no theorem declarations in the export")
        rec = dict(lean=version,module=module,roots=[root],base_project=checkout_revision(project,env),
                   mathlib=mathlib,lake_manifest_sha256=manifest_hash,checker="Lean kernel from empty environment",
                   invocation="lake env leanchecker --from-export node.ndjson",exit_code=0,output=message,
                   export_sha256=digest.hexdigest(),export_bytes=size,exported_theorem_declarations=theorem_count,
                   collected_project_sources=len(sources),source_hash_normalization="UTF-8 source bytes with LF line endings",
                   sources_sha256=sources,transitive_axiom_whitelist=sorted(ALLOWED),axiom_report=ax,
                   elapsed_seconds=round(time.monotonic()-started,1))
        tmp=output/(key+".json.tmp")
        tmp.write_text(json.dumps(rec,indent=2)+"\n",encoding="utf-8",newline="\n")
        tmp.replace(dest)
        print(f"Accepted {root}: {theorem_count:,} theorems, {rec['elapsed_seconds']} s",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project",type=Path,default=Path.cwd())
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--toolchain",type=Path,help="directory containing Lake and the export/checker tools")
    parser.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    parser.add_argument("--build",action="store_true",help="first build P01Details from this checkout with Lake")
    parser.add_argument("--concurrency-file",type=Path,help="optional file with the current simultaneous node limit (1-4)")
    parser.add_argument("--wait-built",action="store_true",help="watch Lake node traces during a separate build")
    parser.add_argument("keys",nargs="*",choices=None)
    args = parser.parse_args()
    project, output = args.project.resolve(), args.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ)
    if args.toolchain:
        env["PATH"]=str(args.toolchain.resolve())+os.pathsep+env.get("PATH","")
    lake = str(args.toolchain.resolve()/("lake.exe" if os.name=="nt" else "lake")) if args.toolchain else "lake"
    if args.build:
        subprocess.run([lake,"build","P01Details"],cwd=project,env=env,check=True)
    version = run([lake,"env","lean","--version"],project,env)
    mathlib = mathlib_revision(project,env)
    pending=list(args.keys or ORDER)
    if len(set(pending))!=len(pending) or any(x not in ORDER for x in pending):
        parser.error("Duplicate or unknown quadrature node")
    active={}
    with ThreadPoolExecutor(max_workers=4) as pool:
        while pending or active:
            for future,key in list(active.items()):
                if future.done():
                    future.result()
                    del active[future]
            limit=args.jobs
            if args.concurrency_file and args.concurrency_file.is_file():
                limit=int(args.concurrency_file.read_text(encoding="utf-8-sig").strip())
                if not 1<=limit<=4:
                    raise ValueError("Concurrency-file value must be 1 through 4")
            for key in list(pending):
                if len(active)>=limit:
                    break
                source=project/"P01Details"/("PaperTable"+key+".lean")
                basename=project/".lake/build/lib/lean/P01Details"/("PaperTable"+key)
                trace=basename.with_suffix(".trace")
                if not source.is_file():
                    raise FileNotFoundError(source)
                if (not basename.with_suffix(".olean").is_file() or not trace.is_file()
                        or trace.stat().st_mtime_ns<source.stat().st_mtime_ns):
                    if args.wait_built:
                        continue
                    raise RuntimeError(f"{key} must be built with lake build P01Details first")
                active[pool.submit(replay,key,project,output,env,lake,version,mathlib)]=key
                pending.remove(key)
            if active or pending:
                time.sleep(2)


if __name__=="__main__":
    main()
