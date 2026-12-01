"""Recompute the literal scores in the twelve P01Details endpoints with two integer sine evaluations."""
import argparse
import json
import re
import runpy
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

TARGETS = {
    "1/2": "0.15595780", "3/4": "0.15504606", "5/4": "0.15186000", "11/8": "0.15069717",
    "23/16": "0.15005285", "291/200": "0.14984238", "3/2": "0.14936727", "7/4": "0.14625674",
    "2": "0.14271834", "3": "0.12808079", "5": "0.10637950", "10": "0.07902405",
}


def check(item):
    z, project = item
    e = runpy.run_path(str(project/"audit/f09_quadrature.py"))
    evaluate = e["evaluate"]
    key = "J"+z.replace("/", "d")
    upper = z!="291/200"
    target = Q(TARGETS[z])
    source = project/"P01Details"/("PaperTable"+key+".lean")
    text = source.read_text(encoding="utf-8")
    nums = re.search(r"private def scores[^\n]*?#\[([\d, ]+)\]",text)
    if not nums:
        raise ValueError(f"{source}: no checked score array")
    scores = [int(s) for s in nums[1].split(",")]
    check_target = f"(target:=({target.numerator}/{target.denominator}:ℚ))"
    if check_target not in text:
        raise ValueError(f"{source}: target differs from eight-decimal paper endpoint")
    slot="witness" if upper else "opposite"
    evaluate.__globals__["NODES"][slot]=(z,str(target))
    methods={"sine_table":e["table_lookup"](project/"Shellsort/F09CertificateSinTableData.lean"),
             "half_angle":lambda i:e["sin_grid"](16,i)}
    result={}
    for name,sine in methods.items():
        data=evaluate(slot,8,sine)
        total=0
        min_slack=None
        for row,score,(t,wt) in zip(data["rows"],scores,e["xs"](upper),strict=True):
            slack=score*e["M"]*e["S"]-row["rowValue"]*e["SCORE_SCALE"]
            if not upper:
                slack=-slack
            if slack<0 or row["t"]!=t:
                raise ValueError(f"{source.name} {name} fails at row {row['i']}")
            total+=wt*score
            min_slack=slack if min_slack is None else min(min_slack,slack)
        bound=Q(4*e["S"]*total,e["NORMALIZER_BOX"][0 if upper else 1]*e["M"]*e["SCORE_SCALE"])
        margin=target-bound if upper else bound-target
        if margin<=0:
            raise ValueError(f"{source.name} fails its target with {name}")
        result[name]=dict(score_total=total,bound=str(bound),margin=str(margin),minimum_integer_row_slack=min_slack)
    print(f"Recomputed {key}, {len(scores)} rows by both methods",flush=True)
    return key,dict(z=z,target=str(target),upper=upper,rows=len(scores),methods=result)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--project",type=Path,default=Path.cwd())
    cli.add_argument("--output",type=Path,required=True)
    cli.add_argument("--jobs",type=int,default=3)
    opts=cli.parse_args()
    with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
        checked=dict(pool.map(check,((z,opts.project.resolve()) for z in TARGETS)))
    if len(checked)!=12 or sum(n["rows"] for n in checked.values())!=1537:
        raise ValueError("Incomplete published endpoint set")
    opts.output.parent.mkdir(parents=True,exist_ok=True)
    opts.output.write_text(json.dumps(checked,indent=2,sort_keys=True)+"\n",encoding="utf-8",newline="\n")


if __name__=="__main__":
    main()
