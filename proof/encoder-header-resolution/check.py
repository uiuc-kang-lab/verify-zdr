#!/usr/bin/env python3
"""Replay the verified argmax law, finite calibration, and selected encoder's exact decoder."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import calibration

HERE = Path(__file__).resolve().parent
PARENTS = {
    "proof/native-encoder-access/evidence.json":"93fb75a9e53f41a6e8146fb5082c700e614bdb95921f9948042969c32b1d220d",
    "proof/request-header-source-view/evidence.json":"fbe5402a6265f6ba5ff85c38948200c71a322c1d0702522ab4cc0a3be0c7e0ce",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus, work):
    source = HERE/"resolution.rs"
    text = source.read_text()
    run = [str(verus),"--no-cheating","--num-threads","1","--triggers-mode","silent","--crate-type","lib"]
    result = subprocess.run([*run,source],cwd=work,capture_output=True,text=True,check=True)
    count = int(re.search(r"verification results:: (\d+) verified, 0 errors", result.stdout+result.stderr)[1])
    changes = {
        "minimize_in_one_observation":("if row.last() >= credit(earlier, k)","if row.last() <= credit(earlier, k)"),
        "replace_best_by_last_cell":("capacity(rows.drop_last()) + credit(rows.last(),argmax(rows.last()))",
                                    "capacity(rows.drop_last()) + credit(rows.last(),rows.last().len() as int - 1)"),
        "round_closed_right_edge_up":("if lo <= n-1 < hi {1nat}", "if lo <= n-1 <= hi {1nat}"),
        "shift_native_tail_offset":("(residue + 215 + i)/g == q <==>","(residue + 216 + i)/g == q <==>"),
        "use_last_excluded_ticket":("lo <= smaller(n as int,hi)-1 < hi,", "lo <= smaller(n as int,hi) < hi,"),
    }
    for label,(a,b) in changes.items():
        require(text.count(a)==1,"unexpected mutation location: "+label)
        mutant=work/"negative.rs"
        mutant.write_text(text.replace(a,b))
        result=subprocess.run([*run,mutant],cwd=work,capture_output=True,text=True)
        output=result.stdout+result.stderr
        require(result.returncode!=0 and "postcondition not satisfied" in output,label+" did not fail semantically")
    return count,list(changes)


def replay_witnesses(root, verus, work, native):
    src=root/"proof/native-encoder-access/decode.rs"
    require(digest(src)==native["inputs_sha256"]["proof/native-encoder-access/decode.rs"],"different original decoder")
    exe=work/"selected_decoder"
    result=subprocess.run([verus,"--no-cheating","--num-threads","1","--triggers-mode","silent",
                           "--compile","-o",exe,src],cwd=work,capture_output=True,text=True,check=True)
    require("verification results:: 4 verified, 0 errors" in result.stdout+result.stderr,"different parent proof")
    rows=[]
    # Include both sides of third-byte, cache-line and page boundaries and both
    # admissible ends. Raw addresses are synthetic observation inputs here.
    for i in (0,1,40,41,255,256,3880,3881,4095,4096,8191):
        base=0x2000
        public=(base,0x56c474,0x56c478,base+215+i,16)
        word=subprocess.check_output([exe,*map(str,public)],text=True).strip()
        require(word==(256+i).to_bytes(4,"big").hex(),"compiled original decoder disagrees")
        rows.append([i,word])
    return rows


def check(root,verus,work):
    for p,h in PARENTS.items():
        require(digest(root/p)==h,"different parent: "+p)
    native=json.loads((root/next(iter(PARENTS))).read_bytes())
    require(native["scope"]["deployed_client_view_delivered"] is None and native["scope"]["prompt_bytes"]==[0,16384],
            "different scope of native observation")
    header=json.loads((root/"proof/request-header-source-view/evidence.json").read_bytes())
    require(header["scope"]["private_draw_bits"]==13 and header["vectors"]["private_choices"]==8192
            and header["inputs_sha256"]["proof/request-header-source-view/law.rs"] ==
                digest(root/"proof/request-header-source-view/law.rs"), "different private menu")
    require(native["parents_sha256"]["proof/request-header-source-view/evidence.json"] ==
            PARENTS["proof/request-header-source-view/evidence.json"], "native article uses a different menu")
    tools=native["strict_tools_sha256"]
    require(digest(verus)==tools["verus"] and all(digest(verus.parent/k)==v for k,v in tools.items()),
            "different verifier or solver")
    obligations,negatives=verify(verus,work)
    cases=calibration.all_cases()
    ref=[(8192,8192),(7479,129),(727,3)]
    require([(rows[0]["third_hits"],rows[0]["full_hits"]) for rows in cases.values()]==ref,
            "different base-aligned optimum")
    outcomes={k:{field:[min(row[field] for row in rows),max(row[field] for row in rows)]
                 for field in ("distinct_releases","third_hits","full_hits")} for k,rows in cases.items()}
    files=[*HERE.glob("*.py"),HERE/"resolution.rs",HERE/"README.md"]
    src={f"proof/encoder-header-resolution/{file.name}":digest(file) for file in files}
    for path in ("proof/request-header-source-view/law.rs","proof/native-encoder-access/decode.rs"):
        src[path]=digest(root/path)
    return {
        "schema":"encoder-header-resolution-v1","parents_sha256":PARENTS,
        "inputs_sha256":src,"tools_sha256":tools,"images":native["images"],"strict_obligations":obligations,
        "semantic_controls":negatives,"residues":cases,"summary":outcomes,
        "public_decoder_witnesses":replay_witnesses(root,verus,work,native),
        "scope":{"independent_base_required":True, "known_base_residue":True,"base_alignment":16,
                 "granularities":[1,64,4096],"private_choice_count":8192,"private_prompt_bytes":[223,8414],
                 "public_information":"coarsened prefix and tail locations of this completed encoder, fixed tail site and width",
                 "timing_or_other_auxiliary_information_included":False,"all_aligned_residues":True,
                 "one_four_byte_guess_attains_both_optima":True,"live_attestation":False,
                 "deployment_projection":None,"deployment_probability":None},
    }


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root",type=Path,default=HERE.parents[1])
    cli.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--write",action="store_true")
    a=cli.parse_args()
    if not a.verus:
        cli.error("supply the pinned Verus executable")
    with tempfile.TemporaryDirectory() as d:
        r=check(a.root.resolve(),a.verus.resolve(),Path(d))
    data=json.dumps(r,sort_keys=True,indent=2)+"\n"
    if a.write:
        (HERE/"evidence.json").write_text(data)
    else:
        require((HERE/"evidence.json").read_text()==data,"different encoder resolution receipt")
    print(json.dumps({"strict":r["strict_obligations"],"mutations":len(r["semantic_controls"]),
                      "summary":r["summary"]},sort_keys=True))


if __name__=="__main__":
    main()
