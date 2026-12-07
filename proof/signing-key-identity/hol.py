"""Extend the pinned SEC 1 kernel article with the byte-identity corollaries."""

import argparse
import hashlib
import json
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
for dependency in ("client-p384-sec1-math", "client-p384-equation", "client-p384-point-double"):
    sys.path.append(str(HERE.parent / dependency))
import replay

THEOREMS = (
    "SIGNING_KEY_PREFIX_BE",
    "SIGNING_KEY_SOURCE_COMPRESSED",
    "SIGNING_KEY_SOURCE_UNCOMPRESSED",
    "SIGNING_KEY_CRITERION",
    "SIGNING_KEY_BYTES_DECODE",
    "SIGNING_KEY_BYTES_INJECTIVE",
    "SIGNING_KEY_255_REJECTS",
    "SIGNING_KEY_DECODE_PRESERVED",
    "SIGNING_KEY_OBSERVER",
)
MARK = "P384_SIGNING_KEY_IDENTITIES_CHECKED"


def run(args):
    parent = replay.article()
    receipt = json.loads((HERE.parent / "client-p384-sec1-math/evidence.json").read_bytes())
    if hashlib.sha256(parent.encode()).hexdigest() != receipt["hol"]["article_sha256"]:
        raise ValueError("different stock SEC 1 article")
    local = (HERE / "identity.ml").read_text()
    for theorem in THEOREMS:
        begin = "let " + theorem + " = prove"
        if local.count(begin) != 1:
            raise ValueError("ambiguous local kernel theorem " + theorem)
        local = local.replace(begin, 'prerr_endline "Checking ' + theorem + '";;\n' + begin)
    body = (
        parent
        + "\n"
        + local
        + "\nList.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then "
    )
    body += 'failwith "open identity theorem"; print_thm th) [' + ";".join(THEOREMS) + "];;\n"
    body += 'Hol_lib.check_axioms ();; print_endline "' + MARK + '";;\n'
    with (
        patch.object(replay, "article", lambda: body),
        patch.object(replay, "MARK", MARK),
        patch.object(replay, "THEOREMS", list(THEOREMS)),
    ):
        return replay.run(args)


def options(parser):
    parser.add_argument("--hol", type=Path, required=True)
    parser.add_argument("--hol-fifo", type=Path)
    parser.add_argument("--hol-shared", type=Path)
    parser.add_argument("--hol-include", type=Path, action="append", default=[])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    print(json.dumps(run(parser.parse_args()), sort_keys=True))
