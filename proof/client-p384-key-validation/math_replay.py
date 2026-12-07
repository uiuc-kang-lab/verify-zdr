"""Join the existing numeric SEC 1 and Montgomery relations to the selected group."""

import hashlib
import importlib.util
from pathlib import Path
import re
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent


def prove(args):
    # The stock group replay requires the original ring, elliptic group and
    # cardinality proofs, not a supplied group-order axiom.
    sys.path[:0] = [
        str(PROOF / "client-p384-equation"),
        str(PROOF / "client-p384-point-double"),
    ]
    path = PROOF / "client-p384-sec1-math/replay.py"
    spec = importlib.util.spec_from_file_location("key_validation_group_replay", path)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    source = (PROOF / "client-p384-affine/affine.ml").read_text()
    names = ("P384_MONT_UNIT",)
    decode = [
        re.search(rf"^let {n} = .*?;;", source, re.S | re.M).group() for n in names
    ]
    sec1 = (
        (PROOF / "client-p384-sec1-math/curve.ml").read_text().split("(* Fermat at")[0]
    )
    article = "\n".join([sec1, *decode, (HERE / "validation.ml").read_text()])
    exports = ["VALID_KEY_DECODE_ONE", "VALID_KEY_DECODE_BOTH", "VALID_KEY_ORDER"]
    with (
        patch.object(runner, "article", lambda: article),
        patch.object(runner, "THEOREMS", exports),
        patch.object(runner, "MARK", "P384_KEY_VALIDATION_CLOSED"),
    ):
        result = runner.run(args)
    return {
        "article_sha256": hashlib.sha256(article.encode()).hexdigest(),
        "closed": exports,
        "stock_replay": result,
    }
