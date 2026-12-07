#!/usr/bin/env python3
"""Replay delegated certificate and report origin with the pinned CryptoVerif."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOL = ROOT / ".tools/formal/cryptoverif2.13/cryptoverif"
BINARY_SHA = "fe0b1a402eb48e7a7b9f3a6fe665a76fa8d92f98c297857e4b04a4ef7f7338d4"
LIB_SHA = "70789e037bcecdfd0ea40c410b1cc2ac519d87bb7c80b790c2b0ffc091d5dbff"
PARENTS = {
    "proof/signed-report/issuance.cv": "f55d980866994ca6a28ab666733adcfe6d5d6bc64559ae9a4cd77f7ec53abeba",
    "proof/client-certificate-links/evidence.json": "c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc",
}

PATH_EVENT = (
    "forall m, d, c: bitstring, l, i: pkey; event(accepted(i, c, l, d, m)) ==> "
)
CLOSED_EVENTS = "event(root_authorized(i, c)) && event(ca_authorized(i, l, d)) && event(reported(l, m))"
EXTERNAL_EVENTS = (
    "event(external_root_grant(i, c)) || (event(root_authorized(i, c)) && "
    "(event(external_ca_grant(i, l, d)) || (event(ca_authorized(i, l, d)) && event(reported(l, m)))))"
)
QUERIES = {
    "closed": PATH_EVENT + "(" + CLOSED_EVENTS + ")",
    "external": PATH_EVENT + "(" + EXTERNAL_EVENTS + ")",
    "registry": "event(missing_signed_input) ==> false",
    "replay": "event(rejected_honest_path) ==> false",
}
BOUNDS = {
    "closed": "Psha384(time_9) + Psha384(time_8) + #leaf * Psign(time_7, Nreport) + Psha384(time_6) + "
    "(Nca + #leaf + #leaf * Nca) * Pkeycoll + Psha384(time_5) + Nca * Psign(time_4, Nleaf * Ncaissue) + "
    "Psha384(time_3) + Psha384(time_2) + Psign(time_1, #certify_ca)",
    "external": "(5 * Nca + 5 * #leaf + 5 * #leaf * Nca + 5 * Nca * Ncheck + #leaf * Ncheck) * Pkeycoll + "
    "Psha384(time_9) + Psha384(time_8) + #leaf * Psign(time_7, Nreport) + Psha384(time_6) + Psha384(time_5) + "
    "Nca * Psign(time_4, Nleaf * Ncaissue + Nexternalleaf) + Psha384(time_3) + Psha384(time_2) + "
    "Psign(time_1, Nexternalca + #certify_ca)",
    "registry": "Psha384(time_3) + Psha384(time_2) + Nkey * Psign(time_1, Nissue) + 4 * Nkey^2 * Pkeycoll",
    "replay": "0",
}
CONTROLS = (
    ("root-enrollment", "closed", "if authorized_child(ip,c) then", "if true then"),
    (
        "intermediate-enrollment",
        "closed",
        "if authorized_child(lp,d) then",
        "if true then",
    ),
    (
        "exact-report",
        "closed",
        "event reported(lp,m);",
        "event reported(lp,other_input);",
    ),
    (
        "external-root-subject",
        "external",
        "external_root_grant(subject(external_c),external_c);",
        "external_root_grant(root,external_c);",
    ),
    (
        "external-intermediate-subject",
        "external",
        "external_ca_grant(ip,subject(external_d),external_d);",
        "external_ca_grant(ip,ip,external_d);",
    ),
    (
        "registry-history",
        "registry",
        "insert history(signer,raw);",
        "insert history(signer,other_input);",
    ),
    (
        "replay-decision",
        "replay",
        "let replayed=valid_path(hk,pkgen(r),c,cs,d,ds,report_bytes,ms) in",
        "let replayed=false in",
    ),
    (
        "actual-parent-key",
        "replay",
        "check(H(hk,d),subject(c),ds)",
        "check(H(hk,d),root,ds)",
    ),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def model(game):
    parts = ["pki.cvl"]
    if game in ("closed", "external"):
        parts.extend(["issuers.cvl", game + ".cv", "delegation.cv"])
    else:
        parts.append(game + ".cv")
    return "".join((HERE / name).read_text() for name in parts)


def run(tool, library, directory, name, source):
    path = directory / (name + ".cv")
    path.write_text(source)
    args = [tool, "-lib", library.with_suffix(""), path.name]
    result = subprocess.run(
        args, cwd=directory, capture_output=True, text=True, check=True, timeout=120
    )
    output = result.stdout
    require(
        not result.stderr and "Error:" not in output,
        "unexpected CryptoVerif diagnostic in " + name,
    )
    return output


def check_result(game, source, log):
    expected = "RESULT Proved " + QUERIES[game]
    if BOUNDS[game] != "0":
        expected += " up to probability " + BOUNDS[game]
    results = [
        line
        for line in log.splitlines()
        if line.startswith("RESULT ") and not line.startswith("RESULT time_")
    ]
    require(
        results == [expected] and "All queries proved." in log,
        "unexpected result or bound for " + game,
    )
    times = re.findall(r"^RESULT (time_\d+) = (.+)$", log, re.M)
    required_times = set(re.findall(r"time_\d+", BOUNDS[game]))
    require(
        len(times) == len(required_times) and set(dict(times)) == required_times,
        "missing time definition for " + game,
    )
    result = dict(
        query=QUERIES[game],
        bound=BOUNDS[game],
        time_definitions=dict(times),
        model_sha256=digest(source.encode()),
        transcript_sha256=digest(log.encode()),
    )
    if game == "replay":
        normalized = [
            name
            for name in ("enrollment", "initial", "replayed")
            if name + ": bool <- true;" in log
        ]
        require(len(normalized) == 3, "incomplete honest replay trace")
        result["normalized_true"] = normalized
    return result


def verify(tool, library):
    tool = tool.resolve()
    library = library.resolve()
    require(digest(tool.read_bytes()) == BINARY_SHA, "different CryptoVerif executable")
    require(digest(library.read_bytes()) == LIB_SHA, "different CryptoVerif library")
    version = subprocess.check_output([tool, "-help"], text=True).splitlines()[0]
    require(version.startswith("Cryptoverif 2.13."), "different CryptoVerif version")
    for name, value in PARENTS.items():
        require(
            digest((ROOT / name).read_bytes()) == value, "different predecessor " + name
        )
    paths = [
        Path(__file__).resolve(),
        *sorted(HERE.glob("*.cv")),
        *sorted(HERE.glob("*.cvl")),
    ]
    results = {}
    controls = {}
    with tempfile.TemporaryDirectory(prefix="certified-signing-game-") as temp:
        directory = Path(temp)
        for game in QUERIES:
            source = model(game)
            log = run(tool, library, directory, game, source)
            results[game] = check_result(game, source, log)
        for name, game, old, new in CONTROLS:
            src = model(game)
            require(src.count(old) == 1, "ambiguous semantic control " + name)
            changed = src.replace(old, new)
            if "other_input" in new:
                changed = "const other_input:bitstring.\n" + changed
            log = run(tool, library, directory, name, changed)
            expected = "RESULT Could not prove " + QUERIES[game] + "."
            lines = [
                line
                for line in log.splitlines()
                if line.startswith("RESULT ") and not line.startswith("RESULT time_")
            ]
            require(
                lines == [expected] and "All queries proved." not in log,
                "unexpected control result " + name,
            )
            controls[name] = dict(
                query=game, result=expected, model_sha256=digest(changed.encode())
            )
    return dict(
        schema=1,
        cryptoverif=dict(
            version=version, executable_sha256=BINARY_SHA, default_cvl_sha256=LIB_SHA
        ),
        inputs_sha256={
            str(path.relative_to(ROOT)): digest(path.read_bytes()) for path in paths
        },
        parents_sha256=PARENTS,
        games=results,
        rejected_semantic_controls=controls,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cryptoverif", type=Path, default=TOOL)
    cli.add_argument("--library", type=Path, default=TOOL.with_name("default.cvl"))
    args = cli.parse_args()
    print(json.dumps(verify(args.cryptoverif, args.library), sort_keys=True, indent=2))
