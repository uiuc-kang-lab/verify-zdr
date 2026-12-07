"""Specialize the checked shared-bit bound for the finite public driver."""

import argparse
import hashlib
import json
from pathlib import Path
import re

from prepare_dummy_game import generate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = HERE / "length-dummy-evidence.json"
RECEIPT_SHA = "170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150"

# Actual input port, Verus constructor, and resource owner.
PORTS = {
    "c_config_initiator": ("InitiatorFirst", "client"),
    "c_resp2init_recv": ("InitiatorFinish", "client"),
    "c_N_init_send_config": ("InitiatorSend", "client"),
    "c_N_init_recv": ("InitiatorReceive", "client"),
    "c_init2resp_recv": ("ResponderFlight", "epoch"),
    "c_N_resp_recv": ("ResponderReceive", "epoch"),
    "c_N_resp_send_config": ("ResponderSend", "epoch"),
}
SETUP = {"c_start": "Start", "c_new_context": "Context", "c_public_prologue": "Prologue"}

# Read the actual input/replication sequence in each of the three process bodies.
# The two branches of each role have independent n_M binders.
SCHEDULE = {
    "initiator": (
        "!i_N_init_parties<=n_S", "c_config_initiator", "c_resp2init_recv",
        "!i_Nis<=n_M", "c_N_init_send_config", "!i_Nir<=n_M", "c_N_init_recv",
    ),
    "responder": (
        "!i_N_resp_parties<=n_S", "c_init2resp_recv",
        "!i_Nrs<=n_M", "c_N_resp_send_config", "!i_Nrr<=n_M", "c_N_resp_recv",
    ),
    "process": ("c_start", "!i_C<=n_C", "c_new_context", "c_public_prologue"),
}
RESOURCE = re.compile(r"#c_\w+|\bn_[A-Za-z]+\b")
TIME = re.compile(r"\btime_\d+\b")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_aliases(packet):
    definitions = packet["time_aliases"]
    pending, done = set(), set()

    def visit(expr):
        for name in TIME.findall(expr):
            if name in done:
                continue
            if name in pending or name not in definitions:
                raise ValueError("cyclic or missing time definition " + name)
            pending.add(name)
            visit(definitions[name])
            pending.remove(name)
            done.add(name)

    visit(packet["bit_secrecy"])
    if done != set(definitions):
        raise ValueError("unexpected time definitions")
    exprs = [packet["bit_secrecy"], *definitions.values()]
    resources = {x for expr in exprs for x in RESOURCE.findall(expr)}
    if resources != {"#" + ch for ch in PORTS} | {"n_C", "n_S", "n_M"}:
        raise ValueError("different eligible input or replication resources")
    return done


def check_interface(game, driver):
    game = re.sub(r"\(\*.*?\*\)", "", game, flags=re.S)
    _, initiator = game.split("\nlet initiator(")
    initiator, responder = initiator.split("\nlet responder(")
    responder, setup = responder.split("\nprocess\n")
    actual_ports = set()
    for role, body in (("initiator", initiator), ("responder", responder), ("process", setup)):
        tokens = re.finditer(r"!\s*(\w+)\s*<=\s*(\w+)|\bin\(\s*(\w+)\s*,", body)
        observed = tuple(m[3] if m[3] else f"!{m[1]}<={m[2]}" for m in tokens)
        if observed != SCHEDULE[role]:
            raise ValueError("different replication or input order in " + role)
        actual_ports.update(port for port in observed if not port.startswith("!"))
    if actual_ports != set(PORTS) | set(SETUP):
        raise ValueError("different scheduled input set")
    for name, (_, owner) in PORTS.items():
        role = "initiator" if owner == "client" else "responder"
        if name not in SCHEDULE[role]:
            raise ValueError("different resource owner for " + name)
    bindings = re.findall(r'Input::(\w+)\s*=>\s*"(c_\w+)"', driver)
    expected = {**SETUP, **{port: ctor for port, (ctor, _) in PORTS.items()}}
    if len(bindings) != len(expected) or {p: c for c, p in bindings} != expected:
        raise ValueError("different executable CryptoVerif port names")


def underlying():
    data = RECEIPT.read_bytes()
    if sha(data) != RECEIPT_SHA:
        raise ValueError("unexpected packet receipt")
    receipt = json.loads(data)
    packet = receipt["packet"]
    for path, desired in packet["input_sha256"].items():
        if sha((ROOT / path).read_bytes()) != desired:
            raise ValueError("different packet proof input " + path)
    game = generate()
    check_interface(game, (HERE / "query_driver.rs").read_text())
    if sha(game.encode()) != packet["game_sha256"]:
        raise ValueError("different generated process")
    check_aliases(packet)
    return packet


def specialize(epochs, attempts, commands=None):
    budgets = (epochs, attempts) if commands is None else (epochs, attempts, commands)
    if any(type(value) is not int or not 0 <= value < 2**64 for value in budgets):
        raise ValueError("budgets must be unsigned 64-bit integers")
    packet = underlying()
    client = attempts if epochs else 0
    rep = {"n_C": max(1, epochs), "n_S": max(1, client), "n_M": 1}
    upper = {ch: client if owner == "client" else epochs for ch, (_, owner) in PORTS.items()}
    if commands is not None:
        upper = {ch: min(commands, count) for ch, count in upper.items()}
    names = {"#" + ch: "q_" + role for ch, (role, _) in PORTS.items()}
    replace = names | {k: str(v) for k, v in rep.items()}

    def subst(expr):
        return RESOURCE.sub(lambda m: replace[m[0]], expr)

    # Include unused ports in the domain. Only the replication parameters must
    # be positive. A symbolic maximum retains the signed terms in the receipt.
    domain = {names["#" + ch]: [0, count] for ch, count in upper.items()}
    return {
        "receipt_sha256": RECEIPT_SHA,
        "game_sha256": packet["game_sha256"],
        "budget": {"epochs": epochs, "attempts": attempts, "public_commands": commands},
        "replication": rep,
        "driver_query_caps": upper,
        "maximum_traffic_submissions": min(commands, 4 * client + 3 * epochs)
            if commands is not None else 4 * client + 3 * epochs,
        "maximum_all_submissions": min(commands, 1 + 4 * client + 5 * epochs)
            if commands is not None else 1 + 4 * client + 5 * epochs,
        "setup_caps": {
            ch: min(commands, cap) if commands is not None else cap
            for ch, cap in [("c_start", 1), ("c_new_context", epochs), ("c_public_prologue", epochs)]
        },
        "finite_maximum_over_integer_query_bounds": domain,
        "bit_secrecy": subst(packet["bit_secrecy"]),
        "time_aliases": {k: subst(v) for k, v in packet["time_aliases"].items()},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epochs", type=int, required=True)
    parser.add_argument("--attempts", type=int, required=True)
    parser.add_argument("--commands", type=int)
    args = parser.parse_args()
    print(json.dumps(specialize(args.epochs, args.attempts, args.commands), sort_keys=True, indent=2))
