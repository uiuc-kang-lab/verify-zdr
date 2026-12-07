"""Evaluate one preinstalled simulator on observed proper header cuts and genuine EOF."""
import hashlib
import subprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cases(exe, tcp):
    observation = tcp["observations"]
    header = bytes.fromhex("00000030")
    physical = {}
    for off in (0, 1, 2, 4):
        row = observation["half_closed_pairs"][str(off)]["A"]
        prefix = header[:off]
        require(row["peek_sha256"] == hashlib.sha256(prefix).hexdigest(), "different peeked header")
        require(row["kind"] == "eof_io_error" and row["recvfrom"][-1][1] == 0, "different EOF")
        got = []
        position = 0
        for wanted, returned in row["recvfrom"]:
            require(0 <= returned <= wanted and wanted > 0, "impossible qualified read")
            got.append(prefix[position:position + returned])
            position += returned
        require(position == len(prefix), "read count did not exhaust the peeked bytes")
        physical[f"eof{off}"] = got
    stagger = observation["staggered_pair"]
    require(stagger["A"]["recvfrom"][:2] == [[4, 2], [2, 2]], "different split header")
    require(stagger["pending"] == [["A", [2, 2]], ["B", [17, 35]], ["A", [2, 2]]], "different pending cut")
    require(stagger["A"]["peek_sha256"] == hashlib.sha256(header[:2]).hexdigest(), "different A prefix")
    physical["split"] = [header[:2], header[2:]]
    physical["pending"] = [header[:2]]
    physical["header"] = physical["eof4"][:1]

    # Each coupled source row selects an original coded word. The same installed
    # table, generator, rule and test serve every row. Fixture weights are explicit.
    rows = [
        ("matching_eof", "eof2", 0, 3, "aligned", (1, 1)),
        ("wrong_contents", "split", 1, 5, "1:payload", (0, 1)),
        ("missing_eof", "eof2", 2, 2, "1:missing", (1, 0)),
        ("invented_eof_at_pending", "pending", 0, 4, "1:extra", (0, 1)),
        ("matching_pending", "pending", 2, 7, "aligned", (0, 0)),
        ("wrong_phase", "split", 3, 2, "1:label", (0, 1)),
        ("wrong_direction", "split", 4, 1, "1:label", (0, 1)),
        ("spurious_terminal", "split", 5, 1, "1:label", (0, 1)),
        ("wrong_size", "split", 6, 1, "1:label", (0, 1)),
        ("missing_payload", "header", 7, 2, "0:payload", (0, 1)),
        ("wrong_first_return", "eof1", 0, 1, "0:label", (1, 1)),
        ("eof_before_first_byte", "eof0", 0, 2, "0:label", (1, 1)),
    ]
    inputs = []
    for limit in (0, 1, 9):
        for _, name, rank, *_ in rows:
            tokens = [x.hex() or "eof" for x in physical[name]]
            inputs.append(" ".join([str(rank), str(limit), *tokens]))
    output = subprocess.run([exe], input="\n".join(inputs) + "\n", text=True, check=True,
                            capture_output=True).stdout.splitlines()
    require(len(output) == len(inputs), "missing comparisons")
    summaries = {}
    for batch, limit in enumerate((0, 1, 9)):
        count = dict(weight=0, native_yes=0, coded_yes=0, schedule=0, payload=0)
        observations = {}
        for index, (label, name, rank, weight, full, votes) in enumerate(rows):
            cause, left, right, stopped, missing, seen = output[batch * len(rows) + index].split()
            expected = full
            if limit == 0 or (limit == 1 and not full.startswith("0:")):
                expected = "aligned"
            require(cause == expected, f"{label} at {limit} returned {cause}, expected {expected}")
            a, b = int(left), int(right)
            if limit == 0:
                require((a, b, stopped, missing, seen) == (0, 0, "1", "0", "-"), "active suffix after empty stop")
            if limit == 9:
                require((a, b) == votes, f"wrong votes for {label}")
                if rank == 1:
                    require(seen == "0000,0031" and missing == "0", "equal-length wrong payload erased")
                if rank == 0:
                    require(seen == "0000,eof" and missing == "0", "EOF flag or bytes changed")
            count["weight"] += weight
            count["native_yes"] += weight * a
            count["coded_yes"] += weight * b
            if cause.endswith(":payload"):
                count["payload"] += weight
            elif cause != "aligned":
                count["schedule"] += weight
            observations[label] = cause
        error = count["schedule"] + count["payload"]
        require(abs(count["native_yes"] - count["coded_yes"]) <= error <= count["weight"], "ticket bound")
        summaries[str(limit)] = {**count, "first": observations}
    return {"comparisons": len(output), "installations": 1, "rank_count": 8, "reports": summaries,
            "physical_views": {name: [len(a) for a in word] for name, word in physical.items()},
            "archived_cpu_profiles": sorted(tcp["profiles"]), "native_reexecution": False}
