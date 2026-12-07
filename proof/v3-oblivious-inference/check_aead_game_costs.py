"""Bind the application's Verus cost rows to the replayed Snow provider receipt."""
import json
from pathlib import Path


def check(rows=None, source=None):
    here = Path(__file__).resolve().parent
    if rows is None:
        rows = json.loads((here / "noise-aead-count-evidence.json").read_bytes())
    if source is None:
        source = (here / "aead_instruction_count.rs").read_text()
    for packet in ("handshake", "request", "response"):
        base = []
        extras = None
        for operation in ("seal", "match", "mismatch"):
            service = rows["service"]["widths"][packet][operation]
            client = rows["client"]["widths"][packet][operation]
            own = service["total_excluding_libc"]
            assert own == client["total_excluding_libc"]
            base.append(own)
            assert len(client["libc"]) == (5 if packet == "handshake" else 7)
            aligned = [row["instructions"] - own for row in service["including_musl_by_output_mod_8"]]
            assert len(aligned) == 8 and (extras is None or aligned == extras)
            extras = aligned
        case = f"Packet::{packet.capitalize()}=>"
        native = f"({base[0]}nat,{base[1]}nat,{base[2]}nat)"
        assert source.count(case + native + ",") == 1
        if packet == "handshake":
            assert len(set(extras)) == 1
            cost = f"{extras[0]}nat"
        else:
            cost = f"seq![{extras[0]}nat," + ",".join(map(str, extras[1:])) + "][i]"
        assert source.count(case + cost + ",") == 1
    transport = json.loads((here / "noise-transport-count-evidence.json").read_bytes())
    routes = {"ok":"Ok", "used":"Used", "failed":"Failed", "wire_short":"WireShort",
              "scratch_short":"ScratchShort", "record_rejected":"Rejected",
              "prefix":"Prefix", "auth_error":"AuthError"}
    for machine in ("service", "client"):
        for packet, cases in transport[machine].items():
            opening = (machine == "service") == (packet == "request")
            direction = "Open" if opening else "Send"
            assert set(cases) == (set(routes) if opening else set(routes) - {"prefix", "auth_error"})
            for route, item in cases.items():
                cost = sum(item["instructions"].values())
                assert source.count(f"{direction}::{routes[route]}=>{cost},") == 1
                provider = "decrypt" if opening else "encrypt"
                enters = route == "ok" or opening and route in ("record_rejected", "auth_error")
                assert item["calls"].count(provider) == int(enters)
    codec = json.loads((here / "noise-transport-codec-evidence.json").read_bytes())
    service = codec["service"]
    assert service["selected_service_record"]["response_record_bytes"] == 26
    for op, name in (("Seal","request_seal"),("Match","response_match"),("Mismatch","response_mismatch")):
        row = codec["client"]["ordinary_costs"][name]
        bodies = len(row["codec_and_wrapper_libc"]) + len(row["provider_libc"])
        assert f"Operation::{op}=>{row['excluding_glibc']}+copies(libc,{bodies})," in source
    assert [v[0] for v in service["musl_memcpy_mod8"]["26"]] == [17,48,47,46,45,44,19,18]
    assert "seq![17nat,48,47,46,45,44,19,18][payload_dest]" in source
    assert all([v[0] for v in service["musl_memset_mod16"][n]] == [14] + [22]*15
               for n in ("1061","1065"))
    assert "if a%16==0 {14} else {22}" in source
    assert sum(service["unpack"].values()) == 25545 and sum(service["failed_open_wipe"].values()) == 1486
    packed = service["send"]["26"]
    assert sum(packed["validation"].values()) + sum(packed["pack"].values()) == 72
    assert all(v[0]==25 for v in service["musl_memset_mod16"]["30"])
    assert all(v[0]==31 for v in service["musl_memset_mod16"]["50"])
    for name, op in (("request_match","match"),("request_mismatch","mismatch"),("response_seal","seal")):
        counts = []
        for a in range(16):
            for b in range(16):
                if op == "seal":
                    dest = (b+4)%8
                    additional = 156+72+3*25+31+service["musl_memcpy_mod8"]["26"][(a+4)%8][0]
                else:
                    dest = a%8
                    additional = (172+25545 if op=="match" else 159+1486)
                    additional += 2*(14 if a==0 else 22) + (14 if b==0 else 22)
                packet = "response" if op=="seal" else "request"
                inner = rows["service"]["widths"][packet][op]["including_musl_by_output_mod_8"][dest]
                counts.append(inner["instructions"] + additional)
        expected = service["ordinary_costs"][name]
        assert [min(counts),max(counts)] == expected["instruction_range"]
        assert counts[0] == expected["both_bases_mod16_zero"][0]
    assert "let i=(output%8) as int;" in source
    assert "match op {Operation::Seal=>row.0,Operation::Match=>row.1,Operation::Mismatch=>row.2}" in source
    assert "Machine::Client=>copies(c.libc,if c.packet is Handshake {5} else {7})" in source


if __name__ == "__main__":
    check()
