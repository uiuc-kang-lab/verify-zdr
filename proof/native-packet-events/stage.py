"""Attach observations to the pinned deterministic Snow test and rebuild it offline."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent


def once(source, anchor, replacement):
    if source.count(anchor) != 1:
        raise ValueError("changed Snow fixture observation site " + anchor)
    return source.replace(anchor, replacement)


def observe(work, verus, cargo, relay):
    source = work / "snow_traffic.rs"
    game = source.read_text()
    edits = [
        ("struct Channel {", "struct Channel {\n    context: usize, initiator: bool,"),
        ("fn new(handshake: HandshakeState) -> Self {\n        Self { transport:",
         "fn new(mut handshake: HandshakeState, context: usize, initiator: bool) -> Self {\n"
         "        crate::fixture_trace::split(context, initiator, &mut handshake);\n"
         "        Self { context, initiator, transport:"),
        ("Channel::new(responder)", "Channel::new(responder, call.context, false)"),
        ("Channel::new(pending)", "Channel::new(pending, call.context, true)"),
        ("assert!(self.pending.insert", "crate::fixture_trace::first(call.context, &public, &prologue, &out);\n"
         "        assert!(self.pending.insert"),
        ("assert!(self.responders.insert", "crate::fixture_trace::first(call.context, "
         "&MontgomeryPoint::mul_base_clamped(private).to_bytes(), &prologue, &packet(peer));\n"
         "        crate::fixture_trace::second(call.context, &out);\n        assert!(self.responders.insert"),
        ("assert!(self.initiators.insert", "crate::fixture_trace::second(call.context, &packet(peer));\n"
         "                        assert!(self.initiators.insert"),
    ]
    for method, data, i_site, r_site in (("seal", "plaintext", "SendI", "SendR"),
                                         ("open", "ciphertext", "ReceiveI", "ReceiveR")):
        signature = f"fn {method}(&mut self, {data}: &[u8]) -> Option<Vec<u8>> {{"
        edits.append((signature, signature + f"\n        let result = self.{method}_inner({data});\n"
                      f'        crate::fixture_trace::record(self.context, if self.initiator {{ "{i_site}" }} '
                      f'else {{ "{r_site}" }}, {data}, &result);\n        result\n    }}\n\n    '
                      + signature.replace(method + "(", method + "_inner(")))
    for anchor, replacement in edits:
        game = once(game, anchor, replacement)
    source.write_text(game)
    fixture = work / "native_relay_vectors.rs"
    fixture.write_text(once(fixture.read_text(), "mod snow_traffic;", "mod snow_traffic;\nmod fixture_trace;"))
    shutil.copyfile(HERE / "fixture_trace.rs", work / "fixture_trace.rs")
    manifest = work / "Cargo.toml"
    manifest.write_text(once(manifest.read_text(), '"use-getrandom"]', '"use-getrandom", "risky-raw-split"]'))

    lookup = ["-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
    libraries = [arg for name in ("confined_boundary", "length_dummy", "application_scheduler")
                 for arg in ("--extern", f"{name}={work}/lib{name}.rlib")]
    relay.capture([cargo, "rustc", "--bin", "native-relay", "--locked", "--offline", "--release",
                   "--target-dir", work / "target", "--", *lookup, *libraries], work)
