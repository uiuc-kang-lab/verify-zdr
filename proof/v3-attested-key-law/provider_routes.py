"""Check provider selection in private-completion build stages and the enrolled ELF identities."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ordered(path, *terms):
    text = path.read_text()
    pos = 0
    for term in terms:
        index = text.find(term, pos)
        if index < 0:
            raise ValueError(f"{path}: missing {term!r}")
        pos = index + len(term)


def common(root):
    src = root / "tee"
    ordered(src / "src/noise.rs", "let rng = resolver.resolve_rng()?;",
            "fn generate(&mut self)", "Zeroizing::new([0; 32])",
            "self.rng.try_fill_bytes(&mut bytes[..]).ok()?;", "Some(Secret(bytes))",
            "fn public(", "noise_encoding::clamp", "fn dh(", "noise_encoding::clamp")
    ordered(src / "boundary/src/noise_nk.rs", "pub fn generate_keypair", "p.generate()",
            "pub fn initiate", "let ephemeral=match p.generate()", "write_handshake(",
            "let peer=match read_handshake(", "let ephemeral=match r.p.generate()", "write_handshake(")
    ordered(src / "boundary/src/server.rs", "let (private,key)=match primitives.generate()")
    ordered(src / "src/channel.rs", "fn generate(&mut self)", "self.primitives.as_mut()?.keypair()")
    ordered(src / "nitro/src/protocol.rs", "server_primitives(provider,resolver)",
            "pub fn connect_nitro", "noise_initiator(resolver)")
    ordered(src / "vendor/snow/src/resolvers/default.rs", "impl Random for OsRng",
            "getrandom::fill(dest)", "impl CryptoResolver for DefaultResolver",
            'cfg(feature = "use-getrandom")', "Some(Box::new(OsRng))")
    ordered(src / "nitro/src/nsm.rs", "impl Random for Nsm", "fill_random_guarded(dest",
            "Request::GetRandom", "Response::GetRandom { random } => Some(EntropyChunk(random))",
            "entropy::fill(", "impl CryptoResolver for NsmResolver", "Nsm::open().ok()")


def native(elf, device):
    def output(*command):
        return subprocess.check_output([*command, elf], text=True)

    symbols = output("nm", "-SC", "--defined-only")
    def function(name):
        matches = re.findall(r"^([0-9a-f]+) ([0-9a-f]+) [Tt] " + re.escape(name) + "$",
                             symbols, flags=re.M)
        if len(matches) != 1:
            raise ValueError(f"{elf}: cannot identify {name}")
        return tuple(int(field, 16) for field in matches[0])

    def code(location):
        address, size = location
        return output("objdump", "-d", "--no-show-raw-insn", f"--start-address={address}",
                      f"--stop-address={address + size}")

    resolver = "confined_nitro::nsm::NsmResolver" if device else "snow::resolvers::default::DefaultResolver"
    provider = "confined_nitro::nsm::Nsm" if device else "snow::resolvers::default::OsRng"
    resolve = function(f"<{resolver} as snow::resolvers::CryptoResolver>::resolve_rng")
    fill, _ = function(f"<{provider} as snow::types::Random>::try_fill_bytes")
    gen = function("<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::generate")
    tables = re.findall(r"lea\s+[^\n]+\(%rip\),%rdx\s+# ([0-9a-f]+)", code(resolve))
    if len(tables) != 1:
        raise ValueError(f"{elf}: ambiguous RNG vtable")
    slot = int(tables[0], 16) + 24
    relocs = output("readelf", "-rW")
    if not re.search(rf"^0*{slot:x}\s+[0-9a-f]+ R_X86_64_RELATIVE\s+{fill:x}$", relocs, re.M):
        raise ValueError(f"{elf}: RNG vtable does not select its expected provider")
    if not re.search(r"mov\s+%rsp,%rsi\n[^\n]+mov\s+\$0x20,%edx\n[^\n]+call\s+\*0x18\(%rax\)", code(gen)):
        raise ValueError(f"{elf}: generator does not call the 32-byte stack fill using that slot")

def check(outer, inner, service, caller, origin):
    fixture = Path(__file__).resolve().parents[1] / "v3-oblivious-inference/private-completion-fixture/admitted"
    image = json.loads((fixture / "guest-image.json").read_bytes())["components"]
    host = json.loads((fixture / "host.json").read_bytes())
    roles = {
        "external initiator": (caller, host["caller_sha256"]),
        "origin responder": (origin, image["/usr/bin/v3-recipient-origin"]["sha256"]),
        "guest initiator": (inner/"output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client",
                            image["/opt/v3/nitro-framed-client"]["sha256"]),
        "service responder": (service/"output/target/x86_64-unknown-linux-musl/release/nitro-service",
                              "926eb519e4918aab47768c5ee2e7410d6b558520e39e2ef763cbc3a8a15c8e03"),
    }
    for name, (elf, expected) in roles.items():
        if digest(elf) != expected:
            raise ValueError(f"{name}: ELF identity differs")
        native(elf, name.endswith("responder"))
    for root in (outer, inner/"source", service/"source"):
        common(root)
    ordered(outer/"tee/nitro/examples/private-ingress-client/main.rs",
            "protocol::connect_nitro(", "Box::new(snow::resolvers::DefaultResolver)")
    ordered(outer/"tee/nitro/src/bin/recipient_origin.rs",
            "completion::serve(", "Box::new(confined_nitro::nsm::NsmResolver)")
    ordered(outer/"tee/nitro/src/bin/recipient_origin/completion.rs",
            "pub fn serve(", "protocol::serve(stream,identity(executable),issuer,resolver,")
    ordered(inner/"source/tee/nitro/src/bin/nitro-framed-client.rs",
            "protocol::connect_nitro(", "Box::new(snow::resolvers::DefaultResolver)")
    ordered(service/"source/tee/nitro/src/bin/service.rs", "protocol::serve_model(", "Box::new(NsmResolver)")
    for name, (_, expected) in roles.items():
        print(name, expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("outer_stage", "inner_build", "service_build", "caller_elf", "origin_elf"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check(args.outer_stage, args.inner_build, args.service_build, args.caller_elf, args.origin_elf)
