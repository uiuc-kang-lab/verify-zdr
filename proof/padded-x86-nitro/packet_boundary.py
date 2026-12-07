"""Check the response boundary from public bytes at every captured packet cut."""
import json
import os
import runpy
import subprocess
import tempfile
from pathlib import Path

from packet_projection import verify
from packet_session import ARCHIVE, PATTERN, session
from response_ready import HERE, RANK


def replay(work):
    previous = verify(work)
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("boundary_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("roster_driver", rank["ROSTER_BUILD"])
    record = json.loads((HERE / "packet-session-evidence.json").read_bytes())
    route = record["transport"]
    endpoint = tuple(route[key] for key in ("enclave_cid", "service_port", "parent_cid", "parent_port"))
    lengths = []
    for line in (ARCHIVE / "vsock-events.txt").read_text().splitlines():
        event = PATTERN.fullmatch(line)
        if event and event[3] == "recv" and event[9] == "RW" and tuple(map(int, event.groups()[3:7])) == endpoint:
            lengths.append(int(event[8]))
    frames = session.returns.frames((ARCHIVE / "public-frames.bin").read_bytes())
    offer, second, response = [bytes.fromhex(frame["wire_hex"]) for frame in frames if frame["direction"] == "service-to-client"]
    stream = offer + second + response
    if sum(lengths) != len(stream):
        raise ValueError("kernel packet extents differ from public capture")
    (work / "stream").write_bytes(stream)
    (work / "response").write_bytes(response)
    # This ordinary Rust main exercises the separately specified Verus function.
    harness = """
fn main() {
    let stream = include_bytes!("stream");
    let expected = include_bytes!("response");
    let mut observed = Vec::new();
    let mut previous = 0;
    for width in WIDTHS {
        let end = previous + width;
        observed.extend_from_slice(response_bytes(&stream[..end], previous));
        assert_eq!(observed.as_slice(), &expected[..end.saturating_sub(stream.len() - expected.len())]);
        previous = end;
    }
    assert_eq!(observed.as_slice(), expected);
    for end in 0..=stream.len() {
        let count = end.saturating_sub(stream.len() - expected.len());
        assert_eq!(response_bytes(&stream[..end], 0), &expected[..count]);
        let prior = end.saturating_sub(1);
        assert_eq!(response_bytes(&stream[..end], prior), &expected[count.saturating_sub(1)..count]);
    }
}
""".replace("WIDTHS", str(lengths))
    src = HERE / "packet_boundary.rs"
    entry = work / src.name
    entry.write_text(src.read_text() + harness)
    flags = [os.environ["ZDR_VERUS"], "--edition=2021", "--no-cheating", "--compile",
             *native.import_flags(work / "roster", work / "boundary")]
    count = driver.strict([*flags, entry], work)
    subprocess.run([work / "packet_boundary"], cwd=work, check=True)
    return dict(verified=count, projection_verified=previous["verified"], packet_lengths=lengths,
                stream_prefixes=len(stream) + 1, response_start=len(offer) + len(second),
                inputs_sha256={path.name:rank["sha"](path) for path in
                               (src, Path(__file__), HERE / "packet_projection.py", HERE / "packet-session-evidence.json")})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(replay(Path(directory)), indent=2))
