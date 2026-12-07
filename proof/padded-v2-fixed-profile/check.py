"""Select one native x86 V2 proof profile from the pinned release evidence."""
import hashlib
import json
import lzma
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
NATIVE = "proof/padded-x86-nitro"
ARCHIVE = NATIVE + "/native-client-session"
BASE = runpy.run_path(str(PROOF / "padded-native-v2-qualification/check.py"))

PINS = {
    ARCHIVE + "/policy.json": BASE["launcher"].POLICY,
    ARCHIVE + "/launch-inputs.json": "3de417445591ebc405f71dc1d163f1ca2d9778aa162317191440b44ac53ecf2e",
    ARCHIVE + "/summary.json": "9f7e5af0f747e0c323a7f0b37204280985136574e08d63fb14f5e30aa07fd771",
    NATIVE + "/image-evidence.json": BASE["PROFILE_IMAGE"],
    NATIVE + "/build-evidence.json": "6173673f516ce33eb480ae831fee784f3a0d9f39af494893d4ad9e5aef9cf914",
    "proof/padded-profile-binding/evidence.json": "822ef9a3e4892d94f8a470b73954e13028b191a1703d3d938be3301aed8f0aec",
    "proof/padded-native-v2-protected-capture/capture.py": "2a3d00357428b57f25130133275cd08db993c7d553c4d99690a40d5a7ac60104",
    NATIVE + "/host_capture.py": "6f0884d737c79a354a85637f444cc1668e9712f4a6f99f7e79c8ebcdf33f83dc",
    "tee/nitro/src/bin/service.rs": "b94c6c109ab6c0ca61aaf663dc58be0d056a706c1a13ea5c0531e1389d3b7969",
    "tee/producer/src/lib.rs": "c3dba1ced2603b4c436ef08fa3b10f34591a958f59101e5a2e7491618342f179",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_local(name):
    return (ROOT / name).read_bytes()


def select(read=read_local):
    data = {}
    for name, expected in PINS.items():
        data[name] = read(name)
        if digest(data[name]) != expected:
            raise ValueError(f"fixed profile input changed: {name}")
    for name in (ARCHIVE + "/policy.json", NATIVE + "/image-evidence.json",
                 NATIVE + "/build-evidence.json", ARCHIVE + "/summary.json",
                 ARCHIVE + "/launch-inputs.json", "proof/padded-profile-binding/evidence.json"):
        data[name] = json.loads(data[name])

    policy = data[ARCHIVE + "/policy.json"]
    manifest = policy["manifest"]
    image = data[NATIVE + "/image-evidence.json"]
    build = data[NATIVE + "/build-evidence.json"]
    model = image["customer_files"]["rootfs/model.bf16"]
    measured_service = image["customer_files"]["rootfs/service"]
    client = lzma.decompress(read(NATIVE + "/nitro-client-x86.xz"))
    launcher = BASE["launcher"]
    launch_ids = {"client_sha256": digest(client), "image_sha256": image["image_sha256"],
                  "policy_sha256": launcher.POLICY}
    if (len(client) != launcher.CLIENT_BYTES or launch_ids["client_sha256"] != launcher.CLIENT
            or launch_ids != data[ARCHIVE + "/launch-inputs.json"]):
        raise ValueError("the selected client and launch archive disagree")
    if (image["architecture"] != "x86_64" or measured_service["sha256"] != manifest["executable_sha256"]
            or model != {"sha256": manifest["model_sha256"], "bytes": manifest["model_bytes"]}
            or image["pcrs"] != {name: policy[name.lower()] for name in ("PCR0", "PCR1", "PCR2")}
            or build["clean_builds_sha256"] != [measured_service["sha256"]] * 2):
        raise ValueError("the policy, builds and selected image disagree")

    caps = data["proof/padded-profile-binding/evidence.json"]
    request, response = caps["documented_caps"]
    if caps["configuration_sha256"]["padded"] != build["offer_verifier_build"]["configuration_sha256"]:
        raise ValueError("the selected caps and verifier disagree")
    stock = data[ARCHIVE + "/summary.json"]
    if (stock["token_limit"] != 2
            or (stock["observed_payload_bytes"]["request"], stock["observed_payload_bytes"]["response"])
            != (request + 29, response + 30)
            or b'"2", str(address),' not in data["proof/padded-native-v2-protected-capture/capture.py"]
            or data["tee/nitro/src/bin/service.rs"].count(b"listener.accept()?") != 1
            or b"pub const MAX_NEW_TOKENS:usize=256;" not in data["tee/producer/src/lib.rs"]):
        raise ValueError("the workload fixture and selected bounds disagree")
    return {
        "status": "selected_fixed_profile_requires_release_qualification",
        "architecture": "x86_64",
        "suite": "Noise_NK_25519_ChaChaPoly_SHA256",
        "artifacts": {**launch_ids, "service_sha256": measured_service["sha256"], "model": model,
                      "tokenizer_sha256": manifest["tokenizer_sha256"], "pcrs": image["pcrs"],
                      "relay_sha256": build["native_relay_sha256"]},
        "network": ["native Linux client", "IPv4 loopback TCP observer",
                    "IPv4 loopback Nitro parent relay", "VSOCK to the enrolled enclave"],
        "limits": {"sessions_per_epoch": 1, "honest_client_token_argument": 2,
                   "producer_maximum_new_tokens": 256, "request_capacity_bytes": request,
                   "response_capacity_bytes": response,
                   "max_traffic_block_queries_per_role": 1 + (response + 14 + 63) // 64},
        "input_sha256": PINS,
    }


if __name__ == "__main__":
    print(json.dumps(select(), indent=2, sort_keys=True))
