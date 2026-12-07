"""Bind an independently authorized serial V2 installation to its stopped record."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
STOP_QUALIFICATION = PROOF / "padded-native-v2-stop-qualification/qualify.py"
OLD = runpy.run_path(str(STOP_QUALIFICATION))
from serial_v2_schedule import ScheduleStopped

BASE = OLD["BASE"]
GATE = BASE["gate"]
STOP = OLD["STOP"]
PROFILE = PROOF / "padded-v2-serial-profile"
CAPTURE = PROOF / "padded-native-v2-serial-capture/capture.py"
PROJECTION = PROOF / "padded-native-v2-serial-stop-projection/verify.py"
RETURN_PROJECTION = PROOF / "padded-native-v2-serial-return-source/project.py"
VSOCK_GUARD = PROOF / "padded-native-vsock-peer-custody/peer.py"
GUEST_PORT = 5000
INSTALL_PURPOSE = "fv-zdr/native-x86-padded-v2-serial-installation/v1"
STOP_PURPOSE = "fv-zdr/native-x86-padded-v2-serial-stopped-review/v1"
SERIAL_LIMIT = 440 * STOP["MAX_CALLS"] + 4 * STOP["MAX_CAPTURE"] + 65536


def selected_profile():
    selected = runpy.run_path(str(PROFILE / "check.py"))["select"]()
    if selected != json.loads((PROFILE / "evidence.json").read_bytes()):
        raise ValueError("serial profile differs from its selected replay")
    return selected


def profile_sources():
    helpers = (
        STOP_QUALIFICATION,
        PROOF / "padded-native-v2-qualification/check.py",
        PROFILE / "check.py",
        ROOT / "tee/release/gate.py",
        ROOT / "tee/release/qualify_offer.py",
        ROOT / "tee/release/qualify_witnessed_session.py",
    )
    return {
        str(path.relative_to(ROOT)): BASE["sha"](path.read_bytes())
        for path in (PROFILE / "evidence.json", CAPTURE, PROJECTION, RETURN_PROJECTION, VSOCK_GUARD,
                     HERE / "qualify.py", *helpers)
    }


def capture_sources():
    return runpy.run_path(str(CAPTURE))["profile"]()


def signed_snapshot(work, name, payload, signature, public_key):
    path = work / name
    path.write_bytes(payload)
    signature_bytes = BASE["read_bounded"](signature, BASE["SIGNATURE_LIMIT"])
    path.with_name(path.name + ".sig").write_bytes(signature_bytes)
    GATE.verify_signature(path, public_key)
    return BASE["sha"](signature_bytes)


def installation_statement(work, *, client, policy, operator_key, observer_key,
                           expected_operator_spki, expected_observer_spki, address, launch_id,
                           port, relay_pid=None, relay_start_ticks=None, enclave_cid=None, keep_client=False):
    if not STOP["uint64"](address) or not isinstance(launch_id, str) or not launch_id:
        raise ValueError("invalid original serial enrollment")
    if type(port) is not int or not 0 < port < 65536:
        raise ValueError("invalid authorized loopback relay port")
    guarded = relay_pid is not None or relay_start_ticks is not None or enclave_cid is not None
    if guarded and (not STOP["uint64"](relay_pid) or not 0 < relay_pid <= 0x7fffffff
                    or not STOP["uint64"](relay_start_ticks) or relay_start_ticks == 0):
        raise ValueError("guarded installation requires an authorized relay PID and start tick")
    if enclave_cid is not None and (type(enclave_cid) is not int or not 4 <= enclave_cid < (1 << 32) - 1):
        raise ValueError("invalid authorized enclave CID")

    operator = work / "operator.pub"
    observer = work / "observer.pub"
    snapshot = BASE["witness"].snapshot_public
    operator_pin, operator_identity = snapshot(operator_key, operator)
    observer_pin, observer_identity = snapshot(observer_key, observer)
    if operator_pin != expected_operator_spki or observer_pin != expected_observer_spki:
        raise ValueError("public key differs from the independently selected SPKI")
    if operator_identity == observer_identity:
        raise ValueError("operator and observer have the same signing components")

    launcher = BASE["launcher"]
    approved = BASE["read_bounded"](policy, BASE["POLICY_BYTES"])
    policy_signature = signed_snapshot(work, "policy.json", approved,
                                       policy.with_name(policy.name + ".sig"), operator)
    if BASE["sha"](approved) != launcher.POLICY:
        raise ValueError("policy outside the selected native V2 profile")
    image, _, _ = BASE["selected_service"](approved)
    binary = BASE["read_bounded"](client, launcher.CLIENT_BYTES)
    if len(binary) != launcher.CLIENT_BYTES or BASE["sha"](binary) != launcher.CLIENT:
        raise ValueError("client outside the selected native V2 profile")
    if keep_client:
        (work / "client").write_bytes(binary)
    selected = selected_profile()
    if selected["selected_fixed_profile"]["image_sha256"] != image["image_sha256"]:
        raise ValueError("serial installation selects another image")
    relay = {"address": "127.0.0.1", "port": port}
    if guarded:
        relay.update(pid=relay_pid, start_ticks=relay_start_ticks,
                     executable_sha256=selected["selected_fixed_profile"]["relay_sha256"])
    if enclave_cid is not None:
        relay.update(enclave_cid=enclave_cid, guest_port=GUEST_PORT)
    return {
        "purpose": INSTALL_PURPOSE,
        "enrollment": {"address": address, "launch_id": launch_id},
        "relay": relay,
        "operator_spki_der_sha256": operator_pin,
        "observer_spki_der_sha256": observer_pin,
        "operator_policy_signature_sha256": policy_signature,
        "selected_fixed_profile": selected["selected_fixed_profile"],
        "scope": selected["qualification_scope"],
        "capture_sources_sha256": capture_sources(),
        "review_sources_sha256": profile_sources(),
    }


def installation(**inputs):
    with tempfile.TemporaryDirectory(prefix="native-v2-serial-installation-") as directory:
        return GATE.canonical(installation_statement(Path(directory), **inputs))


def capture_authorized(*, installation_signature, launch, output, journal, timeout,
                       register_stop=None, prompt_input_fd=None, relay_pidfd=None, stop_after_response=None,
                       stop_on_complete_response=False, **inputs):
    if type(stop_on_complete_response) is not bool:
        raise ValueError("complete response stop control must be Boolean")
    if sum((register_stop is not None, stop_after_response is not None, stop_on_complete_response)) > 1:
        raise ValueError("use one protected capture stop controller")
    with tempfile.TemporaryDirectory(prefix="native-v2-authorized-serial-capture-") as directory:
        work = Path(directory)
        installed = installation_statement(work, keep_client=True, **inputs)
        signed_snapshot(work, "installation.json", GATE.canonical(installed),
                        installation_signature, work / "operator.pub")
        launch_bytes = BASE["read_bounded"](launch, BASE["CAPTURE_LIMITS"]["launch.json"])
        launch_record = json.loads(launch_bytes, object_pairs_hook=STOP["object_fields"])
        if launch_record["EnclaveID"] != inputs["launch_id"]:
            raise ValueError("launch belongs to another authorized serial enrollment")
        enclave_cid = installed["relay"].get("enclave_cid")
        if enclave_cid is not None and (type(launch_record.get("EnclaveCID")) is not int
                                        or launch_record["EnclaveCID"] != enclave_cid):
            raise ValueError("launch carries a different authorized enclave CID")
        launch_copy = work / "launch.json"
        launch_copy.write_bytes(launch_bytes)
        source = runpy.run_path(str(CAPTURE))
        if installed["capture_sources_sha256"] != source["profile"]():
            raise ValueError("serial capture differs from the authorized source profile")
        relay = installed["relay"]
        guard = {}
        if "pid" in relay:
            if type(relay_pidfd) is not int or relay_pidfd < 0:
                raise ValueError("guarded capture requires the original held relay pidfd")
            guard = {"relay_pid": relay["pid"], "relay_start_ticks": relay["start_ticks"], "relay_pidfd": relay_pidfd}
            if enclave_cid is not None:
                guard["enclave_cid"] = enclave_cid
        elif relay_pidfd is not None:
            raise ValueError("the installation has no authorized relay lifetime")
        if stop_after_response is not None:
            guard["stop_after_response"] = source["stop_request"](stop_after_response, inputs["address"])
        if stop_on_complete_response:
            guard["stop_on_complete_response"] = True
        source["collect"](work / "client", work / "policy.json", work / "operator.pub",
                          inputs["port"], inputs["address"], launch_copy, output, journal, timeout,
                          register_stop=register_stop, prompt_input_fd=prompt_input_fd, **guard)


def qualify(*, installation_signature, socket_returns, serial_capture, challenge=None,
            authorized_pending=None, authorized_return=None, response_frame=None,
            observer_signature=None, **inputs):
    if (authorized_return is None) != (response_frame is None):
        raise ValueError("a return nomination requires the independently supplied response frame")
    if authorized_return is not None and authorized_pending is not None:
        raise ValueError("the stopped cut cannot nominate both a pending call and a returned call")
    with tempfile.TemporaryDirectory(prefix="native-v2-serial-review-") as directory:
        work = Path(directory)
        installed = installation_statement(work, **inputs)
        install_payload = GATE.canonical(installed)
        install_sig = signed_snapshot(work, "installation.json", install_payload,
                                      installation_signature, work / "operator.pub")
        sockets = BASE["read_bounded"](socket_returns, OLD["SOCKET_LIMIT"])
        capture = BASE["read_bounded"](serial_capture, SERIAL_LIMIT)
        pending = None
        if authorized_pending is not None:
            pending = json.loads(BASE["read_bounded"](authorized_pending, 512),
                                 object_pairs_hook=STOP["object_fields"])
            if type(pending) is not dict:
                raise ValueError("expected an exact authorized pending request")
        projected = runpy.run_path(str(PROJECTION))["verify"](
            sockets, capture, address=inputs["address"], launch_id=inputs["launch_id"],
            challenge=challenge, client_sha256=BASE["launcher"].CLIENT,
            policy_sha256=BASE["launcher"].POLICY, authorized_pending=pending,
            profile_sha256=installed["capture_sources_sha256"])
        relay = installed["relay"]
        custody = projected.get("relay_custody")
        if "pid" in relay:
            if (custody is None or any(custody[k] != relay[k] for k in ("pid", "start_ticks", "executable_sha256"))
                    or (custody["binding"] is not None
                        and custody["binding"]["relay_address"] != [relay["address"], relay["port"]])):
                raise ValueError("protected sampling differs from the authorized relay lifetime or endpoint")
            if (custody.get("enclave_cid"), custody.get("guest_port")) != (relay.get("enclave_cid"), relay.get("guest_port")):
                raise ValueError("protected VSOCK sampling differs from the authorized enclave CID or guest port")
        elif custody is not None:
            raise ValueError("the installation has no authorized relay custody")
        returned = {}
        if authorized_return is not None:
            request = json.loads(BASE["read_bounded"](authorized_return, 512),
                                 object_pairs_hook=STOP["object_fields"])
            source = runpy.run_path(str(RETURN_PROJECTION))
            frame = BASE["read_bounded"](response_frame, source["HEADER"] + source["RESPONSE_BYTES"])
            row = source["project"](
                sockets, capture, frame=frame, request=request, authorized_request=request,
                address=inputs["address"], launch_id=inputs["launch_id"], challenge=challenge,
                client_sha256=BASE["launcher"].CLIENT, policy_sha256=BASE["launcher"].POLICY,
                profile_sha256=installed["capture_sources_sha256"])
            if row is None:
                raise ValueError("the authorized response return is unavailable at this cut")
            returned = {"authorized_return_request": request, "response_frame_sha256": BASE["sha"](frame),
                        "returned_response": row}
        if installed["capture_sources_sha256"] != capture_sources() or installed["review_sources_sha256"] != profile_sources():
            raise ValueError("serial qualification sources changed during replay")
        statement = {
            "purpose": STOP_PURPOSE,
            "authorized_installation": installed,
            "installation_sha256": BASE["sha"](install_payload),
            "installation_signature_sha256": install_sig,
            "stopped_evidence": {
                "capture_sha256": BASE["sha"](capture),
                "socket_returns_sha256": BASE["sha"](sockets),
                "challenge": challenge,
                "authorized_pending_request": pending,
                "projection": projected,
                **returned,
            },
        }
        payload = GATE.canonical(statement)
        if observer_signature is None:
            return payload
        observer_sig = signed_snapshot(work, "serial-stop.json", payload,
                                        observer_signature, work / "observer.pub")
        return GATE.canonical({
            "operation": "verified_protected_serial_stop_review",
            "observer_signature_sha256": observer_sig,
            "statement_sha256": BASE["sha"](payload),
            "statement": statement,
        })


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    for action in ("installation", "capture", "prepare", "verify"):
        sub = commands.add_parser(action)
        for field in ("client", "policy", "operator-key", "observer-key", "output"):
            sub.add_argument("--" + field, required=True, type=Path)
        for field in ("expected-operator-spki", "expected-observer-spki", "launch-id"):
            sub.add_argument("--" + field, required=True)
        sub.add_argument("--address", required=True, type=int)
        sub.add_argument("--port", required=True, type=int)
        sub.add_argument("--relay-pid", type=int)
        sub.add_argument("--relay-start-ticks", type=int)
        sub.add_argument("--enclave-cid", type=int, help="authorized CID from the trusted Nitro launch")
        if action != "installation":
            sub.add_argument("--installation-signature", required=True, type=Path)
        if action == "capture":
            sub.add_argument("--launch", required=True, type=Path)
            sub.add_argument("--journal", required=True, type=Path)
            sub.add_argument("--timeout", type=float, default=240)
            sub.add_argument("--prompt-input-fd", type=int, help="already-open protected stdin descriptor")
            sub.add_argument("--relay-pidfd", type=int, help="held pidfd from the original authorized relay launch")
            stop = sub.add_mutually_exclusive_group()
            stop.add_argument("--stop-after-response", type=Path,
                              help="protected exact response receive nomination")
            stop.add_argument("--stop-on-complete-response", action="store_true",
                              help="stop after the original receive which completes the response frame")
        if action in ("prepare", "verify"):
            for field in ("socket-returns", "serial-capture"):
                sub.add_argument("--" + field, required=True, type=Path)
            sub.add_argument("--challenge", help="the enrolled challenge when its full value is reached")
            sub.add_argument("--authorized-pending", type=Path,
                             help="protected exact pending request authorized by the observer")
            sub.add_argument("--authorized-return", type=Path,
                             help="protected exact response receive authorized by the observer")
            sub.add_argument("--response-frame", type=Path,
                             help="independently supplied original model frame for the nominated return")
        if action == "verify":
            sub.add_argument("--observer-signature", required=True, type=Path)
    arguments = vars(cli.parse_args())
    action = arguments.pop("command")
    try:
        if action == "capture":
            nomination = arguments["stop_after_response"]
            if nomination is not None:
                selected = json.loads(BASE["read_bounded"](nomination, 512), object_pairs_hook=STOP["object_fields"])
                if type(selected) is not dict:
                    raise ValueError("expected a protected nomination of an exact addressed relay response receive")
                arguments["stop_after_response"] = selected
            capture_authorized(**arguments)
        else:
            output = arguments.pop("output")
            payload = installation(**arguments) if action == "installation" else qualify(**arguments)
            OLD["write_protected"](output, payload)
    except (OSError, ValueError, KeyError, TypeError, ScheduleStopped, subprocess.SubprocessError) as error:
        cli.exit(1, str(error) + "\n")
