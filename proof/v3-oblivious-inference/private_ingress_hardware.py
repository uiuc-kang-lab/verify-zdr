"""Qualify private ingress with public synthetic input on a development host."""
import argparse
from contextlib import ExitStack, contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import socket
import subprocess
import threading
import time

from recipient_pair_host import cpu_set, frame, run_exchange

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "private-ingress-fixture"
CALLER = "c02ac1ec95764d22ad5875ae890b1cf2a3f23c8d229697d67cd3f5fab74ef5c0"
ORIGIN = "1f883a0341538c7cadefc3ce3fa6dae339fd6270c97f9a775d714809626d96a1"
CLIENT = "e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43"
IMAGE = "sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98"
FIELDS = [
    ("caller", "origin-challenge", 32, 32), ("guest", "origin-offer", 177, 12438),
    ("caller", "first", 48, 48), ("guest", "second", 48, 48),
    ("caller", "request", 90, 90), ("guest", "response", 27, 27),
    ("caller", "receipt", 32, 32),
]


def receipt_cut(report,field,native=None):
    # A short-lived thread gives the birth-sweep tracer an existing public
    # event at which it can read every enrolled host counter twice.
    if native is not None:
        tid=native()
        if tid<=0:
            raise OSError(-tid, "public pthread marker failed")
        report[field]=tid
        return
    marker=threading.Thread(target=lambda:None)
    marker.start()
    marker.join()
    report[field]=marker.native_id


def collect(service, guest, client, extra_cpus, fixture, out):
    identity = json.loads((ARCHIVE / "guest-image.json").read_bytes())
    collect_profile(service, guest, client, extra_cpus, fixture, out, identity, CALLER, ORIGIN, FIELDS)


def collect_profile(service, guest, client, extra_cpus, fixture, out, identity, caller_pin, origin_pin, fields,
                    export=False,fixed_relay=False,prepared_caller=False,input_at_proxy=False,receipt_cuts=False,serial_service=False,response_prefix_cut=False,native_serial_service=False,count_detached=False,native_outer=False,input_after_handshake=False,random_fixture_at_opening=False,preconnect_service=False,caller_ready=False,joined_service=False):
    if (sha256(client.read_bytes()).hexdigest() != caller_pin or
            identity["components"]["/usr/bin/v3-recipient-origin"]["sha256"] != origin_pin or
            identity["components"]["/opt/v3/nitro-framed-client"]["sha256"] != CLIENT):
        raise ValueError("unexpected ingress deployment")
    if caller_ready and not input_after_handshake:
        raise ValueError("caller readiness requires the post-handshake input opening")
    if preconnect_service and not input_after_handshake:
        raise ValueError("service preconnection requires the late input opening")
    if random_fixture_at_opening and (not input_after_handshake or fixture is not None):
        raise ValueError("random fixture requires late opening without a preselected arm")
    if not input_after_handshake and fixture not in ("admitted", "refused"):
        raise ValueError("expected a public qualification fixture")
    report = dict(caller_sha256=caller_pin, ingress_port=5123)
    if joined_service:
        from joined_service_enrollment import PROFILE
        report["service_worker_profile"] = PROFILE
    if not input_after_handshake:
        report["public_synthetic_fixture"]=fixture

    from late_input_control import PROFILE as LATE_PROFILE, MARKER, LateInput
    late = None
    if input_after_handshake and not (input_at_proxy and count_detached and response_prefix_cut):
        raise ValueError("late input requires detached and byte receipt counters")
    monitor=None
    if count_detached and not input_at_proxy:
        raise ValueError("detached caller enrollment requires input at proxy")
    fixed_relay = fixed_relay or native_outer
    if response_prefix_cut and not (receipt_cuts and fixed_relay):
        raise ValueError("byte receipt cuts require fixed relay and receipt sweeps")
    if native_serial_service:
        from native_serial_bytes import PROFILE,load
        load()
        report["service_relay_profile"]=PROFILE
    elif serial_service:
        from serial_service_proxy import PROFILE
        report["service_relay_profile"]=PROFILE
    if receipt_cuts:
        if not input_at_proxy:
            raise ValueError("receipt sweeps require the proxy input boundary")
        report["receipt_sweeps"]=("outer-request-response-bytes-v2" if response_prefix_cut else "outer-request-response-v1")
    if input_at_proxy:
        if not prepared_caller:
            raise ValueError("proxy input boundary requires a prepared caller")
        report["input_boundary"] = LATE_PROFILE if input_after_handshake else "service-proxy-birth-v1"

    records = None
    selected_record = None
    native_marker = None
    if random_fixture_at_opening:
        from prepared_fixture_records import PIN as RECORD_PIN, PROFILE as RECORD_PROFILE, REPORT_PROFILE, PreparedFixtures
        from public_marker import load as load_marker, PIN as MARKER_PIN, PROFILE as MARKER_PROFILE
        native_marker = load_marker()
        report.update(public_marker_profile=MARKER_PROFILE, public_marker_sha256=MARKER_PIN)
        records = PreparedFixtures(HERE / "native-gate-fixture")
        report["public_fixture_record_preparation"] = RECORD_PROFILE
        report["public_fixture_selector_sha256"] = RECORD_PIN
        report["public_fixture_reporting"] = REPORT_PROFILE
        report["public_fixture_draw_preparation"] = "loaded-before-provision-v1"

    def fixture_record():
        if random_fixture_at_opening:
            if selected_record is None:
                raise ValueError("public fixture has not been drawn")
            return selected_record
        arm = fixture
        if input_after_handshake:
            if arm not in ("admitted", "refused"):
                raise ValueError("expected a public qualification fixture")
            report["public_synthetic_fixture"]=arm
        record = (HERE / "native-gate-fixture" / arm / "private.record").read_bytes()
        if len(record) != 65:
            raise ValueError("invalid public fixture")
        report["public_input_sha256"] = sha256(record).hexdigest()
        return record

    read_frame=frame
    if native_outer:
        from native_serial_bytes import enrollment,read_frame,write_frame,read_frame_after_first,write_request_with_last_cut
        from private_fixed_relay import NATIVE_PROFILE
        report["native_transfer_mapping"]=enrollment()
        report["ingress_relay"]=NATIVE_PROFILE
    elif fixed_relay:
        from private_fixed_relay import PROFILE,read_frame,write_frame,read_frame_after_first,write_request_with_last_cut
        report["ingress_relay"]=PROFILE

    @contextmanager
    def endpoint():
        with socket.socket() as listener:
            listener.bind(("127.0.0.1", 0))
            listener.listen(1)
            listener.settimeout(30)
            yield listener

    def caller_args(listener):
        args = [f"127.0.0.1:{listener.getsockname()[1]}", origin_pin,
                *[identity["pcrs"][f"PCR{i}"] for i in range(3)]]
        if export:
            challenge = os.getenv("V3_HOST_LIFECYCLE_CHALLENGE")
            if challenge is not None:
                if len(bytes.fromhex(challenge)) != 32:
                    raise ValueError("invalid lifecycle challenge")
                args.extend(["--challenge",challenge])
                report.update(public_challenge=challenge,host_lifecycle_root_tid=os.getpid())
            elif count_detached:
                challenge=os.urandom(32).hex()
                args.extend(["--challenge",challenge])
                report["public_challenge"]=challenge
            args.append("--export-public-evidence")
        return args

    def mark(field):
        if monitor is not None:
            monitor.sample(field)
        receipt_cut(report,field,native_marker)

    def open_input(digest):
        nonlocal selected_record
        report["public_opening_flights_sha256"] = digest
        monitor.sample("before_input_marker")
        receipt_cut(report, MARKER,native_marker)
        monitor.sample("after_input_marker")
        if records is not None:
            selected_record = records.open(report)

    def forward(listener,guest_stream,out,report):
        peer, addr = listener.accept()
        with peer:
            if addr[0] != "127.0.0.1":
                raise ValueError("unexpected local submitter peer")
            peer.settimeout(600)
            for side, name, minimum, maximum in fields:
                src, dst = (peer, guest_stream) if side == "caller" else (guest_stream, peer)
                if response_prefix_cut and name=="response":
                    data=read_frame_after_first(src,minimum,maximum,lambda:mark("response_first_byte_tid"))
                else:
                    data = read_frame(src, minimum, maximum)
                if receipt_cuts and name=="response":
                    mark("response_received_tid")
                (out / f"{name}.bin").write_bytes(data)
                if name == "origin-offer":
                    report["origin_offer_observed_at"] = int(time.time())
                if receipt_cuts and name=="request":
                    mark("before_request_tid")
                if response_prefix_cut and name=="request":
                    write_request_with_last_cut(dst,data,lambda:mark("before_last_request_byte_tid"))
                elif fixed_relay:
                    write_frame(dst,data)
                else:
                    dst.sendall(len(data).to_bytes(4, "big") + data)
                if late is not None:
                    late.forwarded(name, data, open_input, fixture_record)
            if peer.recv(1) or guest_stream.recv(1):
                raise ValueError("extra ingress data")
        if export:
            report["completion_observed_at"] = int(time.time())

    if prepared_caller:
        if not export:
            raise ValueError("prepared caller requires public completion evidence")
        from prepared_completion_caller import prepared
        with endpoint() as listener, ExitStack() as active:
            argv=caller_args(listener)
            caller=active.enter_context(prepared(IMAGE,client,argv,report))
            if count_detached:
                from detached_caller_pmu import CallerCounter
                from prepared_completion_caller import __file__ as wrapper
                monitor=active.enter_context(CallerCounter(caller.control,client,Path(wrapper),argv))
                monitor.sample("before_provision")
            if caller_ready:
                from caller_ready_control import ReadyInput
                late = ReadyInput(caller.control,report)
            elif input_after_handshake:
                late = LateInput(caller.control)
            record = None if input_at_proxy else fixture_record()
            def exchange(guest_stream,out,report):
                if input_at_proxy and "input_proxy_tid" not in report:
                    raise ValueError("service proxy has not signaled readiness")
                if monitor is not None:
                    monitor.sample("before_submit")
                if late is None:
                    caller.submit(fixture_record() if input_at_proxy else record)
                else:
                    late.activate()
                forward(listener,guest_stream,out,report)
                caller.finish(out/"caller-public-evidence.bin")
                if monitor is not None:
                    measured=monitor.finish()
                    measured["challenge"]=report["public_challenge"]
                    report["detached_caller_counter"]=measured
                report["caller_exit"] = 0
            # Finalize qualification fields before run_exchange serializes host.json,
            # including when the caller or the subsequent delivery fails.
            perform=exchange
            if records is not None:
                def perform(guest_stream,out,report):
                    with records.report_after(report):
                        return exchange(guest_stream,out,report)
            if preconnect_service:
                report["service_connect_profile"] = "before-proxy-birth-v1"
            run_exchange(service,guest,identity,extra_cpus,512,out,600,report,5123,perform)
        return

    record = fixture_record()
    def exchange(guest_stream, out, report):
        with endpoint() as listener, ExitStack() as stack:
            argv = ["docker", "run", "--rm", "-i", "--network", "host", "--read-only", "--cap-drop", "ALL",
                    "--security-opt", "no-new-privileges", "-v", f"{client.resolve()}:/caller:ro",
                    IMAGE, "/caller", *caller_args(listener)]
            output = subprocess.DEVNULL
            if export:
                output = stack.enter_context((out/"caller-public-evidence.bin").open("xb"))
            child = stack.enter_context(subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=output))
            if export:
                report["caller_cli_pid"] = child.pid
            try:
                child.stdin.write(record)
                child.stdin.close()
                forward(listener,guest_stream,out,report)
                report["caller_exit"] = child.wait(timeout=30)
                if report["caller_exit"] != 0:
                    raise ValueError("pinned caller rejected encrypted delivery status")
            finally:
                if child.poll() is None:
                    child.terminate()
    run_exchange(service, guest, identity, extra_cpus, 512, out, 600, report, 5123, exchange)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("service", "guest", "caller", "out"):
        cli.add_argument(key, type=Path)
    cli.add_argument("--extra-cpus", type=cpu_set, required=True)
    cli.add_argument("--fixture", choices=("admitted", "refused"), required=True)
    a = cli.parse_args()
    collect(a.service, a.guest, a.caller, a.extra_cpus, a.fixture, a.out)
