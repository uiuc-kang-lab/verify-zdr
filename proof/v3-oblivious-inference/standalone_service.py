"""Launch one enrolled Nitro service and its one-connection relay for an independent observer."""
import argparse
import ipaddress
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import time

from canonical_candidate_profile import ENCLAVE_NAME, POSTFORK_PROFILES, candidate, supervised_evidence
from mailbox_placement import image_pins
from session import BASE, native


def endpoint(host, port):
    address = ipaddress.ip_address(host)
    networks = ("10.0.0.0/8","172.16.0.0/12","192.168.0.0/16","127.0.0.0/8",
                "fc00::/7","::1/128")
    if (not any(address in ipaddress.ip_network(net) for net in networks)
            or "%" in host or type(port) is not int or not 1 <= port <= 65535):
        raise ValueError("expected a private unicast or loopback address and port in 1..65535")
    return f"[{address}]:{port}" if address.version == 6 else f"{address}:{port}"


def wait_relay(process, host, port, timeout):
    """Announce the relay only after its own listening socket exists, without connecting."""
    deadline = time.monotonic()+timeout
    address = ipaddress.ip_address(host)
    packed = address.packed
    # Linux's /proc socket tables print each native-endian 32-bit word as hex.
    ip_hex = "".join(packed[i:i+4][::-1].hex().upper() for i in range(0,len(packed),4))
    endpoint_hex = f"{ip_hex}:{port:04X}"
    table = Path("/proc/net")/("tcp" if address.version == 4 else "tcp6")
    while time.monotonic() < deadline:
        status = process.poll()
        if status is not None:
            return status  # An already-connected observer can finish before this sample.
        listed = {row.split()[9] for row in table.read_text().splitlines()[1:]
                  if row.split()[1] == endpoint_hex and row.split()[3] == "0A"}
        try:
            sockets = {os.readlink(fd) for fd in Path(f"/proc/{process.pid}/fd").iterdir()}
        except FileNotFoundError:
            sockets = set()  # The relay may have just accepted or exited.
        if any(f"socket:[{ino}]" in sockets for ino in listed):
            print(f"Relay listening on {endpoint(host,port)}",file=sys.stderr,flush=True)
            return process.wait(timeout=max(0,deadline-time.monotonic()))
        time.sleep(0.05)
    raise subprocess.TimeoutExpired(process.args, timeout)


def service_source():
    """Use the existing host launch and cleanup sequence with the canonical session settings."""
    source = (BASE/"host_capture.py").read_text()
    # session.py also stages this source at launch time. Keep the system calls,
    # reservation, inventory, ownership recovery, and no-debug launch in one source.
    def region(start, end):
        if source.count(start) != 1 or source.count(end) != 1:
            raise ValueError("host capture lifecycle changed")
        return source[source.index(start):source.index(end,source.index(start))]

    ops = region("def nitro(*args):", "def interrupt(")
    start = region("    initial=enclaves()", "    with socket.socket() as s:")
    start = native.replace(start, "    launch=nitro(", "    launch_attempted=True\n    launch=nitro(")
    start = native.replace(start, "str(bundle/'service.eif')", "str(eif)")
    start = native.replace(start, "'fv-zdr-local-'+out.name", "enclave_name")
    start = native.replace(start, "(out/'launch.log').write_text(launch.stderr)", "")
    start = native.replace(start, "    policy=json.loads((bundle/'client-policy.json').read_bytes())\n", "")
    start = native.replace(start, "if (len(own)!=1", "if (len(report['running'])!=1 or len(own)!=1")
    start = native.replace(start, "policy[k.lower()]", "pcrs[k]")
    cleanup = region("        current=enclaves();", "    finally:\n        if reserved:")
    cleanup = native.replace(cleanup, "current=enclaves(); report['state_after_request']=current", "current=enclaves()")
    cleanup = native.replace(cleanup, "if enclave_id is None:", "if enclave_id is None and launch_attempted:")
    cleanup = native.replace(cleanup, "'fv-zdr-local-'+out.name", "enclave_name")
    cleanup = native.replace(cleanup, "(out/'cleanup.log').write_text(stopped.stdout+stopped.stderr)", "stopped.check_returncode()")
    return ops + """
before=read_pool()
additional_pages=262
requested=before+additional_pages
memory_mib=4620
enclave_id=None
reserved=launch_attempted=False
report=dict(requested_mib=memory_mib, vcpus=2, initial_small_hugepages=before, passed=False)
try:
""" + start + """
    validate_launch(report)
    with run_relay([relay,addr,str(cid)], stdout=subprocess.DEVNULL, stderr=sys.stderr) as process:
        try:
            report['relay_exit']=wait_relay(process,host,port,timeout)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
    if report['relay_exit'] != 0:
        raise ValueError('relay exited unsuccessfully')
except (Exception, KeyboardInterrupt) as exc:
    report['error']=str(exc) or type(exc).__name__
finally:
    try:
""" + cleanup + """
        if report['remaining_enclaves']:
            raise ValueError('enclave inventory was not cleared')
    except (Exception, KeyboardInterrupt) as exc:
        report['cleanup_error']=str(exc) or type(exc).__name__
    try:
        if reserved and report.get('remaining_enclaves') == []:
            current=read_pool()
            if before < current <= requested:
                write_pool(before)
        report['final_small_hugepages']=read_pool()
        report['passed']=('error' not in report and 'cleanup_error' not in report and
                          report.get('relay_exit')==0 and report['final_small_hugepages']==before)
    except (Exception, KeyboardInterrupt) as exc:
        report['cleanup_error']=str(exc) or type(exc).__name__
    write_result(out,report)
"""


def validate_launch(report):
    launch = report["launch"]
    if (type(launch["EnclaveCID"]) is not int or not 3 <= launch["EnclaveCID"] < 0xffffffff
            or type(launch["ProcessID"]) is not int or launch["ProcessID"] <= 0
            or launch["EnclaveName"] != ENCLAVE_NAME
            or launch["NumberOfCPUs"] != report["vcpus"] or launch["MemoryMiB"] != report["requested_mib"]
            or not isinstance(launch["CPUIDs"],list) or len(launch["CPUIDs"]) != report["vcpus"]
            or any(type(cpu) is not int or cpu < 0 for cpu in launch["CPUIDs"])
            or len(set(launch["CPUIDs"])) != report["vcpus"]
            or not all(report["running"][0].get(k) == v for k,v in launch.items())):
        raise ValueError("launch and running inventory disagree")


def write_result(out, report):
    pending = out/"result.tmp"
    pending.write_text(json.dumps(report,indent=2)+"\n")
    pending.replace(out/"result.json")


def serve(eif, relay, out, profile, host, port, timeout):
    addr = endpoint(host,port)
    if profile not in POSTFORK_PROFILES or type(timeout) is not int or timeout <= 0:
        raise ValueError("expected a postfork profile and a positive relay timeout")
    if os.uname().machine != "x86_64":
        raise ValueError("the enrolled relay requires a native x86-64 host")
    eif, relay = eif.resolve(strict=True), relay.resolve(strict=True)
    if native.sha(eif) != candidate(profile).image or native.sha(relay) != image_pins()["relay"]:
        raise ValueError("different service image or relay")
    env = dict(subprocess=subprocess, json=json, sys=sys, eif=eif, relay=relay, addr=addr,
               out=out, enclave_name=ENCLAVE_NAME, timeout=timeout, run_relay=subprocess.Popen,
               host=host,port=port,wait_relay=wait_relay,
               validate_launch=validate_launch, write_result=write_result,
               pcrs=supervised_evidence(profile)["image"]["pcrs"],
               pool=Path("/sys/devices/system/node/node0/hugepages/hugepages-2048kB"))
    code = compile(service_source(), "<standalone-service>", "exec")
    with socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) as guard:
        guard.bind(b"\0"+ENCLAVE_NAME.encode("ascii"))
        out.mkdir(mode=0o700)
        def stop(signum,frame):
            raise InterruptedError("stopping service")
        old_handler = signal.signal(signal.SIGTERM,stop)
        try:
            exec(code,env)
        finally:
            signal.signal(signal.SIGTERM,old_handler)
    return env["report"]["passed"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("eif",type=Path)
    parser.add_argument("relay",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--profile",required=True,choices=POSTFORK_PROFILES)
    parser.add_argument("--bind",required=True,help="private local IPv4 or IPv6 address")
    parser.add_argument("--port",required=True,type=int)
    parser.add_argument("--timeout",type=int,default=360,help="seconds for relay accept and transfer")
    args = parser.parse_args()
    raise SystemExit(0 if serve(args.eif,args.relay,args.out,args.profile,args.bind,args.port,args.timeout) else 1)
