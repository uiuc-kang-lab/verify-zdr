"""Run a measured recipient/origin and the independently enrolled Qwen service."""
from contextlib import ExitStack, contextmanager, nullcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import time
import uuid

from canonical_candidate_profile import FIXED_READER_RECIPIENT, candidate, supervised_evidence

CPU_POOL=Path("/sys/module/nitro_enclaves/parameters/ne_cpus")
CPU_ROOT=Path("/sys/devices/system/cpu")
PAGES=Path("/sys/devices/system/node/node0/hugepages/hugepages-2048kB")
LOCK=Path("/run/lock/v3-recipient-pair.lock")


def receipt_version(identity,*,stack_response_wire=False):
    profiles=((2,"recipient-pair-stack-wire"),) if stack_response_wire else (
        (1,"recipient-pair-fixture"),(2,"recipient-pair-v2-fixture"))
    for version,directory in profiles:
        pinned=Path(__file__).with_name(directory)/"guest-image.json"
        if pinned.is_file() and identity==json.loads(pinned.read_bytes()):
            return version
    raise ValueError("guest image differs from the project-enrolled recipient")


def enrolled_guest(identity):
    receipt_version(identity)
    return identity


def nitro(*args,record_pid=None):
    argv=["nitro-cli",*map(str,args)]
    if record_pid is None:
        return json.loads(subprocess.check_output(argv,timeout=150))
    with subprocess.Popen(argv,stdout=subprocess.PIPE) as child:
        record_pid(child.pid)
        try:
            output,_=child.communicate(timeout=150)
        except BaseException:
            child.kill()
            child.wait()
            raise
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode,argv,output=output)
        return json.loads(output)


def cpu_set(value):
    out=set()
    for part in value.strip().split(","):
        numbers=part.split("-")
        if len(numbers)>2 or any(not n.isdecimal() for n in numbers):
            raise ValueError("invalid CPU set")
        first,last=int(numbers[0]),int(numbers[-1])
        if not first<=last or last>=4096:
            raise ValueError("invalid CPU interval")
        out.update(range(first,last+1))
    return out


def usable_pair(extra):
    if len(extra)!=2 or 0 in extra:
        raise ValueError("a second complete non-boot core is required")
    for n in extra:
        node=CPU_ROOT/f"cpu{n}"/"node0"
        siblings=CPU_ROOT/f"cpu{n}"/"topology/thread_siblings_list"
        if not node.is_dir() or cpu_set(siblings.read_text())!=extra:
            raise ValueError("additional CPUs must be one online sibling pair on NUMA node zero")
    for process in Path("/proc").glob("[0-9]*"):
        if not (process/"exe").exists():
            continue
        for task in (process/"task").glob("[0-9]*"):
            try:
                if os.sched_getaffinity(int(task.name))<=extra:
                    raise ValueError(f"task {task.name} is pinned to the requested CPUs")
            except ProcessLookupError:
                continue


@contextmanager
def reserve(extra,guest_mib,report):
    with LOCK.open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        original=CPU_POOL.read_text().strip()
        service=cpu_set(original)
        online=(CPU_ROOT/"online").read_text().strip()
        pages=PAGES/"nr_hugepages"
        before=int(pages.read_text())
        additional=262+guest_mib//2
        if (len(service)!=2 or not extra<=cpu_set(online) or extra & service or
                guest_mib<=0 or guest_mib%2 or nitro("describe-enclaves")):
            raise ValueError("expected an unused two-vCPU service pool and a separate online core")
        usable_pair(extra)
        expanded=service|extra
        report.update(initial_cpu_pool=original,initial_online=online,initial_small_hugepages=before)
        try:
            CPU_POOL.write_text(",".join(map(str,sorted(expanded))))
            if cpu_set(CPU_POOL.read_text())!=expanded:
                raise ValueError("CPU reservation incomplete")
            pages.write_text(str(before+additional))
            if int(pages.read_text())!=before+additional or int((PAGES/"free_hugepages").read_text())<additional:
                raise ValueError("insufficient free small hugepages")
            yield sorted(service)
        finally:
            report["remaining_enclaves"]=nitro("describe-enclaves")
            if report["remaining_enclaves"]:
                raise RuntimeError("cannot restore a CPU pool while an enclave is running")
            if int(pages.read_text()) not in range(before,before+additional+1):
                raise RuntimeError("another operation changed the hugepage allocation")
            pages.write_text(str(before))
            current=CPU_POOL.read_text().strip()
            if current and cpu_set(current) not in (service,expanded):
                raise RuntimeError("another operation changed the enclave CPU pool")
            if current!=original:
                CPU_POOL.write_text(original)
            report.update(final_cpu_pool=CPU_POOL.read_text().strip(),
                          final_online=(CPU_ROOT/"online").read_text().strip(),
                          final_small_hugepages=int(pages.read_text()))
            if (report["final_cpu_pool"],report["final_online"],report["final_small_hugepages"])!=(original,online,before):
                raise RuntimeError("enclave resource restoration incomplete")


@contextmanager
def launched(image,role,cpus,mib,pcrs,report):
    # A random per-attempt name allows recovery if CLI output is interrupted
    # between successful kernel creation and the JSON return.
    name=f"v3-{role}-{uuid.uuid4().hex[:12]}"
    try:
        launch=nitro("run-enclave","--enclave-name",name,"--cpu-ids",*cpus,"--memory",mib,"--eif-path",image)
        state,=[x for x in nitro("describe-enclaves") if x["EnclaveName"]==name]
        if (state["State"]!="RUNNING" or state["Flags"]!="NONE" or set(state["CPUIDs"])!=set(cpus)
                or state["MemoryMiB"]!=mib or not all(state.get(k)==v for k,v in launch.items())
                or not all(state["Measurements"].get(k)==v for k,v in pcrs.items())):
            raise ValueError(f"wrong {role} measurements, debug flag or assigned resources")
        report[role]=state
        yield state["EnclaveCID"]
    finally:
        record_pid=None
        if role=="recipient" and report.get("caller_launch_profile")=="prepared-detached-v1":
            record_pid=lambda pid:report.update(recipient_teardown_cli_pid=pid)
        for entry in nitro("describe-enclaves",record_pid=record_pid):
            if entry["EnclaveName"]==name:
                nitro("terminate-enclave","--enclave-id",entry["EnclaveID"])


@contextmanager
def pair(service_image,guest_image,guest_enrollment,extra,guest_mib,report):
    def sha(path):
        h=hashlib.sha256()
        with path.open("rb") as f:
            for chunk in iter(lambda:f.read(2**20),b""):
                h.update(chunk)
        return h.hexdigest()
    from joined_service_enrollment import PROFILE, release, service_profile
    selected = report.get("service_worker_profile")
    if selected is not None and (selected != PROFILE or guest_enrollment != release()["recipient"]):
        raise ValueError("different joined service or matching origin")
    service_record, _ = service_profile(selected == PROFILE)
    if (sha(service_image)!=service_record["image"]["image_sha256"] or
            sha(guest_image)!=guest_enrollment["image_sha256"] or
            set(guest_enrollment["pcrs"])!={"PCR0","PCR1","PCR2"}):
        raise ValueError("different enrolled service or recipient image")
    with ExitStack() as stack:
        service_cpus=stack.enter_context(reserve(extra,guest_mib,report))
        service=stack.enter_context(launched(service_image,"service",service_cpus,4620,
            service_record["image"]["pcrs"],report))
        guest=stack.enter_context(launched(guest_image,"recipient",sorted(extra),guest_mib,
                                            guest_enrollment["pcrs"],report))
        if not 3<service<2**32-1 or not 3<guest<2**32-1 or service==guest:
            raise ValueError("different independent enclave CIDs required")
        yield service,guest


def connect(cid,port,deadline):
    while True:
        peer=socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM)
        try:
            peer.settimeout(max(.01,deadline-time.monotonic()))
            peer.connect((cid,port))
            return peer
        except (OSError,KeyboardInterrupt) as err:
            peer.close()
            if not isinstance(err,OSError) or time.monotonic()>=deadline:
                raise
            time.sleep(.1)


def exact(stream,n):
    data=bytearray()
    while len(data)<n:
        chunk=stream.recv(n-len(data))
        if not chunk:
            raise ValueError("truncated public record")
        data.extend(chunk)
    return bytes(data)


def frame(stream,low,high):
    size=int.from_bytes(exact(stream,4),"big")
    if not low<=size<=high:
        raise ValueError("public frame outside its protocol bounds")
    return exact(stream,size)


def proxy(listener,service_cid,guest_cid,deadline,out,report,*,upstream=None):
    peer,addr=listener.accept()
    with peer:
        if addr[0]!=guest_cid:
            raise ValueError("service connection did not originate in the addressed guest")
        peer.settimeout(max(.1,deadline-time.monotonic()))
        with (connect(service_cid,5000,deadline) if upstream is None else nullcontext(upstream)) as service:
            if upstream is not None:
                service.settimeout(max(.01,deadline-time.monotonic()))
            # Only these first two unauthenticated/public handshake records
            # are archived. All later encrypted protocol records are relayed.
            read=frame
            def write(stream,data):
                stream.sendall(len(data).to_bytes(4,"big")+data)
            serial="service_relay_profile" in report
            if serial:
                from private_fixed_relay import read_frame as read,write_frame as write
                from serial_service_proxy import PROFILE,NATIVE_PROFILE,complete
                if report["service_relay_profile"]==NATIVE_PROFILE:
                    from native_serial_bytes import read_frame as read,write_frame as write
                elif report["service_relay_profile"]!=PROFILE:
                    raise ValueError("unrecognized inner service relay")
            challenge=read(peer,32,32)
            write(service,challenge)
            offer=read(service,177,12438)
            report["offer_observed_at"]=int(time.time())
            (out/"service-challenge.bin").write_bytes(challenge)
            (out/"service-offer.bin").write_bytes(offer)
            write(peer,offer)
            if serial:
                complete(peer,service,read,write)
                return
            def copy(source,dest):
                # One reusable byte keeps the number of forwarding calls independent
                # of socket fragmentation, including on a short final flight.
                byte=bytearray(1)
                while source.recv_into(byte):
                    dest.sendall(byte)
                try:
                    dest.shutdown(socket.SHUT_WR)
                except OSError as err:
                    import errno
                    if err.errno!=errno.ENOTCONN:
                        raise
            from concurrent.futures import ThreadPoolExecutor
            with ThreadPoolExecutor(max_workers=2) as workers:
                a=workers.submit(copy,peer,service)
                b=workers.submit(copy,service,peer)
                try:
                    a.result(timeout=max(.1,deadline-time.monotonic()))
                    b.result(timeout=max(.1,deadline-time.monotonic()))
                finally:
                    for sock in (peer,service):
                        try:
                            sock.shutdown(socket.SHUT_RDWR)
                        except OSError:
                            pass


def public_nonce(text):
    if re.fullmatch(r"[0-9a-f]{64}",text) is None:
        raise ValueError("expected a 32-byte lowercase hex challenge")
    return bytes.fromhex(text)


def collect(service,guest,identity,extra,guest_mib,selector,out,timeout=600,*,caller_challenge=None,stack_response_wire=False):
    if selector not in (0,1) or timeout<=0:
        raise ValueError("invalid fixture selector or timeout")
    receipt_version(identity,stack_response_wire=stack_response_wire)
    traced_challenge=os.environ.get("V3_HOST_LIFECYCLE_CHALLENGE")
    if caller_challenge is not None and (type(caller_challenge) is not bytes or len(caller_challenge)!=32):
        raise ValueError("invalid caller challenge")
    if traced_challenge is None:
        challenge=os.urandom(32) if caller_challenge is None else caller_challenge
        report={}
    else:
        if re.fullmatch(r"[0-9a-f]{64}",traced_challenge) is None:
            raise ValueError("invalid public lifecycle challenge")
        challenge=bytes.fromhex(traced_challenge)
        if caller_challenge is not None and caller_challenge!=challenge:
            raise ValueError("caller and lifecycle challenges differ")
        report={"host_lifecycle_root_tid":os.getpid()}
    report.update(public_challenge=challenge.hex(),selector=selector)
    def completion(control,out,report):
        control.sendall(challenge+bytes([selector]))
        document=frame(control,1,16384)
        if control.recv(1):
            raise ValueError("extra bytes after public completion")
        report["completion_observed_at"]=int(time.time())
        (out/"completion.cose").write_bytes(document)
    run_exchange(service,guest,identity,extra,guest_mib,out,timeout,report,5120,completion)


def run_exchange(service,guest,identity,extra,guest_mib,out,timeout,report,port,exchange):
    from concurrent.futures import ThreadPoolExecutor
    out.mkdir()
    (out/"guest-image.json").write_text(json.dumps(identity,indent=2)+"\n")
    try:
        with socket.socket(socket.AF_VSOCK,socket.SOCK_STREAM) as listener:
            listener.bind((socket.VMADDR_CID_ANY,5110))
            listener.listen(1)
            with pair(service,guest,identity,extra,guest_mib,report) as (sid,gid):
                deadline=time.monotonic()+timeout
                listener.settimeout(timeout)
                with connect(gid,port,deadline) as control, ExitStack() as sockets, ThreadPoolExecutor(max_workers=1) as thread:
                    from late_input_control import PROFILE as LATE_INPUT
                    upstream=None
                    if "service_connect_profile" in report:
                        if report["service_connect_profile"]!="before-proxy-birth-v1" or report.get("input_boundary")!=LATE_INPUT:
                            raise ValueError("unexpected service preconnection profile")
                        upstream=sockets.enter_context(connect(sid,5000,deadline))
                        remote=upstream.getpeername()
                        if remote!=(sid,5000):
                            raise ValueError("preconnected service has an unexpected peer")
                        report["service_connection_before_proxy"]={"cid":remote[0],"port":remote[1],"pid":os.getpid()}
                    if report.get("input_boundary") in ("service-proxy-birth-v1",LATE_INPUT):
                        import threading
                        started=threading.Event()
                        def serve():
                            report["input_proxy_tid"]=threading.get_native_id()
                            started.set()
                            proxy(listener,sid,gid,deadline,out,report,upstream=upstream)
                        worker=thread.submit(serve)
                        if not started.wait(max(0,deadline-time.monotonic())):
                            raise TimeoutError("service proxy did not reach the input boundary")
                    else:
                        worker=thread.submit(proxy,listener,sid,gid,deadline,out,report)
                    try:
                        require_relay=exchange(control,out,report) is not False
                    finally:
                        try:
                            listener.shutdown(socket.SHUT_RDWR)
                        except OSError:
                            pass
                    try:
                        worker.result(timeout=max(.1,deadline-time.monotonic()))
                    except OSError as err:
                        if require_relay:
                            raise
                        report["incomplete_relay_errno"]=err.errno
    except BaseException as err:
        report["error"]=str(err) or type(err).__name__
        raise
    finally:
        (out/"host.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("service","guest","guest_enrollment","out"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--extra-cpus",required=True,type=cpu_set)
    cli.add_argument("--guest-mib",type=int,default=512)
    cli.add_argument("--selector",type=int,choices=(0,1),required=True)
    cli.add_argument("--timeout",type=int,default=600)
    cli.add_argument("--challenge",type=public_nonce,help="fresh 32-byte hex nonce supplied by the relying party")
    cli.add_argument("--stack-response-wire",action="store_true",help="use the enrolled inline response-buffer candidate")
    args=cli.parse_args()
    collect(args.service,args.guest,json.loads(args.guest_enrollment.read_text()),
            args.extra_cpus,args.guest_mib,args.selector,args.out,args.timeout,caller_challenge=args.challenge,
            stack_response_wire=args.stack_response_wire)
