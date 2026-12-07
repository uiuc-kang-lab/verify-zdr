"""Host-chosen grant, delay and stop on the development relay's public request callback."""
import json
import socket
import time
from pathlib import Path


def policy(action, delay_ms):
    if action not in ("grant","stop") or type(delay_ms) is not int or delay_ms<0:
        raise ValueError("invalid public grant policy")
    return dict(action=action,delay_ms=delay_ms)


class GrantStopped(InterruptedError):
    """The public host ended the experiment at this prefix."""


class GrantSimulator:
    """Online view of this host's commands and observed write result."""
    def __init__(self,tape):
        self._tape=tape

    @property
    def events(self):
        # One append publishes the event to both views. There is no second
        # queue or delivery callback on which an observer could stop.
        return [{k:e[k] for k in ("kind","at_ns","value") if k in e}
                for e in self._tape.copy()]

    @property
    def outcome(self):
        # A host command alone never authorizes simulated protected work.
        if not self._tape:
            return None
        kind=self._tape[-1]["kind"]
        return kind if kind in ("accepted","write_error","short_write","stop") else None


class PublicGrant:
    def __init__(self,plan):
        self.plan=policy(**plan)
        self.host=[]
        self.simulator=GrantSimulator(self.host)

    def emit(self,kind,at_ns,value=None):
        event=dict(kind=kind,at_ns=at_ns)
        if value is not None:
            event["value"]=value
        self.host.append(event)

    def run(self,fd,events,write):
        if self.host:
            raise ValueError("second public grant decision")
        delay=self.plan["delay_ms"]
        if delay:
            now=time.monotonic_ns()
            self.emit("delay",now,delay)
            target=now+delay*1_000_000
            while (remaining:=target-time.monotonic_ns())>0:
                time.sleep(min(remaining,60_000_000_000)/1_000_000_000)
        action=self.plan["action"]
        self.emit(action,time.monotonic_ns())
        if action=="stop":
            raise GrantStopped("public host stopped before the grant")
        try:
            write(fd,events)
        except OSError as error:
            self.emit("write_error",time.monotonic_ns(),error.errno)
            raise
        except ValueError:
            self.emit("short_write",time.monotonic_ns())
            raise
        self.emit("accepted",time.monotonic_ns())

    def admit(self,port,envelope):
        """On the trusted input owner, publish one whole request as the grant."""
        if type(envelope) is not bytes or len(envelope)!=1052:
            raise ValueError("admission requires one fixed-width request")
        if (port.family!=socket.AF_UNIX or port.getsockopt(socket.SOL_SOCKET,socket.SO_TYPE)!=socket.SOCK_DGRAM
                or port.getpeername() not in ("",b"")):
            raise ValueError("admission requires a private Unix datagram socketpair")
        def publish(fd,events):
            if port.send(envelope,socket.MSG_DONTWAIT)!=len(envelope):
                raise ValueError("incomplete admission datagram")
        self.run(port.fileno(),{},publish)

    def record(self):
        # Freeze a single append-only prefix even if the writer is completing.
        host = [event.copy() for event in self.host.copy()]
        return dict(policy=self.plan.copy(), host=host, simulator=GrantSimulator(host).events)


def check(record,request_ns,wake=None,*,complete=True):
    plan=policy(**record["policy"])
    host=record["host"]
    if host!=record["simulator"]:
        raise ValueError("simulator and public grant prefix differ")
    expected=["delay"] if plan["delay_ms"] else []
    expected.append(plan["action"])
    kinds=[e["kind"] for e in host]
    terminal=None
    if plan["action"]=="grant":
        if len(kinds)>len(expected):
            terminal=kinds[-1]
            if terminal not in ("accepted","write_error","short_write"):
                raise ValueError("invalid public grant return")
            expected.append(terminal)
    elif len(kinds)==len(expected):
        terminal="stop"
    if kinds!=expected[:len(kinds)] or (complete and terminal is None):
        raise ValueError("public command or outcome differs from policy")
    previous=request_ns
    for e in host:
        kind=e["kind"]
        fields={"kind","at_ns"}
        if kind in ("delay","write_error"):
            fields.add("value")
        if set(e)!=fields or type(e["at_ns"]) is not int or e["at_ns"]<previous:
            raise ValueError("public grant observation fields or ordering differ")
        previous=e["at_ns"]
        if kind=="delay":
            if e["value"]!=plan["delay_ms"] or type(e["value"]) is not int:
                raise ValueError("different observed delay command")
            previous+=plan["delay_ms"]*1_000_000
        if kind=="write_error" and (type(e["value"]) is not int or e["value"]<=0):
            raise ValueError("invalid public grant errno")
    if wake is not None:
        if (terminal!="accepted" or not host[-2]["at_ns"]<=wake["standby_signal_ns"]
                or not wake["standby_return_ns"]<=host[-1]["at_ns"]<=wake["startup_wake_ns"]):
            raise ValueError("public grant outcome differs from observed worker grant")
    return dict(policy=plan,outcome=terminal)


def collector_response_capacity(grant_view, requested):
    """Cap a client-side response count using the serial collector's current grant view.

    Evaluate at the return being modeled. A snapshot from read entry can be
    stale when a blocked receive completes. Use only on this collector's
    grant-controlled response leg, after consumption of the handshake frames.
    """
    if type(requested) is not int or requested < 0:
        raise ValueError("expected a nonnegative response read size")
    return requested if grant_view.outcome == "accepted" else 0


def collector_response_floor(record, request_ns, *, before_snapshot_ns=None):
    """Lower bound from the serial collector's public prefix.

    before_snapshot_ns, when supplied, is a monotonic sample taken before
    copying this prefix of the same epoch. A later replay time is invalid.
    """
    for stamp in (request_ns,) if before_snapshot_ns is None else (request_ns,before_snapshot_ns):
        if type(stamp) is not int or stamp < 0:
            raise ValueError("expected a nonnegative monotonic timestamp")
    outcome = check(record, request_ns, complete=False)["outcome"]
    if outcome in ("stop", "short_write", "write_error"):
        return None
    events = record["simulator"]
    floor = request_ns
    if events:
        last = events[-1]
        floor = last["at_ns"]
        if last["kind"] == "delay":
            floor += last["value"] * 1_000_000
    if outcome is None and before_snapshot_ns is not None:
        floor = max(floor, before_snapshot_ns)
    return floor


def enrolled():
    port=Path("/standby-port/grant-policy.json")
    return PublicGrant(json.loads(port.read_bytes())) if port.exists() else None


def stopped_offer(folder, verifier, local_policy, launch, *, before_request=False):
    import subprocess
    from datetime import datetime
    from replay_session import NAMES,WIDTHS
    frames={}
    with (folder/"public-frames.bin").open("rb") as stream:
        count = 4 if before_request else 5
        for name,(lo,hi) in zip(NAMES[:count],WIDTHS[:count]):
            header=stream.read(4)
            size=int.from_bytes(header,"big")
            if len(header)!=4 or not lo<=size<=hi:
                raise ValueError("invalid stopped frame width")
            frames[name]=stream.read(size)
            if len(frames[name])!=size:
                raise ValueError("incomplete stopped frame")
        if stream.read(1):
            raise ValueError("extra bytes after stopped frame prefix")
    # Reverify validity at the recorded end of the launch; the partial
    # collector does not produce its normal offer-observed clock sample.
    at=int(datetime.fromisoformat(launch["finished_utc"]).timestamp())
    receipt=json.loads(subprocess.check_output([verifier,local_policy,frames["challenge"].hex(),str(at)],
                                              input=frames["offer"]))
    return receipt, {name: len(body) for name, body in frames.items()}


def check_stopped_epoch(folder,verifier):
    import hashlib
    from replay_session import DISPATCH_CLIENTS,PROFILES,VERIFIER
    record=json.loads((folder/"public-grant.json").read_bytes())
    result=check(record,record["request_ns"])
    if result["outcome"]!="stop":
        raise ValueError("expected a stopped public grant")
    launch=json.loads((folder/"result.json").read_bytes())
    if "error" not in launch or launch["remaining_enclaves"] or launch["final_small_hugepages"]:
        raise ValueError("expected interrupted launch and completed fixture cleanup")
    local_policy=folder/"policy.json"
    if (hashlib.sha256(verifier.read_bytes()).hexdigest()!=VERIFIER
            or hashlib.sha256(local_policy.read_bytes()).hexdigest() not in {p.policy for p in PROFILES if p.client in DISPATCH_CLIENTS}):
        raise ValueError("different verifier or dispatcher policy")
    receipt, widths = stopped_offer(folder, verifier, local_policy, launch)
    return dict(**result, offer=receipt, frame_widths=widths)


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser(description="Check the enrolled relay's public grant tape at a chosen event count.")
    cli.add_argument("record",type=Path)
    cli.add_argument("--prefix-events",type=int)
    cli.add_argument("--verify-stopped-epoch",type=Path,metavar="VERIFIER")
    opts=cli.parse_args()
    record=json.loads(opts.record.read_bytes())
    count=opts.prefix_events
    if count is not None:
        if not 0<=count<=min(len(record["host"]),len(record["simulator"])):
            cli.error("prefix exceeds available history")
        record=dict(record,host=record["host"][:count],simulator=record["simulator"][:count])
    if opts.verify_stopped_epoch:
        if count is not None or opts.record.name!="public-grant.json":
            cli.error("stopped epoch verification requires its terminal public-grant.json")
        result=check_stopped_epoch(opts.record.parent,opts.verify_stopped_epoch)
    else:
        result=check(record,record["request_ns"],complete=count is None)
    print(json.dumps(result,indent=2))
