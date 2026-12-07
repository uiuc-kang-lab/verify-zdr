"""Open private input only after the pinned caller acknowledges a fresh public challenge."""
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import socket

from late_input_control import FLIGHTS, LateInput

PROFILE = "caller-ready-before-stdin-v1"
DOMAIN = b"fv-zdr/prepared-caller-input-ready/v1\0"


def enrollment():
    return json.loads(Path(__file__).with_name("caller-ready-release.json").read_bytes())


def token(challenge, flights, nonce):
    fields = [bytes.fromhex(item) for item in (challenge,flights,nonce)]
    if any(len(field) != 32 for field in fields):
        raise ValueError("bad public readiness binding")
    return sha256(DOMAIN+b"".join(fields)).digest()


class ReadyInput(LateInput):
    def __init__(self, control, report):
        super().__init__(control)
        self.report = report

    def forwarded(self, name, data, mark, read_record):
        def confirmed(flights):
            if select.select([self.control],[],[],0)[0]:
                raise ValueError("unsolicited caller readiness")
            nonce = os.urandom(32).hex()
            public = token(self.report["public_challenge"],flights,nonce)
            self.control.sendall(b"Q"+public)
            reply, ancillary, flags, _ = self.control.recvmsg(33)
            if ancillary or flags & (socket.MSG_TRUNC|socket.MSG_CTRUNC) or reply != b"Y"+public:
                raise ValueError("incorrect caller readiness")
            self.report["caller_readiness"] = dict(profile=PROFILE,nonce=nonce,ack=reply.hex())
            mark(flights)
        super().forwarded(name,data,confirmed,read_record)


def verify(host, run, caller_pin):
    row = host.get("caller_readiness")
    if not isinstance(row,dict) or set(row) != {"profile","nonce","ack"} or row["profile"] != PROFILE:
        raise ValueError("missing caller readiness enrollment")
    if host["caller_sha256"] != caller_pin or host["input_boundary"] != "input-after-outer-handshake-v1":
        raise ValueError("different caller at readiness")
    digest = sha256()
    for name in FLIGHTS:
        body = (run/(name+".bin")).read_bytes()
        digest.update(len(body).to_bytes(4,"big")+body)
    flights = digest.hexdigest()
    if flights != host["public_opening_flights_sha256"]:
        raise ValueError("different public flights at readiness")
    expected = b"Y"+token(host["public_challenge"],flights,row["nonce"])
    if row["ack"] != expected.hex():
        raise ValueError("readiness differs from signed action or opening flights")
    return row
