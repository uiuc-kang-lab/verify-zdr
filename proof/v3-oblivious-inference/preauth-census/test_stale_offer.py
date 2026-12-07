"""Run inside a network-isolated container with the fixed client and policy mounted at /opt/v3."""
import argparse
from contextlib import closing
import os
from pathlib import Path
import socket
import struct
import subprocess
from threading import Thread


def check(probe, offer_file, require_config):
    source, writer = os.pipe()
    frame_reader, frame_writer = os.pipe()
    record = bytes([64])+bytes(range(64))
    try:
        os.write(writer,record)
        os.close(writer)
        offer = offer_file.read_bytes()
        with closing(socket.socket()) as server:
            server.bind(("127.0.0.1",0))
            server.listen()
            server.settimeout(8)
            def reply():
                client,_ = server.accept()
                with client, client.makefile("rb") as incoming:
                    assert incoming.read(4)==bytes.fromhex("00000020")
                    assert len(incoming.read(32))==32
                    client.sendall(struct.pack(">I",len(offer))+offer)
            peer = Thread(target=reply)
            peer.start()
            result = subprocess.run([str(probe),"/opt/v3/policy.json",f"127.0.0.1:{server.getsockname()[1]}","2"],
                stdin=source,pass_fds=(frame_writer,),capture_output=True,timeout=15,env={
                    "V3_TRUSTED_CLIENT_ROLE":"genuine","V3_PRIVATE_FRAME_FD":str(frame_writer),
                    "V3_CHECKPOINT_SOCKET":"/unused","V3_CHECKPOINT_MONOTONIC_NS":"1","V3_NOTIFICATION_CPU":"0"})
            peer.join()
        report = result.stdout
        assert result.returncode==5 and len(report)==4112 and report[:6]==b"PCS1\x05\x00"
        count = int.from_bytes(report[6:8],"big")
        rows = list(struct.iter_unpack(">HBB",report[16:16+4*count]))
        assert rows[0]==(322,8,1) and (42,7,1) in rows and (45,7,1) in rows
        if require_config:
            assert (257,9,0) in rows
        assert all(r[2]!=2 for r in rows) and not any(report[16+4*count:])
        assert os.read(source,66)==record and not result.stderr
        return count
    finally:
        for fd in (source,frame_reader,frame_writer):
            os.close(fd)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe",type=Path)
    parser.add_argument("public_offer",type=Path)
    parser.add_argument("--require-config",action="store_true",help="require a recent offer which reaches the OpenSSL path")
    args=parser.parse_args()
    print(f"Rejected stale challenge, {check(args.probe,args.public_offer,args.require_config)} reviewed calls, all stdin bytes preserved")
