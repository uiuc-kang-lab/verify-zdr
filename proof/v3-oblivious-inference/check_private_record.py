"""Exercise the pinned private producer's distinct record and no-record paths."""
import argparse
from pathlib import Path
import select
import struct
import subprocess
import tempfile
import time

from addressed_reference import decode_record, open_process, AddressedReference, REFERENCE, WEIGHTS, digest, open_record, prepare_record


def check(binary, weights):
    if digest(binary)!=REFERENCE or digest(weights)!=WEIGHTS:
        raise ValueError("different private producer or Qwen weights")
    with tempfile.TemporaryDirectory() as directory:
        for words,present in (((1,151645,0),True),((0,0,0),False),((2,151669,0),False)):
            reader=AddressedReference(Path(directory)/"notification",1,binary,start_ns=time.monotonic_ns())
            try:
                reader.ready_record=struct.pack(">4sIII",b"V3A1",*words)
                reader.public_received.publish(b"\x01",time.monotonic_ns())
                reader.tx.send(reader.ready_record)
                reader.consume_announced()
                if reader.private_text_present!=present or reader.private_answer!=b"":
                    raise ValueError("different private text presence or bytes")
            finally:
                reader.__exit__(None,None,None)
    prompt="Привет!".encode()
    ordinary=prepare_record(binary,weights,prompt)
    if open_record(binary,ordinary)!="Прив".encode():
        raise ValueError("different private answer for the paired fixture")
    with open_process(binary) as child:
        try:
            if select.select([child.stdout],[],[],0)[0]:
                raise ValueError("private output before record")
            if decode_record(binary,ordinary,{},child)!="Прив".encode():
                raise ValueError("prestarted private reader differed")
        finally:
            if child.poll() is None:
                child.kill()
    with tempfile.TemporaryDirectory() as tmp:
        model=Path(tmp)/"nonfinite.bf16"
        # A full-size sparse zero model with a single BF16 quiet NaN.
        with model.open("wb") as stream:
            stream.truncate(weights.stat().st_size)
            stream.write(bytes.fromhex("c07f"))
        rejected=prepare_record(binary,model,prompt)
        if rejected!=b"V3A1"+bytes(12) or open_record(binary,rejected):
            raise ValueError("numerical failure did not produce a padded rejection")
        missing=subprocess.run([binary,"prepare",Path(tmp)/"absent.bf16"],input=prompt,
                               capture_output=True,timeout=240)
        if missing.returncode==0 or missing.stdout:
            raise ValueError("missing weights produced a record")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("weights",type=Path)
    cli.add_argument("--native-parsers",nargs=2,type=Path,metavar=("DISPATCHER_CLIENT","Z3"))
    args=cli.parse_args()
    check(args.binary,args.weights)
    if args.native_parsers:
        from check_cache import instructions
        from check_client_reply import parser
        from development_profiles import DISPATCH_REAL
        client,z3=args.native_parsers
        if digest(client)!=DISPATCH_REAL:
            raise ValueError("different dispatcher client")
        for binary in (client,args.binary):
            parser(instructions(binary,"7v3_wire12decode_reply","T"),z3)
        print("verified both native reply parsers on all 16-byte bodies")
    print("verified Qwen answer, padded numerical failure and absent record on setup failure")
