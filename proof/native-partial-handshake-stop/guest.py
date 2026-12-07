"""Run each proper prefix through the unchanged linked second-flight reader and scheduler."""
import hashlib
import random
import re
import socket
import struct
import subprocess
import tempfile

from cursor_stage import require


def socket_run(qemu, cpu, guest, init, first, second, keys, cut):
    with tempfile.TemporaryFile() as source:
        peer,inside=socket.socketpair()
        with peer,inside:
            fd=inside.fileno()
            peer.settimeout(15)
            source.write(init+struct.pack("<Q",fd))
            source.seek(0)
            with subprocess.Popen([qemu,"-cpu",cpu,"-strace",guest],stdin=source,stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE,pass_fds=(fd,)) as child:
                try:
                    inside.close()
                    received=bytearray()
                    while len(received)<len(first):
                        part=peer.recv(len(first)-len(received))
                        if not part:
                            _,log=child.communicate(timeout=15)
                            raise ValueError(f"guest stopped before first flight ({child.returncode}): " + log.decode()[-1600:])
                        received.extend(part)
                    require(bytes(received)==first,"original emitted first flight")
                    if cut:
                        peer.sendall(second[:cut])
                    peer.shutdown(socket.SHUT_WR)
                    out,err=child.communicate(timeout=20)
                    require(child.returncode==0 and len(out)==304,"original client return: "+err.decode()[-1200:])
                    require(peer.recv(1)==b"","unexpected peer bytes after connect")
                finally:
                    if child.poll() is None:
                        child.kill()
                        child.wait()
    log=err.decode()
    rows=[(int(a),int(b)) for a,b in re.findall(
        rf"^\d+ recvfrom\({fd},[^,]*,(\d+),[^\n]*?\) = (-?\d+)$",log,re.M)]
    writes=[(int(a),int(b)) for a,b in re.findall(
        rf"^\d+ sendto\({fd},[^,]*,(\d+),[^\n]*?\) = (-?\d+)$",log,re.M)]
    require(rows and sum(n for _,n in writes)==52,"missing TCP first-flight/receive observation")
    offset=0
    for i,(want,count) in enumerate(rows):
        require(want==(4-offset if offset<4 else 52-offset) and 0<=count<=want,"native remaining input extent")
        if count==0:
            require(i==len(rows)-1 and cut<52,"premature or repeated EOF")
        offset+=count
    require(offset==cut,"source socket consumed a different prefix")
    if cut<52:
        require(rows[-1][1]==0 and (out[0],out[291])==(3,2),"original client Io result")
        expected=f"EOF {cut} {rows[-1][0]} 1 0"
    else:
        require(out[:64]==keys and out[291]==0 and out[192:288]==first[4:]+second[4:],"full-frame native channel")
        expected="COMPLETE 52 0 1 1"
    # Feed each real syscall's demand and return to the original scheduler on the same bytes.
    payload=f"{received.hex()} {second.hex()} "+",".join(f"{a}/{b}" for a,b in rows)
    return payload,expected


def compare(root, native, work, tools, simulator, pins):
    from second_flight_ingress_vectors import BASE,NAME,digest,exchange,fixtures,flight,hkdf

    guest,_=fixtures(native,{},work,tools["clang"],tools["lld"],{"client":pins["client_elf_sha256"]})
    rng=random.Random(20261128252)
    a,sk,b,binding=(rng.randbytes(32) for _ in range(4))
    remote=exchange(sk,BASE)
    ck,h,first=flight(NAME,digest(digest(NAME+binding)+remote),a,remote)
    ck,_,second=flight(ck,h,b,exchange(a,BASE))
    keys=b"".join(hkdf(ck,b""))
    first=b"\x00\x00\x00\x30"+first
    second=b"\x00\x00\x00\x30"+second
    cases={}
    for cpu in ("max","cortex-a53"):
        rows=[socket_run(tools["qemu"],cpu,guest,a+remote+binding,first,second,keys,k) for k in range(53)]
        payload="\n".join(x for x,_ in rows)+"\n"
        p=subprocess.run([simulator],input=payload,text=True,capture_output=True,timeout=30)
        require(p.returncode==0 and p.stdout.splitlines()==[y for _,y in rows],"source/native fragment comparison: "+p.stderr)
        cases[cpu]={"proper_offsets":[int(y.split()[1]) for _,y in rows[:-1]],
                    "eof_demand_bytes":[int(y.split()[2]) for _,y in rows[:-1]], "eof_private_result":[3,2],
                    "positive_full_frame":p.stdout.splitlines()[-1],"after_EOF_addressed_calls":0}
    return {"runner_sha256":hashlib.sha256(guest.read_bytes()).hexdigest(),
            "first_frame_sha256":hashlib.sha256(first).hexdigest(),"second_frame_sha256":hashlib.sha256(second).hexdigest(),
            "profiles":cases}
