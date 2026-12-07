"""Replay the Poly1305 HOL article with the standard logical core and prime library."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

MARKER = "EXPOSED_POLY_ROOTS_CLOSED"


def article_with_control(source):
    # The mutation reruns the original tactic with only the numerical conclusion changed.
    a = source.index("let POLY1305_EIGHT_LIFTS = prove")
    b = source.index(";;",a)
    proof = source[a:b].split(" = ",1)[1]
    old = "CARD(UNIONS {poly1305_roots d a z j | j IN (0..7)}) <= 8 * d"
    if proof.count(old)!=1:
        raise ValueError("ambiguous kernel control")
    changed = proof.replace(old,old.replace("8 * d","7 * d"))
    ending = 'print_endline "'+MARKER+'";;'
    if source.count(ending)!=1:
        raise ValueError("missing terminal proof marker")
    test = ('let seven_rejected = try ignore('+changed+'); false with Failure _ -> true;;\n'
            'if not seven_rejected then failwith "kernel accepted seven lifts";;\n')
    return source.replace(ending,test+ending)


def run(args, helper, article):
    hol = args.hol.resolve()
    source_count = helper.pinned(hol)
    env = dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE="1")
    with tempfile.TemporaryDirectory(prefix="poly1305-hol-") as tmp:
        work = Path(tmp)
        if args.hol_fifo:
            pre = "open Hol_lib;; open Hol_loader;; open Base;;\n"
            pre += "".join(f"open Guarded{i:02};;\n" for i in range(20))
            (work/"exposedpoly.ml").write_text(pre+article)
            pp = subprocess.check_output([hol/"hol.sh","-pp"],text=True,env=env).strip()
            inc = ["-I",str(hol),"-I","+unix",*(a for p in args.hol_include for a in ("-I",str(p.resolve())))]
            subprocess.run(["ocamlopt.opt","-pp",pp,*inc,"-w","-a","-c","exposedpoly.ml"],cwd=work,env=env,check=True)
            subprocess.run(["ocamlopt.opt","-shared",*inc,"exposedpoly.cmx","-o","exposedpoly.cmxs"],cwd=work,env=env,check=True)
            with tempfile.TemporaryDirectory(dir=args.hol_shared) as staged:
                module = Path(staged).resolve()/"exposedpoly.cmxs"
                shutil.copyfile(work/module.name,module)
                fd = os.open(args.hol_fifo,os.O_WRONLY|os.O_NONBLOCK)
                try:
                    os.write(fd,(str(module)+"\n").encode())
                finally:
                    os.close(fd)
                log = Path(str(module)+".log")
                deadline = time.monotonic()+600
                while time.monotonic()<deadline:
                    result = log.read_bytes() if log.exists() else b""
                    if b"BOUNDARY KERNEL JOB PASSED" in result or b"Dynlink.Error" in result:
                        break
                    time.sleep(0.5)
                if MARKER.encode() not in result or b"BOUNDARY KERNEL JOB PASSED" not in result:
                    raise ValueError("kernel article failed: "+result[-650:].decode(errors="replace"))
        else:
            path = work/"exposedpoly.ml"
            path.write_text('needs "Library/pocklington.ml";;\nneeds "Library/primitive.ml";;\n'+article)
            command = helper.cold_toplevel(hol,work,env)
            text = ("Hol_loader.use_file_raise_failure := true;;\ntry loadt "+json.dumps(str(path))+
                    "; exit 0 with ex -> prerr_endline(Printexc.to_string ex); exit 1;;\n")
            log = work/"hol.log"
            with log.open("wb") as output:
                result = subprocess.run(command,input=text.encode(),stdout=output,stderr=subprocess.STDOUT,
                                        cwd=hol,env=env,timeout=21600)
            with log.open("rb") as inp:
                inp.seek(max(0,inp.seek(0,os.SEEK_END)-65536))
                tail = inp.read()
            if result.returncode or MARKER.encode() not in tail:
                raise ValueError("cold kernel article failed: "+tail[-650:].decode(errors="replace"))
    return source_count
