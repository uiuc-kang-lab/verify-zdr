"""Replay the SEC 1 article with the original HOL Light NIST group."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from algebra import pinned, cold_toplevel
from kernel import stock, SOURCES

HERE = Path(__file__).resolve().parent
MARK = 'P384_SEC1_BYTE_RELATION_CHECKED'
THEOREMS = [
    'SEC1_P384_CONSTANTS', 'SEC1_CURVE', 'SEC1_SQRT_COMPLETE', 'SEC1_OPPOSITE',
    'SEC1_SQUARE_CLASS', 'SEC1_OPPOSITE_PARITY', 'SEC1_SELECT_ROOT',
    'SEC1_COMPRESSED_UNIQUE', 'SEC1_SQRT_GUARD', 'SEC1_SELECTED_ROOT_IFF', 'SEC1_EXPAND',
    'SEC1_NATIVE_SELECTED_Y', 'SEC1_CURVE_HAS_NO_ZERO_Y', 'SEC1_BE_APPEND',
    'SEC1_SPLIT_COORDINATES', 'SEC1_UNPACK', 'SEC1_DECODE_RELATION',
    'SEC1_BOTH_ENCODINGS', 'SEC1_RAW_UNIQUE', 'SEC1_BE_ENCODE', 'SEC1_ALL_FINITE_ROUNDTRIP',
]


def article():
    # Share the precise unsigned big-endian definition used for the ECDSA
    # signature and digest. The SEC 1 block needs just this definition and bound.
    old = (HERE.parent / 'client-p384-equation/equation.ml').read_text()
    text = '\n'.join(re.search(r'^let ' + name + r' = .*?;;', old, re.S | re.M).group()
                     for name in ('native_digest_be', 'NATIVE_BE_BOUND'))
    text += '\n' + (HERE / 'curve.ml').read_text() + '\n' + (HERE / 'bytes.ml').read_text()
    text += ('\nList.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then '
             'failwith "open SEC 1 theorem"; print_thm th) [' + ';'.join(THEOREMS) + '];;\n'
             'Hol_lib.check_axioms ();; print_endline "' + MARK + '";;\n')
    return text


def run(args):
    hol = args.hol.resolve()
    count = pinned(hol)
    body = article()
    env = dict(os.environ, HOLLIGHT_DIR=str(hol), HOLLIGHT_USE_MODULE='1')
    with tempfile.TemporaryDirectory(prefix='p384-sec1-') as tmp:
        work = Path(tmp)
        if args.hol_fifo:
            includes = ['-I', str(hol), '-I', '+unix']
            for directory in args.hol_include:
                includes.extend(['-I', str(directory.resolve())])
            pre = 'open Hol_lib;; open Hol_loader;; open Base;;\n'
            pre += ''.join(f'open Guarded{i:02};;\n' for i in range(20))
            pre += ('let saved_stdout = Unix.dup Unix.stdout;; let quiet = open_out "/dev/null";;\n'
                    'Unix.dup2 (Unix.descr_of_out_channel quiet) Unix.stdout;;\n')
            finish = ('flush stdout;; Unix.dup2 saved_stdout Unix.stdout;; Unix.close saved_stdout;;\n'
                      f'print_endline "{MARK}";;\n')
            (work / 'sec1article.ml').write_text(pre + stock(hol) + '\n' + body + finish)
            pp = subprocess.check_output([hol / 'hol.sh', '-pp'], text=True, env=env).strip()
            for cmd in (['ocamlopt.opt', '-pp', pp, *includes, '-c', '-w', '-a', 'sec1article.ml'],
                        ['ocamlopt.opt', '-shared', *includes, 'sec1article.cmx', '-o', 'sec1article.cmxs']):
                subprocess.run(cmd, cwd=work, env=env, check=True, timeout=300)
            with tempfile.TemporaryDirectory(dir=args.hol_shared) as shared:
                module = Path(shared).resolve() / 'sec1article.cmxs'
                shutil.copy(work / module.name, module)
                fd = os.open(args.hol_fifo, os.O_WRONLY | os.O_NONBLOCK)
                try:
                    os.write(fd, (str(module) + '\n').encode())
                finally:
                    os.close(fd)
                log = Path(str(module) + '.log')
                deadline = time.monotonic() + 1800
                while time.monotonic() < deadline:
                    data = log.read_bytes() if log.exists() else b''
                    if b'BOUNDARY KERNEL JOB PASSED' in data or b'Dynlink.Error' in data:
                        break
                    time.sleep(1)
                if MARK.encode() not in data or b'BOUNDARY KERNEL JOB PASSED' not in data:
                    raise ValueError('HOL checkpoint failed: ' + data[-700:].decode(errors='replace'))
        else:
            article_path = work / 'sec1article.ml'
            article_path.write_text('needs "EC/nistp384.ml";;\n' + body)
            script = ('Hol_loader.use_file_raise_failure := true;;\ntry loadt ' + json.dumps(str(article_path)) +
                      '; exit 0 with ex -> prerr_endline(Printexc.to_string ex); exit 1;;\n')
            log = work / 'kernel.log'
            with log.open('wb') as stream:
                result = subprocess.run(cold_toplevel(hol, work, env), input=script.encode(),
                                        cwd=hol, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=21600)
            with log.open('rb') as stream:
                stream.seek(max(0, log.stat().st_size-65536))
                tail = stream.read()
            if result.returncode or MARK.encode() not in tail:
                raise ValueError('fresh HOL kernel failed: ' + tail[-700:].decode(errors='replace'))
    return dict(closed=THEOREMS, stock_group='p384_group', stock_source_files=count,
                article_sha256=hashlib.sha256(body.encode()).hexdigest(),
                stock_sources_sha256={'EC/'+f+'.ml': hashlib.sha256((hol/'EC'/(f+'.ml')).read_bytes()).hexdigest()
                                      for f in SOURCES})
