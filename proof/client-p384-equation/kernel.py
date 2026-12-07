"""Check the stock NIST P-384 group and the numerical callback theorem in HOL Light."""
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

HERE = Path(__file__).resolve().parent
SOURCES = ('weierstrass', 'excluderoots', 'computegroup', 'nistp384')
PROOFS = ['NATIVE_BE_BOUND', 'EQUATION_FACTOR', 'EQUATION_REMOVE_INVERSE', 'EQUATION_UNIQUE_ROOT',
          'EQUATION_SCALAR_INVERSE', 'ECDSA_NATIVE_ACCEPTS_IFF_WITNESS', 'NATIVE_ROW_STATUS',
          'ECDSA_SELECTED_P384', 'LINKED_CALLBACK_IS_EQUATION', 'LINKED_CALLBACK_P384_WITNESS']
MARK = 'P384_SELECTED_ECDSA_EQUATION_CHECKED'


def stock(hol):
    return '\n'.join(re.sub(r'^needs "[^"]+";;', '', (hol / 'EC' / (f + '.ml')).read_text(), flags=re.M) for f in SOURCES)


def main(args, linked):
    hol = args.hol.resolve()
    files = pinned(hol)
    body = '\n'.join(p.read_text() for p in (HERE.parent / 'client-p384-inverse/inverse.ml',
                                             HERE.parent / 'client-p384-point-mul/horner.ml', HERE / 'equation.ml', HERE / 'schedule.ml'))
    body += linked + '''let LINKED_CALLBACK_P384_WITNESS = prove
 (`!Q bs rb sb. Q IN group_carrier p384_group /\\ ~(Q = NONE) ==>
    (native_linked_callback p384_group G_384 Q bs rb sb = &1 <=>
      0 < native_digest_be rb /\\ native_digest_be rb < n_384 /\\
      0 < native_digest_be sb /\\ native_digest_be sb < n_384 /\\
      ?x y. SOME(x,y) IN group_carrier p384_group /\\
       num_of_int x MOD n_384 = native_digest_be rb /\\
       group_pow p384_group (SOME(x,y)) (native_digest_be sb) =
        group_mul p384_group (group_pow p384_group G_384 (native_digest_be bs))
                             (group_pow p384_group Q (native_digest_be rb)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LINKED_CALLBACK_IS_EQUATION] THEN
  MATCH_MP_TAC ECDSA_NATIVE_ACCEPTS_IFF_WITNESS THEN
  ASM_REWRITE_TAC[SIZE_P384_GROUP;ABELIAN_P384_GROUP;GENERATOR_IN_GROUP_CARRIER_384]);;
'''
    body += '\nList.iter (fun t -> if hyp t <> [] || frees(concl t) <> [] then failwith "open ECDSA conclusion"; print_thm t) ['
    body += ';'.join(PROOFS + ['P384_GROUP_ORDER', 'PRIME_N384',
                     'ABELIAN_P384_GROUP', 'GENERATOR_IN_GROUP_CARRIER_384']) + '];;\n'
    body += 'Hol_lib.check_axioms ();; print_endline "' + MARK + '";;\n'
    env = dict(os.environ, HOLLIGHT_DIR=str(hol), HOLLIGHT_USE_MODULE='1')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.hol_fifo:
            # The optional fork already has stock EC/misc and its dependencies.
            # Recheck all of weierstrass, excluderoots, computegroup and nistp384
            # in this child. A module initializer exception suppresses the marker.
            inc = ['-I', str(hol), '-I', '+unix', *
                   (a for p in args.hol_include for a in ('-I', str(p.resolve())))]
            pre = 'open Hol_lib;;open Hol_loader;;open Base;;\n' + \
                ''.join(f'open Guarded{i:02};;\n' for i in range(20))
            quiet = 'let saved = Unix.dup Unix.stdout;;let devnull=open_out "/dev/null";; Unix.dup2 (Unix.descr_of_out_channel devnull) Unix.stdout;;\n'
            tail = 'flush stdout;; Unix.dup2 saved Unix.stdout;;Unix.close saved;; print_endline "' + MARK + '";;\n'
            (work / 'equationarticle.ml').write_text(pre + quiet + stock(hol) + '\n' + body + tail)
            pp = subprocess.check_output([hol / 'hol.sh', '-pp'], text=True, env=env).strip()
            for cmd in (['ocamlopt.opt', '-pp', pp, *inc, '-c', '-w', '-a', 'equationarticle.ml'],
                        ['ocamlopt.opt', '-shared', *inc, 'equationarticle.cmx', '-o', 'equationarticle.cmxs']):
                subprocess.run(cmd, cwd=work, env=env, check=True, timeout=300)
            with tempfile.TemporaryDirectory(dir=args.hol_shared) as shared:
                plug = Path(shared).resolve() / 'equationarticle.cmxs'
                shutil.copy(work / 'equationarticle.cmxs', plug)
                fd = os.open(args.hol_fifo, os.O_WRONLY | os.O_NONBLOCK)
                try:
                    os.write(fd, (str(plug) + '\n').encode())
                finally:
                    os.close(fd)
                log = Path(str(plug) + '.log')
                deadline = time.monotonic() + 1800
                while time.monotonic() < deadline:
                    data = log.read_bytes() if log.exists() else b''
                    if b'BOUNDARY KERNEL JOB PASSED' in data or b'Dynlink.Error' in data:
                        break
                    time.sleep(1)
                if MARK.encode() not in data or b'BOUNDARY KERNEL JOB PASSED' not in data:
                    raise ValueError('HOL replay failed: ' + data[-600:].decode(errors='replace'))
        else:
            path = work / 'equationarticle.ml'
            path.write_text('needs "EC/nistp384.ml";;\n' + body)
            with (work / 'hol.log').open('wb') as log:
                proc = subprocess.run(cold_toplevel(hol, work, env), cwd=hol, env=env,
                                      input=('Hol_loader.use_file_raise_failure := true;;\ntry loadt ' + json.dumps(str(path)) +
                                             '; exit 0 with ex -> prerr_endline (Printexc.to_string ex); exit 1;;\n').encode(),
                                      stdout=log, stderr=subprocess.STDOUT, timeout=21600)
            with (work / 'hol.log').open('rb') as log:
                log.seek(max(0, log.seek(0, os.SEEK_END) - 65536))
                data = log.read()
            if proc.returncode or MARK.encode() not in data:
                raise ValueError('cold ECDSA kernel failed')
    sha = lambda b: hashlib.sha256(b).hexdigest()
    return dict(closed=PROOFS, stock_source_files=files, stock_curve_files_sha256={('EC/' + f + '.ml'): sha((hol / 'EC' / (f + '.ml')).read_bytes()) for f in SOURCES},
                proof_article_sha256=sha(body.encode()), stock_group='p384_group', generator='G_384', cardinality='n_384')
