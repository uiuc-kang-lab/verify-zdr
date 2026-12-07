"""Use original HOL Light curve definitions and P-384 primality certificate."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent

def pinned(hol):
    manifest=HERE.parent/'client-sha384/evidence.json'
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    if sha(manifest)!='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb':
        raise ValueError('changed HOL inventory')
    inventory=json.loads(manifest.read_bytes())['upstream']['hol_light']['source_sha256']
    for p,expected in inventory.items():
        if sha(hol/p)!=expected:raise ValueError('changed HOL Light source '+p)
    return len(inventory)

def upstream(hol):
    curve=hol/'EC'
    parts=[]
    # Only stock definitions and exact stock proof bodies in dependency order.
    # The additive operation does not depend on the elliptic group size.
    names={'weierstrass':('weierstrass_add',),
           'jacobian':('jacobian_point','jacobian_curve','weierstrass_of_jacobian','jacobian_eq',
                       'jacobian_0','jacobian_neg','jacobian_add','jacobian_add_unexceptional',
                       'WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL','jacobian_double_unexceptional',
                       'WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL'),
           'nistp384':('p_384','PRIME_P384','b_384')}
    for file,names_ in names.items():
        source=(curve/(file+'.ml')).read_text()
        for name in names_:
            statement,=re.findall(r'^let '+name+r' = .*?;;',source,flags=re.M|re.S)
            parts.append(statement)
    from dispatch import P,B
    if f'p_384 = {P}`' not in parts[-3] or f'b_384 = 0x{B:x}`' not in parts[-1]:
        raise ValueError('different native and HOL curve parameters')
    return '\n'.join(parts)

def article():
    return (HERE/'double.ml').read_text()


def trace_article(paths):
    articles=[]
    for branch,flag in (('unit','T'),('nonunit','F')):
        trace=paths['separate_'+branch]['decoded_field_program']
        if trace!=paths['in_place_'+branch]['decoded_field_program']:
            raise ValueError('alias layouts differ in field dataflow')
        function='native_double_'+branch
        lets=[]
        for i,(op,*args) in enumerate(trace['operations']):
            if op=='copy':expr=args[0]
            elif op=='scale':expr=f'ring_mul f (ring_of_num f {args[0]}) {args[1]}'
            elif op in ('mul','add','sub'):expr=f'ring_{op} f {args[0]} {args[1]}'
            else:raise ValueError('unknown field operation')
            lets.append(f'let v{i} = {expr} in')
        theorem='LINKED_P384_'+branch.upper()+'_TRACE'
        output=','.join(trace['coordinates'])
        articles.append(f'let {function} = new_definition `{function} (f:A ring) x y z = '
                        +'let a = ring_neg f (ring_of_num f 3) in '+' '.join(lets)+f' ({output})`;;\n'
                        +f'let {theorem} = prove (`!(f:A ring) x y z. field f /\\ x IN ring_carrier f /\\ '
                        +f'y IN ring_carrier f /\\ z IN ring_carrier f ==> {function} f x y z = linked_jacobian_double f x y z {flag}`, '
                        +f'REPEAT STRIP_TAC THEN REWRITE_TAC[{function};linked_jacobian_double;LET_DEF;LET_END_DEF;PAIR_EQ] THEN FIELD_TAC);;\n'
                        +f'if hyp {theorem} <> [] || frees(concl {theorem}) <> [] then failwith "open expression proof";;\n'
                        +f'print_thm {theorem};;')
    return '\n'.join(articles)+'\nHol_lib.check_axioms ();; print_endline "P384_DOUBLE_NATIVE_CLOSED";;\n'


def execute_article(args,body,success_marker):
    """Cold by default. A ring checkpoint can replay the same article in a fork."""
    hol=args.hol.resolve();count=pinned(hol)
    theorem=upstream(hol)+'\n'+body
    if not re.fullmatch('[A-Z0-9_]+',success_marker):raise ValueError('unexpected proof marker')
    marker=success_marker.encode()
    with tempfile.TemporaryDirectory(prefix='p384-double-') as tmp:
        work=Path(tmp)
        if args.hol_fifo:
            import shutil
            import time
            # The existing fork imports the stock ring and field infrastructure;
            # each child reconstructs the curve definitions and arithmetic here.
            pre='open Hol_lib;;open Hol_loader;;open Base;;\n'+''.join(f'open Guarded{i:02};;\n' for i in range(20))
            quiet='let saved_output = Unix.dup Unix.stdout;; let quiet_output = open_out "/dev/null";;\n' \
                  +'Unix.dup2 (Unix.descr_of_out_channel quiet_output) Unix.stdout;;\n'
            watch=('let article_done = ref false;; let print_endline s = '
                   +f'if s = {json.dumps(success_marker)} then article_done := true else Stdlib.print_endline s;;\n')
            restore='if not !article_done then failwith "missing proof marker";;\nflush stdout;; Unix.dup2 saved_output Unix.stdout;; Unix.close saved_output;;\n' \
                    +f'Stdlib.print_endline {json.dumps(success_marker)};;\n'
            (work/'dblarticle.ml').write_text(pre+quiet+watch+theorem+restore)
            env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1')
            pp=subprocess.check_output([hol/'hol.sh','-pp'],text=True,env=env).strip()
            inc=['-I',str(hol),'-I','+unix',*(a for p in args.hol_include for a in ('-I',str(p.resolve())))]
            for cmd in (['ocamlopt.opt','-pp',pp,*inc,'-c','-w','-a','dblarticle.ml'],
                        ['ocamlopt.opt','-shared',*inc,'dblarticle.cmx','-o','dblarticle.cmxs']):
                subprocess.run(cmd,cwd=work,env=env,check=True,capture_output=True,timeout=180)
            with tempfile.TemporaryDirectory(dir=args.hol_shared) as staged:
                module=Path(staged).resolve()/'dblarticle.cmxs'
                shutil.copyfile(work/'dblarticle.cmxs',module)
                fd=os.open(args.hol_fifo,os.O_WRONLY|os.O_NONBLOCK)
                try:os.write(fd,(str(module)+'\n').encode())
                finally:os.close(fd)
                log=Path(str(module)+'.log')
                start=time.monotonic()
                while time.monotonic()-start<600:
                    data=log.read_bytes() if log.exists() else b''
                    if b'BOUNDARY KERNEL JOB PASSED' in data or b'Dynlink.Error' in data:break
                    time.sleep(.5)
                if marker not in data or b'BOUNDARY KERNEL JOB PASSED' not in data:
                    raise ValueError('HOL checkpoint replay failed: '+data[-600:].decode(errors='replace'))
        else:
            # A normal fresh HOL kernel starts with the stock logical core.
            # EC/misc supplies the generic field / ring library used by the two
            # unchanged upstream Jacobian proofs. All script errors fail closed.
            path=work/'article.ml'
            path.write_text('needs "EC/misc.ml";;\n'+theorem)
            env=dict(os.environ,HOLLIGHT_DIR=str(hol),HOLLIGHT_USE_MODULE='1')
            command=cold_toplevel(hol,work,env)
            with (work/'hol.log').open('wb') as log:
                proc=subprocess.run(command,
                    input=('Hol_loader.use_file_raise_failure := true;;\n'
                           +f'try loadt {json.dumps(str(path))}; exit 0 with ex -> '
                           +'prerr_endline(Printexc.to_string ex); exit 1;;\n').encode(),stdout=log,stderr=subprocess.STDOUT,
                    cwd=hol,env=env,timeout=21600)
            with (work/'hol.log').open('rb') as log:
                log.seek(max(0,log.seek(0,os.SEEK_END)-65536))
                tail=log.read()
            if proc.returncode or marker not in tail:
                raise ValueError('cold HOL replay failed')
    return count


def cold_toplevel(hol,work,env):
    prefix=Path(subprocess.check_output(['ocamlfind','query','zarith'],env=env,text=True).strip()).parent
    stubs=str(prefix/'stublibs')
    env['CAML_LD_LIBRARY_PATH']=os.pathsep.join(filter(None,(stubs,env.get('CAML_LD_LIBRARY_PATH'))))
    top=hol/'ocaml-hol'
    if not top.is_file():
        # The pinned compiler-only HOL distribution omits its interactive
        # toplevel. Build the official OCaml 4.14/5 entry in scratch.
        top=work/'ocaml-hol'
        subprocess.run(['ocamlfind','ocamlmktop','-package','zarith','-o',top,
                        'zarith.cma','bignum.cmo','hol_loader.cmo'],cwd=hol,env=env,
                       check=True,capture_output=True,timeout=60)
    return [top,'-init',hol/'hol.ml','-I',hol]


def kernel(args,paths):
    count=execute_article(args,article()+'\n'+trace_article(paths),'P384_DOUBLE_NATIVE_CLOSED')
    return dict(source_files=count,closed=['LINKED_P384_DOUBLE_FORMULA','LINKED_P384_DOUBLE_GROUP',
                'LINKED_P384_DOUBLE_INFINITY','LINKED_P384_DOUBLE_SELECTED',
                'LINKED_P384_UNIT_TRACE','LINKED_P384_NONUNIT_TRACE'],
                original_group_law='WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL')
