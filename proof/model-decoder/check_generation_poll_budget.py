"""Count cancellation observations in the actual generic generation function."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent/'noise-packets'))
from check_executable_observer import capture, sha, strict

BASE = ROOT/'src/generation_verified.rs'
ARTICLE = HERE/'generation_poll_budget.rs'
MODEL = 'a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9'
POLL = 'if recorded_poll(cancelled,calls,Ghost(poll_limit(prompt.len() as int,capacity as int,options.max_new_tokens as nat)))'


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError('changed generation anchor: '+old)
    return source.replace(old, new)


def stage(work):
    src = work/'src'
    shutil.copytree(ROOT/'src', src)
    (work/'models').symlink_to(ROOT/'models', target_is_directory=True)
    original = BASE.read_text()
    body = original[original.index('pub fn generate<F:'):original.index('/// Every greedy prefix is stable')]
    body = replace_once(body, 'pub fn generate<F:', 'pub fn generate_counted<F:')
    body = replace_once(body, 'fn run<F:', 'fn run_counted<F:')
    body = replace_once(body, 'mut cancelled:F)', 'mut cancelled:F,calls:&mut Ghost<Seq<bool>>)')
    body = replace_once(body, 'cancelled:&mut F)', 'cancelled:&mut F,calls:&mut Ghost<Seq<bool>>)')
    body = replace_once(body, 'let result=run(decoder,prompt,output,logits,options,&mut cancelled);',
                        'let result=run_counted(decoder,prompt,output,logits,options,&mut cancelled,calls);')
    if body.count('    requires crate::native_float::native_model()') != 2 or body.count('    ensures final(decoder).valid()') != 2:
        raise ValueError('changed production contracts')
    body = body.replace('    requires crate::native_float::native_model()', '    requires old(calls)@.len()==0, crate::native_float::native_model()')
    body = body.replace('    ensures final(decoder).valid()', '''    ensures poll_result(final(calls)@,prompt.len() as int,old(decoder).limit(),options.max_new_tokens as nat,result),
        final(decoder).valid()''')
    if body.count('if cancelled()') != 4:
        raise ValueError('changed number of cancellation sites')
    body = body.replace('if cancelled()', POLL)
    body = replace_once(body,'        invariant p<=prompt.len(), decoder.valid()',
                        '        invariant calls@.len()==0,clear_polls(calls@),p<=prompt.len(), decoder.valid()')
    body = replace_once(body, '        invariant crate::native_float::native_model(), decoder.valid(),',
                        '''        invariant calls@.len()==1+p, clear_polls(calls@), options.max_new_tokens>0,
            crate::native_float::native_model(), decoder.valid(),''')
    body = replace_once(body, '        invariant crate::native_float::native_model(),decoder.valid(),',
                        '''        invariant calls@.len()==1+prompt.len()+2*generated, clear_polls(calls@),
            crate::native_float::native_model(),decoder.valid(),''')
    path = src/BASE.name
    path.write_text(original+'\n'+ARTICLE.read_text()+'\nverus! {\n'+body+'\n}\n')
    return src/'lib.rs'


def flags(verus, exports):
    return [verus, '--crate-type', 'lib', '--num-threads', '2', '--rlimit', '60', '--triggers-mode', 'silent',
            '--crate-name', 'confined_inference', '--cfg', 'feature="decoder"', '--cfg', 'feature="tokenizer"',
            '--import', f'tokenizer_std_specs={exports}/std.vir', '--extern',
            f'tokenizer_std_specs={exports}/libtokenizer_std_specs.rlib', '-L', f'dependency={exports}']


def build_std(work, verus):
    return strict([verus, '--crate-type','lib','--crate-name','tokenizer_std_specs','--compile','--export',work/'std.vir',
                   '--out-dir',work,ROOT/'proof/stdlib/src/lib.rs'],work)


def negatives(lib, work, verus):
    code = lib.with_name(BASE.name).read_text()
    split = code.index('pub fn generate_counted<F:')
    prefix, extended = code[:split], code[split:]
    cases = {}
    call = POLL
    for label, occurrence in (('initial',0),('prefill',1),('selection',2),('after_emission',3)):
        parts = extended.split(call)
        if len(parts) != 5:
            raise ValueError('different number of measured calls')
        mutant = call.join(parts[:occurrence+1])+'if cancelled()'+call.join(parts[occurrence+1:])
        cases['omit '+label+' observation'] = ('run_counted', prefix+mutant)
    cases['record opposite decision'] = ('recorded_poll', replace_once(code,'*calls=Ghost(calls@.push(b))',
                                                                       '*calls=Ghost(calls@.push(!b))'))
    cases['lower cap by one'] = ('production_poll_cap',replace_once(code,'maximum)<=2304','maximum)<=2303'))
    rejected = {}
    p = lib.with_name(BASE.name)
    try:
        for label,(method,mutant) in cases.items():
            p.write_text(mutant)
            status, output = capture([*flags(verus,work),'--verify-only-module','generation_verified',
                                      '--verify-function',method,lib],work,ok=False)
            failure = re.search(r'^error: (postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*|assertion failed)$',output,re.M)
            start = mutant.index('fn '+method+'(') if 'fn '+method+'(' in mutant else mutant.index('fn '+method+'<')
            lower = mutant.count('\n',0,start)+1
            upper = mutant.count('\n',0,mutant.index('\n}',start))+2
            locations = re.findall(r'^error: [^\n]*\n\s*--> [^\n]*generation_verified\.rs:(\d+):',output,re.M)
            if (not status or not failure or not any(lower<=int(n)<=upper for n in locations)
                    or not re.search(r'verification results:: \d+ verified, 1 errors?',output)
                    or re.search(r'error\[E|resource limit|timed out|internal error',output,re.I)):
                raise ValueError('unexpected control result: '+label+'\n'+output)
            rejected[label] = failure[1]
    finally:
        p.write_text(code)
    return rejected


def runtime(lib,work,verus,rustc,weights):
    import hashlib
    with weights.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=MODEL:
            raise ValueError('different Qwen checkpoint')
    common=[rustc,'--edition=2021','-C','opt-level=3','-L',f'dependency={verus.parent}',
            '-L',f'dependency={work}','--extern',f'vstd={verus.parent}/libvstd.rlib']
    capture([*common,'--crate-name','confined_inference','--crate-type','rlib','--out-dir',work,
             '--cfg','feature="decoder"','--cfg','feature="tokenizer"',lib],work)
    binary=work/'vectors'
    capture([*common,'--extern',f'confined_inference={work}/libconfined_inference.rlib',
             HERE/'generation_poll_vectors.rs','-o',binary],work)
    _,output=capture([binary,weights],work)
    result={label:int(count) for label,count in (line.split() for line in output.splitlines())}
    if result!={'empty':0,'zero_budget':1,'full_context':1,'first_poll':1,'before_prefill':2,
                'before_selection':3,'one_token':3,'after_emission':4}:
        raise ValueError('missing generic generation poll vectors')
    return result


def check(verus,rustc,weights):
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        lib = stage(work)
        build_std(work,verus)
        result = strict([*flags(verus,work),'--no-cheating',lib],work)
        rejected=negatives(lib,work,verus)
        vectors=runtime(lib,work,verus,rustc,weights)
        inputs=[ARTICLE,Path(__file__).resolve(),HERE/'generation_poll_vectors.rs',HERE/'cancellation_poll_evidence.json',
                ROOT/'proof/stdlib/src/lib.rs',ROOT/'tee/producer/src/lib.rs',*sorted((ROOT/'src').rglob('*.rs')),
                *sorted((ROOT/'models/tokenizer').glob('*.bin'))]
        # The concrete resource corollary uses the production policy and model constants.
        if any(line not in (ROOT/'tee/producer/src/lib.rs').read_text() for line in
               ('pub const CONTEXT:usize=2048;', 'pub const MAX_NEW_TOKENS:usize=256;')):
            raise ValueError('different producer policy')
        return {'verified_inference_items':result,'policy_limit':2304,'rejected_controls':rejected,
                'observed_callback_counts_per_version':vectors,'staged_generation_sha256':sha(lib.with_name(BASE.name)),
                'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs},
                'weights_sha256':MODEL,'rustc':capture([rustc,'-Vv'],work)[1].strip(), 'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    p.add_argument('--rustc',default='rustc')
    p.add_argument('--weights',type=Path,required=True)
    args=p.parse_args()
    print(json.dumps(check(args.verus,args.rustc,args.weights),sort_keys=True,indent=2))
