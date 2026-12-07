#!/usr/bin/env python3
"""Replay the typed public-reply adapter inside the sequential application experiment."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_public_context_bootstrap as context
import check_sequential_packet_application as prior

HERE,ROOT=context.HERE,context.ROOT
ARTICLE=HERE/'typed_setup_reply.rs'
VECTORS=HERE/'typed_setup_reply_vectors.rs'
PARENT=HERE/'sequential_packet_application_evidence.json'
PIN='e0c077fd1c13be41c4a5e732c0ed03752c0f9fd5ddf6c955ca35b52ea83cfd04'
packet=context.packet

def parents(v):
    prior.parents(v)
    _,selected=context.parents(v)
    packet.checked(PARENT,PIN)
    receipt=prior.read(PARENT)
    for name,digest in (receipt['inputs_sha256']|receipt['parents_sha256']).items():
        packet.checked(ROOT/name,digest)
    for name,digest in receipt['tools_sha256'].items():
        packet.checked(v.parent/name,digest)
    if receipt['selected_game_sha256']!=selected['game_sha256']:
        raise ValueError('different packet game')
    # The byte interpretation of atoms remains an explicit interface. These
    # checks pin the outputs to which that interpretation must be applied.
    model=''.join(packet.generate().split())
    terms=[
        'funG_to_bitstring(G_t):bitstring[data].',
        'out(c_public_hash,key_hash)','out(c_publickeys,S_r_pub)',
        'out(c_context_ready,(packet_frame(challenge),packet_frame(offer)))',
        'out(c_init2resp_send,(E_i_pub_sent,payload1_enc,packet_frame(packet_join(G_to_bitstring(E_i_pub_sent),payload1_enc))))',
        'out(c_wait_before_2nd_part,Leak(T_i_send,T_i_recv))','out(c_wait_before_2nd_part,Ok)',
        'out(c_resp2init_send,(E_r_pub_sent,payload2_enc,Ok,packet_frame(packet_join(G_to_bitstring(E_r_pub_sent),payload2_enc))))',
        'out(c_resp2init_send,(E_r_pub_sent,payload2_enc,Leak(T_r_recv,T_r_send),packet_frame(packet_join(G_to_bitstring(E_r_pub_sent),payload2_enc))))',
        'out(c_N_init_send,(counter,ciphertext_data_send,packet_frame(ciphertext_data_send)))',
        'out(c_N_resp_send,(counter,ciphertext_data_send,packet_frame(ciphertext_data_send)))',
        'out(c_client_receipt,wire_receipt)'
    ]
    if any(model.count(term)!=1 for term in terms):
        raise ValueError('selected public output schema changed: '+str([x for x in terms if model.count(x)!=1]))
    return receipt

def stage(bundle):
    entry=prior.stage(bundle)
    if prior.prior.joint.staged_sources(bundle/'measured')!=prior.read(PARENT)['staged_experiment_sha256']:
        raise ValueError('different sequential predecessor')
    shutil.copyfile(ARTICLE,entry.with_name(ARTICLE.name))
    with entry.open('a') as f:f.write('\ninclude!("typed_setup_reply.rs");\n')
    return entry

def flags(w,v):
    args=prior.prior.flags(w,v)
    args[args.index('--crate-name')+1]='typed_setup_reply'
    return args

CASES=(
    ('serialize','drop_first_ready_field','first.extend_from_slice(&second);first','first.extend_from_slice(&second);second'),
    ('split','accept_trailing_bytes','if right!=bytes.len()-i-4','if right>bytes.len()-i-4'),
    ('split','accept_truncated_tail','if right!=bytes.len()-i-4','if right<bytes.len()-i-4'),
    ('deserialize','identify_silence_and_invalid','None=>return Decoded::Silent','None=>return Decoded::Invalid'),
    ('deserialize','swap_returned_components','copy_bytes(&bytes[..i]),copy_bytes(&bytes[i..])','copy_bytes(&bytes[i..]),copy_bytes(&bytes[..i])'),
    ('deserialize','discard_traffic_field','fields.push(b);',''),
    ('invoke','substitute_public_coin','self.inner.invoke(call,address,args,coin)','self.inner.invoke(call,address,args,0)'),
    ('invoke','discard_original_reply','Some(serialize(call.channel,r.lower()))','Some(Vec::new())'),
    ('history','replay_a_new_state','game(prev.inner,w,if words.len()>0','game(s.inner,w,if words.len()>0'),
    ('agrees','bind_response_to_wrong_returned_field','r==Some(ready(o)),','r==Some(Output::Ready(packet_game::packet_frame(o.bytes@),packet_game::packet_frame(o.claim.challenge@))),'),
    ('into_fields','discard_responder_flight_status','s.append(&mut xs);\n                let ghost prefix','\n                let ghost prefix'),
    ('sequence','use_another_contexts_key','events[off].1==Some(Output::Context(o.claim.key@))','events[off].1==Some(Output::Context(h[i].request.challenge@))'),
)
def controls(w,v,entry):
    path=entry.with_name(ARTICLE.name);original=path.read_text();out={}
    for function,name,before,after in CASES:
        if original.count(before)!=1:raise ValueError('ambiguous mutation '+name)
        path.write_text(original.replace(before,after))
        try:
            code,log=packet.capture([*flags(w,v),'--verify-only-module','typed_setup_reply','--verify-function','*'+function,entry],w,ok=False)
        finally:
            path.write_text(original)
        fail=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied at end of loop body)$',log,re.M)
        if (not code or not fail or ARTICLE.name+':' not in log or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',log,re.I)):
            raise ValueError('unexpected negative result for '+name+'\n'+log)
        out[name]=fail[1]
    return out

def vectors(w,v):
    with tempfile.TemporaryDirectory(prefix='typed-reply-executable-',dir=os.getenv('ZDR_EXEC_TMP','/tmp')) as dest:
        exe=Path(dest)/'vectors'
        packet.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
            '-L',f'dependency={v.parent}','--extern',f'vstd={v.parent}/libvstd.rlib',
            '--extern',f'query_driver={w}/libquery_driver.rlib','--extern',f'typed_setup_reply={w}/libtyped_setup_reply.rlib',
            VECTORS,'-o',exe],w)
        _,out=packet.capture([exe],w)
    lines=out.strip().splitlines()
    expected=['forwarded all seven traffic channels including silent receive','bootstrap Echo contexts=2 calls=5',*[f'bootstrap {x} contexts=1 calls=3' for x in ('Swap','Substitute','Silent')],
              'decoded 36 frame pairs and 7 distinct traffic tuples']
    if lines!=expected:raise ValueError('different native fixture result '+out)
    return lines

def evidence(w,v,deps,driver,entry,n,rejections,samples):
    old=parents(v)
    if deps!=old['strict_addressed_prerequisites'] or driver!=old['strict_extended_query_driver'] or n<=old['strict_joined_article']:
        raise ValueError('different addressed proof, scheduler or article')
    packet.checked(w/'multi_query_driver.rs',old['staged_query_driver_sha256'])
    inputs=(Path(__file__).resolve(),ARTICLE,VECTORS,Path(prior.__file__),Path(context.__file__),
        ROOT/'tee/boundary/src/offer.rs',ROOT/'tee/boundary/src/packet_game.rs',
        HERE/'packet_environment.rs',HERE/'public_context_bootstrap.rs',HERE/'multi_context_setup.rs',
        ROOT/'proof/noise-packets/prepare_packets.py',ROOT/'proof/noise-packets/prepare_dummy_game.py')
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'tools_sha256':old['tools_sha256'],
        'inputs_sha256':{str(path.relative_to(ROOT)):packet.sha(path) for path in inputs},
        'selected_game_sha256':old['selected_game_sha256'],'staged_query_driver_sha256':old['staged_query_driver_sha256'],
        'staged_entry_sha256':packet.sha(entry),'staged_adapter_sha256':packet.sha(entry.with_name(ARTICLE.name)),
        'strict_addressed_prerequisites':deps,'strict_extended_query_driver':driver,'strict_joined_article':n,
        'semantic_controls':rejections,'runtime_vectors':samples}

def verify(w,v):
    parents(v)
    deps=prior.prior.joint.dependencies(w,v);driver=prior.setup.driver(w,v);entry=stage(w/'sequence')
    n=packet.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    return evidence(w,v,deps,driver,entry,n,controls(w,v,entry),vectors(w,v))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or specify --verus')
    with tempfile.TemporaryDirectory(prefix='typed-setup-reply-') as tmp:
        result=verify(Path(tmp),args.verus.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
