#!/usr/bin/env python3
"""Verify the public header continuation together with selected delivery and ideal redemption."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_model_answer_agreement as model
import check_scheduled_ideal_release as schedule

HERE, ROOT = model.HERE, model.ROOT
LEAF = HERE / 'paired_length_release.rs'
ONLINE = HERE / 'paired_length_release_online.rs'
MODEL = HERE / 'model_answer_agreement_evidence.json'
SCHEDULE = HERE / 'scheduled_ideal_release_evidence.json'
MODEL_HASH = 'f4b9c2d6c1cb1b5d1d7f77f83d601fec4b8c046c06dfc2df71779efc358b4595'
SCHEDULE_HASH = '45e39f1a62edc562acaf1ab9bbb5441737830aa23ada279786e4b0f054c28577'
MOD = 'checkpoint_port::registered_checkpoint::paired_length_release'
once, sha, tree = model.ideal.once, model.ideal.sha, model.real.cp.tree


def original(path, fingerprint):
    if sha(path) != fingerprint:
        raise ValueError('different proof receipt: ' + path.name)
    data = json.loads(path.read_bytes())
    for name, digest in data['inputs_sha256'].items():
        if sha(ROOT / name) != digest:
            raise ValueError('different proof input: ' + name)
    return data


def stage(work, v):
    base = original(MODEL, MODEL_HASH)
    b, s, p, other = model.stage(work, v)
    for path, key in [(b, 'boundary'), (s, 'scheduler'), (p, 'producer')]:
        if tree(path.parent) != base['staged_' + key]:
            raise ValueError('different model comparison staging: ' + key)
    public = work / 'public'
    public.mkdir()
    independent = original(SCHEDULE, SCHEDULE_HASH)
    _, rp, source = schedule.stage(public)
    for path, key in [(rp, 'producer'), (source, 'scheduler')]:
        if model.ideal.tree(path.parent) != independent['staged_' + key]:
            raise ValueError('different public schedule staging: ' + key)
    shutil.copyfile(rp.with_name('ideal_private_completion.rs'), p.with_name('ideal_private_completion.rs'))
    scheduled = p.with_name('scheduled_ideal_release.rs')
    shutil.copyfile(rp.with_name(scheduled.name), scheduled)
    # Export the already retained measurement only in erased specifications.
    text = once(scheduled.read_text(), '    pub fn submit<F:', '''    pub closed spec fn witness(&self)->ResponseLength {self.saved}
    pub proof fn witness_value(&self) ensures self.witness().value()==self.held(), {}
    pub fn submit<F:''')
    anchor='&& (v.0 matches Outcome::Bytes(b) && b.len()>0) && final(board).rows()[seat.index() as int].state==State::Issued,'
    text=once(text,anchor,'''&& (v.0 matches Outcome::Bytes(b) && b.len()>0
                    && old(self).core().prefix(scheduled_source::application_lane::Side::Server,seat.owner().1)+b@
                        ==final(self).core().prefix(scheduled_source::application_lane::Side::Server,seat.owner().1))
                && final(board).rows()[seat.index() as int].state==State::Issued,''')
    scheduled.write_text(text + '\n#[path="paired_length_release_online.rs"] pub mod online;\n')
    shutil.copyfile(ONLINE, p.with_name(ONLINE.name))
    with p.open('a') as dst:
        dst.write('\npub mod scheduled_ideal_release;\n')

    # Preserve the length checked by the actual receiving source when it accepts
    # the response. Carry that fact on the same erased, monotone origin journal.
    text = s.read_text()
    anchor = 'old(self).receiver().incoming(cipher)==Some(p.record@)'
    text = once(text, anchor, anchor+' && p.record@.len()+16==cipher.len()')
    anchor = 'prior.receiver().incoming(prior.prefix(Side::Client).skip(4))==Some(p.record@)'
    if text.count(anchor)!=2: raise ValueError('different accepted-open projections')
    text = text.replace(anchor, anchor+' && p.record@.len()+16==prior.prefix(Side::Client).skip(4).len()')
    anchor = 'o.logged(log,false) && X::open_model(self.rkey'
    text = once(text, anchor, 'o.logged(log,false) && o.record.len()+16==o.wire.len() && X::open_model(self.rkey')
    anchor = '&&& s.logged(self.machine().applications(),q) && o.logged(self.machine().applications(),q)'
    text = once(text, anchor, anchor+'\n            &&& !q ==> o.record.len()+16==o.wire.len()')
    s.write_text(text)
    observed = other.with_name('selected_delivery_observation.rs')
    text = observed.read_text()
    anchor='classified_at(old(r),final(r),result.1@,selected),'
    text=once(text,anchor,anchor+'''
        shared::relayed_owner(old(r),port.binding()) ==> {
            let send=old(r).ledger().base().view().entries()[port.binding().seat() as int].live().rsend;
            &&& send.is_some()
            &&& result.1@.classified matches Some(Delivered::Qualified(p)) && p.record@.len()+16==send.unwrap().wire.len()
        },''')
    anchor='    let outcome=selected_private_delivery::deliver(port,r,Ghost(selected));'
    text=once(text,anchor,'''    proof {
        if shared::relayed_owner(r,g) {
            let store=r.ledger().base().view();
            store.live_origin_at(g.seat(),false);
            let j=store.entries()[g.seat() as int].live();
            assert(j.rsend.unwrap().named==j.ropen.unwrap().record);
            assert(j.rsend.unwrap().wire.len()==j.rsend.unwrap().named.len()+16);
        }
    }
'''+anchor)
    observed.write_text(text)
    leaf = other.with_name(LEAF.name)
    shutil.copyfile(LEAF,leaf)
    with other.parent.with_suffix('.rs').open('a') as dst:
        dst.write('\npub mod paired_length_release;\n')
    return b,s,p,source,leaf


def flags(w,v):
    return [*model.real.flags(w,v),'--import',f'scheduled_source={w}/source.vir','--extern',f'scheduled_source={w}/libscheduled_source.rlib']


def one(args):
    copy=list(args)
    if '--num-threads' in copy:
        copy[copy.index('--num-threads')+1]='1'
    return copy


def libraries(w,v,b,s,ss):
    strict=model.real.cp.strict
    base=[v,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent','--out-dir',w,'--compile']
    counts={}
    counts['tokenizer_std_specs']=strict([*base,'--crate-name','tokenizer_std_specs','--export',w/'std.vir',ROOT/'proof/stdlib/src/lib.rs'],w)
    counts['production_inference']=strict([*base,'--crate-name','confined_inference','--no-cheating','--cfg','feature="decoder"','--cfg','feature="tokenizer"',
        '--export',w/'inference.vir','--import',f'tokenizer_std_specs={w}/std.vir','--extern',f'tokenizer_std_specs={w}/libtokenizer_std_specs.rlib',ROOT/'src/lib.rs'],w)
    boundary_flags=list(base)
    boundary_flags[boundary_flags.index('--rlimit')+1]='150'
    counts['boundary']=strict([*boundary_flags,'--crate-name','confined_boundary','--no-cheating','--export',w/'boundary.vir',b],w)
    counts['scheduler']=strict(one([*model.real.cp.events.flags(w,v),'--no-cheating','--compile','--export',w/'events.vir',s]),w)
    counts['joint_environment']=strict([*base,'--crate-name','joint_environment','--no-cheating','--export',w/'joint.vir',model.real.JOINT],w)
    counts['scheduled_source']=strict(one([*schedule.sched_flags(w,v),'--no-cheating','--compile','--export',w/'source.vir',ss]),w)
    return counts

CASES = {
    'announce a different accepted public length':
        (ONLINE, 'scheduled_ideal_release::online', 'advance', 'body:n,emitted,complete:', 'body:(n + 1) as usize,emitted,complete:'),
    'claim response delivery on an incomplete header':
        (ONLINE, 'scheduled_ideal_release::online', 'advance', 'len()==4),', 'len()<=4),'),
    'use a different enrolled source response header':
        (LEAF, MOD, 'collect', 't.header()==offer::word_bytes(cipher.len() as u32)', 'true'),
    'include the header in the client receipt digest':
        (LEAF, MOD, 'matching_receipt', 'rec==H::digest(received.skip(4))@', 'rec==H::digest(received)@'),
    'silently suppress the actual private release':
        (LEAF, MOD, 'collect', '(source,target,Ghost(step))', '(None,target,Ghost(step))'),
    'lose the source status discrepancy':
        (LEAF, MOD, 'collect', 'model::status(end)!=model::status(claim.end) || (model::status(end)==0 && collision',
         'false || (model::status(end)==0 && collision'),
    'credit an issued permit to an unavailable dummy channel':
        (LEAF, MOD, 'resume', 't.complete()==ack.is_ok()', 't.complete()'),
}


def controls(w,v,p,leaf):
    results={}
    for name,(article,module,method,before,after) in CASES.items():
        path=leaf if article==LEAF else p.with_name(ONLINE.name)
        old=path.read_text()
        section=old
        if method=='collect' and old.count(before)>1:
            start=old.index('pub fn collect')
            end=old.index('use scheduled_source as clock;')
            section=old[start:end]
            updated=old[:start]+once(section,before,after)+old[end:]
        else:
            updated=once(section,before,after)
        path.write_text(updated)
        try:
            args=[a for a in one(flags(w,v)) if a!='--no-cheating']
            rc,out=model.real.cp.capture([*args,'--verify-only-module',module,'--verify-function',method,p],w,ok=False)
        finally:
            path.write_text(old)
        diagnostic=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$',out,re.M)
        if (not rc or not diagnostic or article.name+':' not in out
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?\b',out,re.M)
                or re.search(r'resource limit|rlimit|timed? ?out|error\[E',out,re.I)):
            raise ValueError('missing semantic rejection: '+name+'\n'+out)
        results[name]=diagnostic[1]
    return results


def report(v,b,s,p,ss,counts,negatives):
    parents={MODEL:MODEL_HASH,SCHEDULE:SCHEDULE_HASH}
    inputs=[Path(__file__).resolve(),LEAF,ONLINE,Path(model.__file__),Path(schedule.__file__)]
    return {
        'parents_sha256':{str(path.relative_to(ROOT)):f for path,f in parents.items()},
        'inputs_sha256':{str(path.relative_to(ROOT)):sha(path) for path in inputs},
        'tools_sha256':{name:sha(v.parent/name) for name in ('verus','rust_verify','vstd.vir','z3')},
        'staged_boundary':tree(b.parent),'staged_scheduler':tree(s.parent),
        'staged_producer':tree(p.parent),'staged_public_scheduler':tree(ss.parent),
        'verified':counts,'semantic_controls':negatives,
        'scope':'Guarded source-level continuation at an accepted public header, with addressed public framing, honest source relay, model agreement and receipt conditions. Pre-header simulation and deployment coupling remain open.',
    }


def run(w,v):
    b,s,p,ss,leaf=stage(w,v)
    counts=libraries(w,v,b,s,ss)
    counts['producer_and_join']=model.real.cp.strict(one([*flags(w,v),'--compile',p]),w)
    return report(v,b,s,p,ss,counts,controls(w,v,p,leaf))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('supply the pinned verifier with --verus or ZDR_VERUS')
    with tempfile.TemporaryDirectory(prefix='paired-length-release-') as tmp:
        result=run(Path(tmp),args.verus.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
