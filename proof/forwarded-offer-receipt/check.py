"""Check the stopped receipt test of an offer-forwarding, offline responder candidate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
APPLICATION = 'proof/issued-responder-application/evidence.json'
EVENTS = 'proof/packet-authentication-origin/evidence.json'
CURVE = 'proof/public-key-sampling/quotient-evidence.json'
SPEC = 'assurance/security-experiment.md'
PARENTS = {
    APPLICATION: '758e837cf1c6fc781424ecd9509e02a8eaa5d4fb8f892c146b6f2b64fafbf30f',
    EVENTS: '53bbf6d78e1c6b0e038923a1c51de9a8eaa0429d9eeabc9f85dde05e74dc6fd8',
    CURVE: '8f845f14e3e64c5f0799aa02eda45b4039a36d26de9a22dbde4e23f110c3f453',
}
CONTRACT_INPUTS = {
    SPEC: '33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9',
    'proof/ideal-attestation/setup.rs': '6fcb03225cb14c7ed89a702dc253b18787d26d6a6ee6a334849024a116a3442d',
    'proof/ideal-attestation/prelude.rs.in': '1c1d51489d8c182687b78b953419e25d91a148d570a3c9cf327d24929256d1ad',
}
LOCAL = {'forward_bank':'bank.rs','forwarded_receipt':'receipt.rs','forward_client':'client.rs'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('changed source anchor '+old)
    return text.replace(old, new)


def stage(root, work, verus):
    for path, pin in {**PARENTS,**CONTRACT_INPUTS}.items():
        if sha(root/path) != pin:
            raise ValueError('changed pinned input '+path)
    witness = json.loads((root/APPLICATION).read_bytes())
    tree = {str(p.relative_to(root)):sha(p) for p in sorted((root/'tee/boundary/src').rglob('*.rs'))}
    if hashlib.sha256(json.dumps(tree,sort_keys=True,separators=(',',':')).encode()).hexdigest() != witness['source_tree_sha256']:
        raise ValueError('production boundary sources changed')
    for p,d in witness['tools_sha256'].items():
        if sha(verus.parent/p) != d:
            raise ValueError('changed Verus bundle '+p)
    origin = json.loads((root/EVENTS).read_bytes())
    original = root/'proof/packet-authentication-origin/events.rs'
    if sha(original) != origin['inputs_sha256'][str(original.relative_to(root))]:
        raise ValueError('changed shared-bit receipt correspondence')
    src = work/'boundary'
    shutil.copytree(root/'tee/boundary/src',src)
    nk = src/'noise_nk.rs'
    t = nk.read_text()
    t = once(t,'        ok ==> write_relation::<P>(old(state)', '        ok ==> final(output)@.take(32)==P::public_model(secret.view()),\n        ok ==> write_relation::<P>(old(state)')
    t = once(t,'    proof { assert(output@ =~= public@+tag@);','    proof { assert(output@.take(32) =~= public@); assert(output@ =~= public@+tag@);')
    t = once(t,'&& i.first()==final(first)@\n      && write_relation', '&& i.first()==final(first)@ && i.first().take(32)==P::public_model(i.ephemeral())\n      && write_relation')
    t = once(t,'if self.endpoint==Endpoint::Client && i.session()==self.session {1}', 'if self.endpoint==Endpoint::Client && i.session()==self.session && i.first().take(32)==P::public_model(i.ephemeral()) {1}')
    t = once(t,'    pub fn initiator(p:P,key:', '''    pub closed spec fn recorded_secret(&self)->Seq<u8> {
        match self.state { Stage::PendingInitiator(i)=>i.ephemeral(), _=>Seq::empty() }
    }
    pub proof fn recorded_source(&self)
        requires self.endpoint()==Endpoint::Client,self.stage()==1,self.transcript().len()==1,
        ensures self.transcript()[0].take(32)==P::public_model(self.recorded_secret()),self.transcript()[0].len()==48,
    {}
    pub fn initiator(p:P,key:''')
    nk.write_text(t)
    client = src/'client.rs'
    client.write_text(once(client.read_text(),'    /// Consumes a checked offer', '''    pub proof fn recorded_stage(&self) requires self.valid(),
        ensures self.state().endpoint()==handshake::Endpoint::Client,self.state().stage()==1,
                self.state().transcript().len()==1,self.state().transcript()[0]==self.first(),
    {}
    /// Consumes a checked offer'''))
    client.write_text(once(client.read_text(),'pub fn approve<P: Primitives>', '''pub proof fn accepted_first<P: Primitives>(p:policy::Policy,encoded:Seq<u8>,nonce:&[u8;32],r:Accepted<P::Handshake>,first:Seq<u8>)
    requires accepted::<P>(p,encoded,nonce,r,first),ensures r.first()==first,r.valid(), {}
pub fn approve<P: Primitives>'''))
    effects=src/'effects.rs'
    raw=effects.read_text()
    connect=raw[raw.index('pub fn connect<I:Io'):raw.index('pub trait Hash {')]
    marked=once(connect,'pub fn connect<','pub fn connect_recorded<')
    marked=once(marked,'nonce:&[u8;32],offer_buffer:&mut[u8])',
        'nonce:&[u8;32],offer_buffer:&mut[u8],capture:&mut Ghost<Option<(Seq<u8>,client::Accepted<P::Handshake>)>>)')
    marked=once(marked,'    ensures permitted_trace','''    requires old(capture)@.is_none(),
    ensures match report.result { Ok(c)=>match final(capture)@ { Some((enc,a))=>
            report.events@.len()==2 && client::accepted::<P>(expected,enc,nonce,a,report.events@[1].bytes())
            && c.approval()==a.approval() && c.transport().transcript().len()==2
            && c.transport().transcript()[0]==report.events@[1].bytes()
            && final(io).observed()==(old(io).observed()+frame(nonce@))+frame(report.events@[1].bytes())
            && final(io).received()==(old(io).received()+frame(enc))+frame(c.transport().transcript()[1]),
            None=>false },Err(_)=>true },
        permitted_trace''')
    marked=once(marked,'    proof { client::accepted_binding::<P>', '    proof { *capture=Ghost(Some((encoded,accepted))); client::accepted_binding::<P>')
    marked=once(marked,'*capture=Ghost(Some((encoded,accepted)));', '*capture=Ghost(Some((encoded,accepted))); client::accepted_first::<P>(expected,encoded,nonce,accepted,first@);')
    marked=once(marked,'Some(c)=>Report {result:Ok(c),events:Ghost(events)},','''Some(c)=>{
            proof {
                assert(events.len()==2);
                assert(events[1].bytes()==first@);
                assert(client::accepted::<P>(expected,encoded,nonce,accepted,events[1].bytes()));
                assert(c.transport().transcript()[0]==first@);
                assert(io.observed()==(base+frame(nonce@))+frame(first@));
                assert(io.received()==(old(io).received()+frame(encoded))+frame(c.transport().transcript()[1]));
            }
            Report {result:Ok(c),events:Ghost(events)}
        },''')
    raw=once(raw,'report.events@[0]->Encrypted_before==session.transport()', 'report.events@[0].bytes().len()==25+body.len()\n            && report.events@[0]->Encrypted_before==session.transport()')
    effects.write_text(once(raw,connect,connect+marked))
    shutil.copyfile(original,src/'packet_events.rs')
    for mod,name in LOCAL.items():
        shutil.copyfile(HERE/name,src/(mod+'.rs'))
    entry=src/'lib.rs'
    entry.write_text(entry.read_text()+'\n'+'\n'.join('pub mod '+name+';' for name in ['packet_events',*LOCAL])+'\n')
    return entry,witness,origin

CONTROLS = {
    'underprice_two_preimages': ('forward_bank', 'arbitrary_encoding', '==key,n)<=2,', '==key,n)<=1,'),
    'drop_prior_owner_events': ('forwarded_receipt', 'enrolled', 'if for_owner(es.last(),owner) {tail.push(es.last().fields.ei)}', 'if false {tail.push(es.last().fields.ei)}'),
    'forget_first_post_cut_slot': ('forwarded_receipt','terminal_origin','cut<=j<es.len()-1','cut<j<es.len()-1'),
    'waive_receipt_correspondence': ('forwarded_receipt','terminal_origin','observed(es,owner,first,ct,digest), cv::counts(cv::Query::Receipt,es,fd),','observed(es,owner,first,ct,digest),'),
    'move_pre_first_cut': ('forwarded_receipt','terminal_origin','es.take(past.len() as int)==past,','true,'),
    'omit_unassociated_rows': ('forwarded_receipt','tally','!associated(row,owner,past,ei) || !cv::counts','false || !cv::counts'),
    'erase_indexed_client_draw': ('noise_nk','write_handshake','output[..32].copy_from_slice(&public);','output[..32].copy_from_slice(&[0u8;32]);'),
    'owe_success_at_stopped_receipt': ('forward_client','receipt_length','(es.len()==2 && writes==base+effects::framed(es)) ==','(es.len()==2) =='),
}


def invoke(verus, entry, work, extra):
    cmd=[verus,'--crate-name','confined_boundary','--crate-type','lib','--num-threads','1',
         '--triggers-mode','silent','--rlimit','50','--out-dir',work,*extra,entry]
    p=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    return p.returncode,p.stdout


def reject(entry, work, verus):
    checked={}
    for label,(module,fn,old,new) in CONTROLS.items():
        path=entry.with_name(module+'.rs')
        source=path.read_text()
        path.write_text(once(source,old,new))
        try:
            rc,log=invoke(verus,entry,work,['--verify-only-module',module,'--verify-function','*'+fn])
        finally:
            path.write_text(source)
        if (not rc or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',log,re.M)
                or 'verified, 0 errors' in log or re.search(r'error\[E|resource limit|timed out|internal error',log,re.I)):
            raise ValueError(label+' did not fail at the intended logical check:\n'+log)
        checked[label]=f'{module}::{fn}'
        print('rejected '+label,file=sys.stderr,flush=True)
    return checked


SCOPE = dict(endpoint='independently executing attested client, one complete observed directed receipt frame',
    source='effects::connect (client::approve -> Accepted::finish) -> effects::request on the same Io', sampled_field='first Noise packet bytes 0..32',
    public_test='directed client write delta equals 153 + fixed public body length iff the attributed complete receipt exists',
    cutoff='after approval and before the fresh client ephemeral draw',
    game='one stopped shared-bit game ending at the credited receipt', terminal_query='receipt',
    event_fields=13, historical_key='SendR with the exact approved static key and prologue',
    source_association='same stopped occurrence, receipt wire, first packet, ciphertext and client draw',
    remaining_sender='observed same-13-field responder send at or after the cut and strictly before the receipt',
    clamped_scalar_tickets=2**251, maximum_preimages_per_public_encoding=2, maximum_precomputed_mass='min(1,2*m/2^251)',
    population='integer-weight pre-draw histories with conditionally uniform index and independent residual tape',
    charged_tickets='union of unassociated, failed receipt correspondence, or post-cut matching send among credited tickets',
    same_physical_worker_established=False, source_to_game_law_assumed=True, production_entropy_verified=False,
    mandatory_ideal_issuer=False, verifies_universal_v1_impossibility=False, deployment_probability=None)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=HERE.parents[1])
    ap.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        v=a.verus.resolve()
        root=a.root.resolve()
        entry,parent,origin=stage(root,w,v)
        rc,log=invoke(v,entry,w,['--no-cheating'])
        count=re.search(r'verification results:: (\d+) verified, 0 errors',log)
        if rc or not count:raise ValueError(log)
        print(count.group(),file=sys.stderr,flush=True)
        controls=reject(entry,w,v)
        from examples import examples
        local={'proof/forwarded-offer-receipt/'+p.name:sha(p) for p in sorted(HERE.iterdir())
               if p.suffix in {'.rs','.py','.md'}}
        result=dict(schema='forwarded-offer-receipt-v1',scope=SCOPE,images=parent['images'],
            parents_sha256=PARENTS,tools_sha256=parent['tools_sha256'],production_tree_sha256=parent['source_tree_sha256'],
            inputs_sha256={**local,**CONTRACT_INPUTS},staged_sha256={p.name:sha(p) for p in sorted(entry.parent.glob('*.rs'))},
            shared_bit_game_sha256=origin['game']['game_sha256'],
            receipt_query_expression_sha256=origin['game']['query_expression_sha256']['receipt'],
            strict_no_cheating=int(count.group(1)),controls=controls,examples=examples())
        print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
