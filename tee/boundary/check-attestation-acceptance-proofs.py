#!/usr/bin/env python3
"""Verify production DER/acceptance code and reject semantic source mutants.

Uses exact checked dependencies, no assumptions or stubs. Compiler/type errors,
timeouts and solver resource failures do not count as semantic rejections.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
LOGS=ROOT/'target'/'attestation-acceptance-regressions'
LOGS.mkdir(parents=True,exist_ok=True)
MUTATIONS=[
 ('der-wrong-tag','attestation_der','bytes[at]!=tag','false && bytes[at]!=tag'),
 ('der-nonminimal-long-length','attestation_der','bytes[at+2]<128','bytes[at+2]<127'),
 ('der-leading-length-zero','attestation_der','bytes[at+2]==0','false && bytes[at+2]==0'),
 ('der-length-substitution','attestation_der','bytes[at+2] as usize*256+','bytes[at+2] as usize*255+'),
 ('der-trailing-bytes','attestation_der','if outer.end!=bytes.len()','if false && outer.end!=bytes.len()'),
 ('der-signature-unused-bits','attestation_der','bytes[signature.content]!=0','bytes[signature.content]>1'),
 ('der-version-substitution','attestation_der','version.contents(bytes),&[2u8,1u8,2u8]','version.contents(bytes),&[2u8,1u8,1u8]'),
 ('der-algorithm-disagreement','attestation_der','if !equal(&bytes[algorithm.start..algorithm.end]','if false && !equal(&bytes[algorithm.start..algorithm.end]'),
 ('der-curve-substitution','attestation_der','0u8,34u8])','0u8,35u8])'),
 ('der-point-type-substitution','attestation_der','bytes[k.content+1]==4','bytes[k.content+1]==5'),
 ('der-noncanonical-critical','attestation_der','bytes[oid.end+2]!=255','bytes[oid.end+2]!=1'),
 ('der-certificate-signing-bit','attestation_der','bits%8>=2','bits%8>=6'),
 ('der-digital-signature-bit','attestation_der','bits/128!=1','false && bits/128!=1'),
 ('der-padding-underflow','attestation_der','bits as u16 % (2*mask)==mask','bits as u16 % (2*mask)==0'),
 ('der-duplicate-key-usage','attestation_der','if found || !valid_usage','if false && found || !valid_usage'),
 ('der-missing-key-usage','attestation_der','if at==end {return found;}','if at==end {return true;}'),
 ('der-reject-all-valid-leafs','attestation_der','p384_key(bytes,&f.spki) && leaf_usage','false && p384_key(bytes,&f.spki) && leaf_usage'),
 ('path-decimal-digit','attestation_path','if b<48 || b>57','if b<48 || b>58'),
 ('path-leap-century','attestation_path','let leap=if d.month>2 && d.year%4==0 && (d.year%100!=0 || d.year%400==0)','let leap=if d.month>2 && d.year%4==0'),
 ('path-utc-century','attestation_path','if short>=50 {short+1900}','if short>=51 {short+1900}'),
 ('path-calendar-day','attestation_path','day>days || hour>=24','day>days+1 || hour>=24'),
 ('path-reversed-validity','attestation_path','b.span.end!=v.end || a.seconds>b.seconds','b.span.end!=v.end || false && a.seconds>b.seconds'),
 ('path-basic-ca-bit','attestation_path','Some(Basic{ca:true,maximum:16})','Some(Basic{ca:false,maximum:16})'),
 ('path-basic-length-value','attestation_path','maximum:bytes[s.content+5]','maximum:16'),
 ('path-usage-padding','attestation_path','if bits%(2*mask)!=mask','if false && bits%(2*mask)!=mask'),
 ('path-unknown-extension','attestation_path','else if equal(oid,&[85,29,31]) {Some(4)} else {None}','else if equal(oid,&[85,29,31]) {Some(4)} else {Some(4)}'),
 ('path-duplicate-extension','attestation_path','if state.seen[id as usize]','if false && state.seen[id as usize]'),
 ('path-missing-basic','attestation_path','if state.seen[0] && state.seen[1]','if state.seen[1]'),
 ('path-critical-basic','attestation_path','if !e.critical {return None;}','if false && !e.critical {return None;}'),
 ('path-positive-integer','attestation_path','t.content<t.end && bytes[t.content]<128','t.content<t.end && bytes[t.content]<=128'),
 ('path-scalar-origin','attestation_path','out[48-len+i]=bytes[start+i]','out[48-len+i]=bytes[start]'),
 ('path-signature-halves','attestation_path','out[48+i]=sb[i]','out[48+i]=rb[i]'),
 ('path-serial-size','attestation_path','serial.end-serial.content<=20 || bytes[serial.content]==0','serial.end-serial.content<=21 || bytes[serial.content]==0'),
 ('path-signature-algorithm','attestation_path','&[6,8,42,134,72,206,61,4,3,3]','&[6,8,42,134,72,206,61,4,3,2]'),
 ('path-issuer-name','attestation_path','if !equal(&parent[pp.fields.subject.start..pp.fields.subject.end]','if false && !equal(&parent[pp.fields.subject.start..pp.fields.subject.end]'),
 ('path-authority-id','attestation_path','if !equal(a.contents(child),s.contents(parent))','if false && !equal(a.contents(child),s.contents(parent))'),
 ('path-tbs-header','attestation_path','p.hash384(&child[cp.certificate.tbs.start..cp.certificate.tbs.end])','p.hash384(&child[cp.certificate.tbs.content..cp.certificate.tbs.end])'),
 ('p384-zero-component','p384_signature','    smaller && (allow_zero || nonzero)','    smaller'),
 ('p384-order-inclusive','p384_signature','    smaller && (allow_zero || nonzero)','    !larger && (allow_zero || nonzero)'),
 ('p384-field-inclusive','p384_signature','    smaller && (allow_zero || nonzero)','    (smaller || (allow_zero && !larger)) && (allow_zero || nonzero)'),
 ('p384-drop-y-bound','p384_signature','&& in_field(&point[49..])','&& in_field(&point[1..49])'),
 ('p384-ignore-point-prefix','p384_signature','(point[0]==2 || point[0]==3) && in_field','true && in_field'),
 ('p384-skip-certificate-point','attestation_path','if !crate::p384_signature::canonical_point','if false && !crate::p384_signature::canonical_point'),
 ('p384-wrong-order','p384_signature','0xcc, 0xc5, 0x29, 0x73','0xcc, 0xc5, 0x29, 0x74'),
 ('p384-ignore-second-component','p384_signature','in_range(r) && in_range(s)','in_range(r) && in_range(r)'),
 ('p384-swapped-components','p384_signature','Some((&signature[..48],&signature[48..]))','Some((&signature[48..],&signature[..48]))'),
 ('path-signature-parent','attestation_path','crate::p384_signature::verify(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature)','crate::p384_signature::verify(p,&child[cp.point.content+1..cp.point.end],&digest,&cp.signature)'),
 ('path-pinned-root','attestation_path','if !equal(chain[0],root)','if false && !equal(chain[0],root)'),
 ('path-ca-time','attestation_path','if now<cp.not_before || now>cp.not_after','if now<cp.not_before'),
 ('path-ca-constraint','attestation_path','if !cp.extensions.basic.ca || cp.extensions.usage/4%2!=1','if cp.extensions.usage/4%2!=1'),
 ('path-ca-key-usage','attestation_path','if !cp.extensions.basic.ca || cp.extensions.usage/4%2!=1','if !cp.extensions.basic.ca'),
 ('path-path-length','attestation_path','if (cp.extensions.basic.maximum as usize)<chain.len()-i-1','if false && (cp.extensions.basic.maximum as usize)<chain.len()-i-1'),
 ('path-intermediate-signature','attestation_path','if i>0 && !verify_link','if false && i>0 && !verify_link'),
 ('path-leaf-time','attestation_path','if now<lp.not_before || now>lp.not_after','if now>lp.not_after'),
 ('path-leaf-ca','attestation_path','if lp.extensions.basic.ca || lp.extensions.usage%256/128!=1','if lp.extensions.usage%256/128!=1'),
 ('path-leaf-signing-usage','attestation_path','lp.extensions.usage%256/128!=1 || lp.extensions.usage%8>=2','lp.extensions.usage%8>=2'),
 ('path-leaf-no-certsign','attestation_path',' || lp.extensions.usage%8>=2 {return Err(Rejection::Leaf);}',' {return Err(Rejection::Leaf);}'),
 ('path-leaf-signature','attestation_path','if !verify_link(p,chain[last]','if false && !verify_link(p,chain[last]'),
 ('acceptance-stale-evidence' ,'attestation_acceptance','if !cose::fresh_timestamp','if false && !cose::fresh_timestamp'),
 ('acceptance-wrong-clock','attestation_acceptance','path::verify(p,root,v.certificate,&v.cabundle,now)','path::verify(p,root,v.certificate,&v.cabundle,0)'),
 ('acceptance-wrong-signature-message','attestation_acceptance','p.hash384(&signed)','p.hash384(payload)'),
 ('acceptance-invalid-signature','attestation_acceptance','if !crate::p384_signature::verify','if false && !crate::p384_signature::verify'),
 ('acceptance-wrong-report-data','attestation_acceptance','Accepted{measurement,report_data:*report_data}','Accepted{measurement,report_data:[0u8;32]}'),
 ('acceptance-wrong-measurement','attestation_acceptance','p.hash256(&measurement_preimage(pcrs))','p.hash256(&pcrs[0])'),
 ('acceptance-pcr-order','attestation_acceptance','out[25+k*48+j]=pcrs[k][j]','out[25+k*48+j]=pcrs[0][j]'),
 ('acceptance-debug-label','attestation_acceptance','debug:false,application_enclave:false','debug:true,application_enclave:false'),
 ('acceptance-boundary-label','attestation_acceptance','debug:false,application_enclave:false','debug:false,application_enclave:true'),
 ('acceptance-tcb-label','attestation_acceptance','tcb:policy::Tcb::AwsManaged','tcb:policy::Tcb::UpToDate'),
]

def verify(path):
    return subprocess.run([os.environ['ZDR_VERUS'],'--crate-type','lib','--no-cheating','--triggers-mode','silent',str(path)],
        text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
def semantic_failure(result,module):
    out=result.stdout
    failed_vc = (re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', out)
        and re.search(r'error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied|decreases not satisfied)', out))
    # A false closed numeric equality in by(compute) is rejected before the SMT summary.
    false_equality = re.search(r'^error: expression simplifies to `([0-9]+) == ([0-9]+)`, which evaluates to false$', out, re.M)
    failed_computation = false_equality and int(false_equality[1]) != int(false_equality[2])
    return (result.returncode!=0 and (failed_vc or failed_computation)
        and module+'.rs:' in out
        and not re.search(r'rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E',out,re.I))

source=(ROOT/'src'/'lib.rs').read_text();a=source.index('pub fn same_digest(');b=source.index('\n/// Changing bytes outside',a)
helper=source[a:b]
if helper.count('pub fn ')!=1 or any(s in helper for s in ('assume(','external_body','admit(')):
    raise SystemExit('same_digest extraction changed')
names=('policy','attestation_parser','attestation_document','attestation_der','attestation_path','attestation_acceptance','p384_signature')
modules={name:(ROOT/'src'/(name+'.rs')).read_text() for name in names}
harness='use vstd::prelude::*;\nverus! {\n'+helper+'\n}\nextern crate alloc;\n'+''.join('pub mod '+n+';\n' for n in names)
with tempfile.TemporaryDirectory(prefix='zdr-attestation-acceptance-') as tmp:
    directory=Path(tmp);entry=directory/'lib.rs';entry.write_text(harness)
    for name,code in modules.items():(directory/(name+'.rs')).write_text(code)
    result=verify(entry);(LOGS/'baseline.log').write_text(result.stdout)
    if result.returncode:raise SystemExit('Baseline proof failed: '+str(LOGS/'baseline.log'))
    tested=0
    for name,module,old,new in MUTATIONS:
        if modules[module].count(old)!=1:raise SystemExit('Mutation source drift: '+name)
        path=directory/(module+'.rs');path.write_text(modules[module].replace(old,new))
        result=verify(entry);(LOGS/(name+'.log')).write_text(result.stdout);path.write_text(modules[module])
        if not semantic_failure(result,module):raise SystemExit('Mutation not rejected semantically: '+name)
        tested+=1
        print('Rejected by proof: '+name,flush=True)
assert tested==len(MUTATIONS)
print('All '+str(tested)+' checked DER/path/acceptance regressions rejected.')
