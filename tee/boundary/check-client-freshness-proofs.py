#!/usr/bin/env python3
"""Reject semantic changes to the actual approved client and nonce budget.

The unchanged full crate must pass --no-cheating. Syntax/type failures, timeouts
and dependency errors do not count as proof rejections.
"""
from pathlib import Path
import shutil
import tempfile

from mutation_verus import baseline_passed, rejected, verify

ROOT = Path(__file__).resolve().parent
MUTATIONS = [
    ('client-releases-wrong-limits', 'client.rs', 'Accepted::finish',
     'Some(t) => Some(Established { state:t,max_request:self.max_request,',
     'Some(t) => Some(Established { state:t,max_request:self.max_response,'),
    ('client-seals-wrong-body', 'client.rs', 'Established::request',
     'composition::send_request(&mut self.state,id,body,record,ciphertext,self.max_request as usize)',
     'composition::send_request(&mut self.state,id,&body[..0],record,ciphertext,self.max_request as usize)'),
    ('client-substitutes-request-id', 'client.rs', 'Established::request',
     'id:*id,approval:self.approval },n)', 'id:[0;8],approval:self.approval },n)'),
    ('client-accepts-wrong-response-id', 'client.rs', 'Awaiting::finish',
     'composition::receive_response(&mut self.state,ciphertext,&self.id,plaintext,self.max_response as usize)',
     'composition::receive_response(&mut self.state,ciphertext,&[0;8],plaintext,self.max_response as usize)'),
    ('nonce-allows-noninitial-transport', 'freshness.rs', 'Guarded::new',
     'if inner.sending_nonce()!=0 || inner.receiving_nonce()!=0 {', 'if false {'),
    ('nonce-send-ignores-counter', 'freshness.rs', 'Budget::take_send',
     'let accepted=!self.sent && !self.failed && observed==0;',
     'let accepted=!self.sent && !self.failed;'),
    ('nonce-receive-ignores-terminal-state', 'freshness.rs', 'Budget::take_receive',
     'let accepted=!self.received && !self.failed && observed==0;',
     'let accepted=!self.received && observed==0;'),
    ('nonce-send-not-burned', 'freshness.rs', 'Budget::take_send', 'self.sent=true;', 'self.sent=false;'),
    ('nonce-receive-not-burned', 'freshness.rs', 'Budget::take_receive', 'self.received=true;', 'self.received=false;'),
    ('nonce-failure-reopens', 'freshness.rs', 'Budget::fail', '    { self.failed=true; }\n}', '    { self.failed=false; }\n}'),
    ('nonce-open-bypasses-reservation', 'freshness.rs', 'Guarded::open_once',
     'if !self.budget.take_receive(self.inner.receiving_nonce()) {', 'if false {'),
    ('nonce-seal-bypasses-reservation', 'freshness.rs', 'Guarded::seal_once',
     'if !self.budget.take_send(self.inner.sending_nonce()) {', 'if false {'),
    ('nonce-double-decryption-attempt', 'freshness.rs', 'Guarded::open_once',
     'let result=self.inner.decrypt(ciphertext,plaintext);',
     'let _=self.inner.decrypt(ciphertext,plaintext); let result=self.inner.decrypt(ciphertext,plaintext);'),
    ('nonce-double-encryption-attempt', 'freshness.rs', 'Guarded::seal_once',
     'let result=self.inner.encrypt(plaintext,ciphertext);',
     'let _=self.inner.encrypt(plaintext,ciphertext); let result=self.inner.encrypt(plaintext,ciphertext);'),
    ('nonce-open-error-allows-retry', 'freshness.rs', 'Guarded::open_once',
     'let result=self.inner.decrypt(ciphertext,plaintext);\n        if result.is_err() { self.budget.fail(); }',
     'let result=self.inner.decrypt(ciphertext,plaintext);'),
    ('nonce-seal-error-allows-retry', 'freshness.rs', 'Guarded::seal_once',
     'let result=self.inner.encrypt(plaintext,ciphertext);\n        if result.is_err() { self.budget.fail(); }',
     'let result=self.inner.encrypt(plaintext,ciphertext);'),
]

def main():
    logs=ROOT/'target/client-freshness-proof-regressions'
    logs.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='client-freshness-proofs-') as temp:
        source=Path(temp)/'src'
        shutil.copytree(ROOT/'src',source)
        baseline = verify(source)
        (logs / 'baseline.log').write_text(baseline.stdout)
        if not baseline_passed(baseline):
            raise SystemExit('Unchanged baseline failed: '+str(logs/'baseline.log'))
        for name,file,function,before,after in MUTATIONS:
            path=source/file
            original=path.read_text()
            if original.count(before)!=1:
                raise SystemExit('Expected one mutation anchor: '+name)
            path.write_text(original.replace(before,after,1))
            result = verify(source, module=path.stem, function=function)
            (logs / (name + '.log')).write_text(result.stdout)
            path.write_text(original)
            if not rejected(result, path):
                raise SystemExit('Mutation did not fail a proof obligation: '+str(logs/(name+'.log')))
            print('Rejected by proof: '+name,flush=True)
    print(f'All {len(MUTATIONS)} client/nonce semantic mutations rejected.')

if __name__=='__main__':
    main()
