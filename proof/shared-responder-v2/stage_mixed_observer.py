"""Retain the existing private activation boolean without repeating a receipt operation."""
from pathlib import Path
import shutil
HERE=Path(__file__).resolve().parent
ARTICLE=HERE/'mixed_observer.rs'
INPUTS=(Path(__file__),ARTICLE)

def once(text,old,new):
    if text.count(old)!=1:raise ValueError('different qualified private activation: '+old)
    return text.replace(old,new)

def activate_status(entries):
    root=entries['independent_private'][0]
    p=root.with_name('independent_private_rounds.rs');s=p.read_text()
    start=s.index('    pub fn activate<');body=s.index('\n    {\n        let (response,legacy)',start);end=s.index('\n    }\n}',body)+len('\n    }')
    signature=s[start:body];source=s[start:end]
    new=once(source,'pub fn activate<','pub fn activate_with_status<')
    new=once(new,'Ghost<Option<PrivateResult<H>>>)','Ghost<Option<PrivateResult<H>>>,bool)')
    new=once(new,'ensures final(app).valid(),','ensures out.3==out.2@.is_some(),final(app).valid(),')
    new=once(new,'let value=if do_v2{app.complete(s).1}else{Ghost(None)};',
             'let (completed,value)=if do_v2{app.complete(s)}else{(false,Ghost(None))};')
    new=once(new,'(response,Ghost(turn),value)','(response,Ghost(turn),value,completed)')
    wrapper='''
    {
        let (record,row,value,_completed)=self.activate_with_status(app,s,origin,ledger,do_v2,do_old);
        (record,row,value)
    }'''
    p.write_text(s[:start]+new+'\n'+signature+wrapper+s[end:])

def attach(root):
    s=root.read_text()
    if 'pub mod mixed_observer;' in s:raise ValueError('mixed observer already present')
    root.write_text(s+'\npub mod mixed_observer;\n')
    target=root.with_name(ARTICLE.name)
    if target.resolve()!=ARTICLE.resolve():shutil.copyfile(ARTICLE,target)

CASES=(
    ("publish_the_protected_original_registrar_slot","mixed_observer.rs","mixed_observer","Cuts::step",
     "super::original(ledger,wire,socket,old_host)","super::original(ledger,wire,wire,old_host)"),
    ("defer_a_simultaneous_public_difference","mixed_observer.rs","mixed_observer","Cuts::witness",
     "if r.published(true)!=r.published(false){Found","if r.published(true)!=r.published(false) && cause(r.delivery(),auth).is_none(){Found"),
    ("continue_an_unexecuted_host_choice","mixed_observer.rs","mixed_observer","Cuts::witness",
     "if i>=rows.len() || !selected(rows[i as int],h,private,signal,host){Found","if i>=rows.len(){Found"),
    ("ignore_the_private_recipient_address","mixed_observer.rs","mixed_observer","Cuts::witness",
     "else if d.ready(authorized) && d.v2().unwrap().address!=d.recipient().unwrap().address(){","else if false{"),
    ("accept_an_unobserved_original_callback_return","mixed_observer.rs","mixed_observer","same_callback",
     "covered(law,h,signal,row.public_choice().1,row.original())","covered(law,h,signal,row.public_choice().1,row.v2())"),
)
