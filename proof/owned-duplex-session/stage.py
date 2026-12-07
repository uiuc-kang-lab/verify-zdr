"""Add a ghost decision snapshot to three source-faithful monitored caller bodies."""
import hashlib
from pathlib import Path
import runpy
import shutil

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE=ROOT/'proof'
erase=runpy.run_path(str(BASE/'offer-verifier-queries/erasure.py'))


def once(source,old,new):
    if source.count(old)!=1:
        raise ValueError('changed caller source '+old)
    return source.replace(old,new)


def function(source,signature):
    a=source.index(signature)
    b=source.index('\n{',a)+1
    return source[a:erase['block_end'](source,b)]


def copy(src,signature,old,new,success):
    text=function(src,signature)
    result=once(text,'fn '+old+'<','fn '+new+'<')
    anchor='port:&mut audit::Port<K,O>)'
    result=once(result,anchor,'port:&mut audit::Port<K,O>,cut:&mut Ghost<Option<crate::owned_decision::Cut<O>>>)')
    anchor='    ensures final(port).joined'
    spec='    ensures '+success+' ==> final(cut)@==Some(crate::owned_decision::at(final(port),final(log)@,final(time)@)),\n        final(port).joined'
    result=once(result,anchor,spec)
    return text,result


def normalized(body):
    source=body[body.index('\n{')+1:]
    return erase['erase'](source)


def capture_site(after,store):
    # Pin the placement immediately after the one successful real approval.
    call='let accepted=match client::approve_monitored(primitives,expected,nonce,&offer_buffer[..length],&mut first,log,time,port) {'
    arm='Some(a)=>a,None=>return Report {result:Err(Error::Protocol),events:Ghost(events)},'
    if ''.join((call+arm+'};'+store).split()) not in ''.join(after.split()):
        raise ValueError('approval snapshot moved away from its return')


def snapshot(lib):
    result={}
    fp=lib.with_name('effects.rs')
    text=fp.read_text()
    before,after=copy(text,'pub fn connect_monitored<','connect_monitored','connect_at_decision','report.result is Ok')
    anchor='    proof { client::accepted_binding'
    store='    proof { *cut=Ghost(Some(crate::owned_decision::at(port,log@,time@))); }\n'
    after=once(after,anchor,store+anchor)
    capture_site(after,store)
    if normalized(before)!=normalized(after):
        raise ValueError('altered approval caller')
    result['effects::connect_monitored']=hashlib.sha256('\n'.join(normalized(before)).encode()).hexdigest()
    fp.write_text(text+'\nverus! {\n'+after+'\n}\n')
    fp=lib.with_name('monitored_client_session.rs')
    text=fp.read_text()
    additions=[]
    for signature,old,new,callee,newcallee in [
        ('fn connect<','connect','connect_at_decision','effects::connect_monitored','effects::connect_at_decision'),
        ("pub fn authorize<'a",'authorize','authorize_at_decision','connect','connect_at_decision'),
    ]:
        before,after=copy(text,signature,old,new,'r is Some')
        needle=callee+'('
        after=once(after,needle,newcallee+'(')
        after=once(after,'log,time,port)','log,time,port,cut)')
        norm=normalized(after)
        erase['replace_tokens'](norm,newcallee+'(',callee+'(')
        erase['replace_tokens'](norm,'log,time,port,cut)','log,time,port)')
        if norm!=normalized(before):
            raise ValueError('altered monitored '+old)
        result['monitored_client_session::'+old]=hashlib.sha256('\n'.join(norm).encode()).hexdigest()
        additions.append(after)
    fp.write_text(text+'\nverus! {\n'+'\n'.join(additions)+'\n}\n')
    return result


def stage(work):
    lib=runpy.run_path(str(BASE/'monitored-client-session/stage.py'))['stage'](work)
    runpy.run_path(str(BASE/'monitored-session-owner/check.py'))['extend'](lib)
    runpy.run_path(str(BASE/'duplex-application-response/stage.py'))['extend'](lib)
    copies=snapshot(lib)
    shutil.copyfile(HERE/'cut.rs',lib.with_name('owned_decision.rs'))
    shutil.copyfile(HERE/'session.rs',lib.with_name('owned_duplex_session.rs'))
    with lib.open('a') as out:
        out.write('\npub mod owned_decision;\n#[cfg(verus_keep_ghost)]\npub mod owned_duplex_session;\n')
    return lib,copies
