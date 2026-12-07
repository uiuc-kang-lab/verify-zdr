#!/usr/bin/env python3
"""Rebind the native response check and receipt-attempt event to two selected responder profiles."""
import argparse
import json
from importlib.metadata import version
from itertools import product
from pathlib import Path
import sys
import tempfile

from check_first_flight_client import HERE, ROOT, CLIENT, file_offset, sha
from kv_lifetime_machine import require
from client_application_verdict import decision, awaiting_owner
from client_application_verdict_write import write_step
from client_application_verdict_vectors import paired

INGRESS=HERE/'second_flight_ingress_evidence.json'
PRIOR=HERE/'application-receipt-evidence.json'
SOURCE=HERE/'client_application_verdict_source_evidence.json'

CASES=('too_short','too_long','tag_reject','wrong_count','kind','reserved_status','error_body',
       *(f'id{i}' for i in range(8)), 'complete','status')
MUTATIONS=(
    ('wrong saved request id',0x3840d0,'750340f9','f5031faa',awaiting_owner,(),'expected ID in Awaiting'),
    ('ignore open count',0x3857a8,'61060054','1f2003d5',decision,('wrong_count',),'private validation tag'),
    ('accept type one',0x3857b0,'1f090071','1f050071',decision,('complete',),'private validation tag'),
    ('reject status three',0x3857bc,'bf0e0071','bf060071',decision,('status',),'private validation tag'),
    ('allow payload on error',0x3857cc,'41050054','1f2003d5',decision,('error_body',),'private validation tag'),
    ('skip last id byte',0x38584c,'41010054','1f2003d5',decision,('id7',),'private validation tag'),
    ('release digest on invalid response',0x384314,'00010036','00010037',decision,('kind',),'no extra digest or network effect'),
    ('hash wrong address',0x38433c,'e00315aa','e00316aa',decision,('complete',),'digest original ciphertext and tag argument 0'),
    ('exclude wire bytes from hash',0x384340,'e10317aa','e10313aa',decision,('complete',),'digest original ciphertext and tag argument 1'),
    ('wrong private status',0x38437c,'14210039','1f210039',decision,('status',),'authenticated private status'),
    ('truncate receipt header',0x382984,'0800a452','0800a252',write_step,('header','progress','checked','installed'),'fixed receipt header'),
    ('resend prior digest bytes',0x3829ec,'6102158b','e10313aa',write_step,('body','progress','direct','installed'),'send original digest or header suffix argument 1'),
)


def controls(image):
    out={}
    for name,pc,original,new,fn,args,reason in MUTATIONS:
        offset=file_offset(image,pc)
        require(image[offset:offset+4].hex()==original,'different mutation source '+name)
        changed=image[:offset]+bytes.fromhex(new)+image[offset+4:]
        try:
            fn(changed,*args)
        except ValueError as exc:
            require(reason in str(exc),f'{name}: unrelated failure: {exc}')
        else:
            raise ValueError('surviving mutation '+name)
        out[name]={'pc':hex(pc),'diagnostic':reason}
    return out


def run(client,original,framed,clang,lld,qemu):
    elf=client.read_bytes()
    require(sha(elf)==CLIENT,'wrong client executable')
    require(sha(INGRESS.read_bytes())=='514166ee0f0e7ea465e8fa4f4f723858f1881d4273a5dac2bb511678dd6c78d6'
            and sha(PRIOR.read_bytes())=='fe48ec4b20b248fd0b9df349bec472a415ba375dc95e08f5351edd08288552aa',
            'changed client or server qualification')
    ingress,record,source=(json.loads(p.read_bytes()) for p in (INGRESS,PRIOR,SOURCE))
    require(ingress['client_elf_sha256']==CLIENT and source['parser_sha256']==sha((ROOT/'tee/boundary/src/records.rs').read_bytes())
            and source['adapter_sha256']==sha((HERE/'client_application_verdict.rs').read_bytes())
            and source['source_checker_sha256']==sha((HERE/'check_client_application_verdict_source.py').read_bytes())
            and len(source['rejected_controls'])==4 and source['verified_including_dependencies']>140,'different protected source adapter')
    services={'original':original,'framed':framed}
    hashes={k:sha(p.read_bytes()) for k,p in services.items()}
    require(hashes==record['predecessor']['images'] and all(ingress['services'][k]['elf_sha256']==h for k,h in hashes.items()),
            'incoming service profiles differ from receipt application proof')
    crypto={case:decision(elf,case) for case in CASES}
    crypto.update({case+'/receipt_io_error':decision(elf,case,'io_error') for case in ('complete','status')})
    writes={}
    for part,mode,event in product(('header','body'),('checked','direct'),('progress','zero','eintr','table_error','other_error')):
        for callbacks in (('installed',) if event in ('progress','zero') else ('installed','cold')):
            writes['/'.join((part,mode,event,callbacks))]=write_step(elf,part,event,mode,callbacks)
    with tempfile.TemporaryDirectory() as tmp:
        observations=paired(client,services,Path(tmp),clang,lld,qemu,hashes|{'client':CLIENT})
    inputs={Path(m.__file__).resolve() for m in tuple(sys.modules.values()) if getattr(m,'__file__',None)
            and Path(m.__file__).suffix=='.py' and Path(m.__file__).resolve().is_relative_to(ROOT)}
    inputs.update([INGRESS,PRIOR,SOURCE,HERE/'client_application_verdict_fixture.S',HERE/'client_application_verdict.rs',
                   HERE/'check_client_application_verdict_source.py',HERE/'second_flight_ingress_runtime.S',
                   HERE/'client_second_socket.S',HERE/'responder-owner-client-layout.json',HERE/'responder_owner_service.S',
                   HERE/'finished-channel-layout.json',HERE/'framed-responder-owner-evidence.json',HERE.parent/'offer-wire/machine.py',
                   ROOT/'experiments/static-sha256/client_initiate_record_vectors.S',ROOT/'experiments/static-sha256/responder-initial-layout.json',
                   ROOT/'tee/boundary/src/records.rs',ROOT/'tee/boundary/src/composition.rs',ROOT/'tee/boundary/src/effects.rs',
                   ROOT/'tee/nitro/src/protocol.rs',ROOT/'tee/nitro/src/bin/client.rs',ROOT/'proof/noise-packets/application_lane.rs'])
    return {'client_elf_sha256':CLIENT,'services':ingress['services'],'incoming_application_proof_sha256':sha(PRIOR.read_bytes()),
            'source_adapter_sha256':sha(SOURCE.read_bytes()),'awaiting_owner':awaiting_owner(elf),'native_decisions':crypto,
            'receipt_write_steps':writes,'controls':controls(elf),'qemu':observations,
            'geometry':{'complete_frame':'0x3842d8','public_open':'0x5137d0','open_return':'0x3857a0',
                        'validated_or_rejected':'0x384314','sha256':'0x38efa4','receipt_attempt':'0x382964','caller_ret':'0x38420c'},
            'scope':'Conditional public client transport open and SHA256 contracts, ordinary ownership/drop, noncancelled Linux writes. The protected adapter consumes a real reached lane, its held digest, expected ID, maximum and actual private open outcome. Origin of a matching service response, runtime scheduling and delivery remain external.',
            'tools_sha256':{k:sha(p.read_bytes()) for k,p in [('clang',clang),('lld',lld),('qemu',qemu)]},'triton':version('triton-library'),
            'source_inputs_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sorted(inputs)}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ('client','original','framed'):
        parser.add_argument(k,type=Path)
    for k in ('clang','lld','qemu'):
        parser.add_argument('--'+k,type=Path,required=True)
    print(json.dumps(run(**vars(parser.parse_args())),indent=2,sort_keys=True))
