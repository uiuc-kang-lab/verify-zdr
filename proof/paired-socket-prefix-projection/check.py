#!/usr/bin/env python3
"""Qualify stopped individual receipt reads from two linked ARM64 application fixture clients."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from native import BLOCKED, CASES, CPUS, PAIRED, STOP, PINS, canonical, capture, pinned, require, sha
from scanner import line,parse
from verify import compile_observer

HERE=Path(__file__).resolve().parent


def reference(rows,limit):
    received=[bytearray(),bytearray()]
    eof=[False,False]
    acks=[(0,int(limit==0),0,b'',b'',0,0)]
    for i,(slot,kind,hexbytes,count) in enumerate(rows,1):
        if acks[-1][1] or acks[-1][2]:
            break
        data=bytes.fromhex(hexbytes)
        require(slot in (0,1) and kind in ('read','write','available','halfclose','eof')
                and bool(data)==(kind in ('read','write')) and type(count) is int and count>=0
                and (kind=='available' or count==0),'ill-formed peer operation')
        if kind=='read':
            received[slot].extend(data)
        if kind=='eof':
            require(not eof[slot],'duplicate peer EOF')
            eof[slot]=True
        a,b=(bytes(x[82:]) for x in received)
        acks.append((i,int(i==limit),int(all(eof)),a,b,int(b==bytes.fromhex('00000020')),int(len(b)==36)))
    return acks


def stopped_replays(exe,rows):
    # Malformed input after a stop must remain undecoded. A host buffering a
    # line reader may prefetch raw bytes before returning.
    for limit in range(len(rows)+1):
        data=''.join(line(r) for r in rows[:limit])+'deliberately invalid later operation\n'
        proc=subprocess.run([exe,str(limit)],input=data,capture_output=True,text=True,timeout=10)
        require(proc.returncode==0 and [parse(x) for x in proc.stdout.splitlines()]==reference(rows,limit),
                'changed stopped view or consumed post-stop input')


def assess(case,result,base):
    rows=result['rows']
    acks=reference(rows,1000)
    require(acks==result['acks'],'live observer differs from actual ordered peer operations')
    require(len(rows)==(52 if case=='eof_after_header' else 88),'unexpected number of socket reports')
    require(acks[-1][2]==1 and not any(a[2] for a in acks[:-1]),'pair terminal must be second peer EOF')
    previous=base['cut']['peer_transfers']
    prior_groups=[r for r in rows if r[1] in ('read','write')][:8]
    groups=[[s,'from client' if k=='read' else 'to client',data] for s,k,data,_ in prior_groups]
    require(groups==previous[:8],'different first flights, record or partial response')
    require(acks[-1][4].hex()==previous[8][2],'different sibling receipt')
    before=base['cut']['waiting']
    require((before['sent'],before['received'],before['pending_read_length'])==(82,87,1),'different original held cut')
    expected=base['continuations']['close' if case=='eof_after_header' else 'complete']['result']
    require(result['guest_sent_received']==[[expected['guest_socket_sent'],expected['guest_socket_received']],[118,88]],
            'guest syscall totals differ from independent archive')
    require(len(acks[-1][3])==expected['receipt_bytes'],'different earlier-lane receipt length')
    if case!='eof_after_header':
        require(hashlib.sha256(acks[-1][3]).hexdigest()==expected['receipt_sha256'],'different earlier-lane receipt')
    require(rows[9]==[1,'available','',36] and acks[10][4]==b'','different queued sibling receipt')
    require(rows[14]==[1,'available','',32] and acks[15][4]==bytes.fromhex('00000020'),
            'different post-header socket availability or bytes')
    require(rows[4]==rows[15]==[0,'available','',0],'partial lane acquired unexpected queued bytes')
    decision=48 if case=='after_receipt' else 16
    mode='halfclose' if case=='eof_after_header' else 'write'
    action='' if mode=='halfclose' else base['continuations']['complete']['peer_continuation'][1]
    require(rows[decision]==[0,mode,action,0],'different action after the selected receipt guard')
    require(acks[decision][6 if case=='after_receipt' else 5]==1,'action preceded its verified public guard')
    left_occ=0 if case=='eof_after_header' else 36
    require(rows[decision+1]==[0,'available','',left_occ] and not acks[decision+2][3],'different earlier lane availability')
    end=[i for i,r in enumerate(rows,1) if r[1]=='eof']
    require([rows[i-1][0] for i in end]==[0,1],'missing per-lane read EOFs')
    full=[next((a[0] for a in acks if len(a[3+i])==36),None) for i in range(2)]
    if case!='eof_after_header':
        require((full[0]<full[1])==(case=='after_header'),'wrong order of observed complete receipts')
    require(all(len(a[3])<=36 and len(a[4])<=36 for a in acks),'overlong receipt')
    return {'events':len(rows),'tested_stops':len(rows)+1,'earlier_lane_action_after_events':decision,
            'observed_receipt_completed_at':full,'peer_eof_observed_at':end,
            'guest_sent_received':result['guest_sent_received'],'receipt_octets_at_pair_eof':[len(acks[-1][3]),len(acks[-1][4])]}


def controls(result,base):
    rows=result['rows']
    cases=(
        ('invent_readable_digest_at_header',lambda r:r[14].__setitem__(3,36)),
        ('publish_header_before_sibling_received_it',lambda r:r.__setitem__(slice(13,15),[r[14],r[13]])),
        ('route_receipt_byte_to_other_peer',lambda r:r[18].__setitem__(0,1)),
        ('change_terminal_to_local_half_close',lambda r:r[-1].__setitem__(1,'halfclose')),
        ('alter_receipt_octet',lambda r:r[25].__setitem__(2,format(int(r[25][2],16)^1,'02x'))),
    )
    verified=[]
    for name,mutate in cases:
        r=copy.deepcopy(rows)
        mutate(r)
        try:
            # Recompute its own internally coherent acknowledgments. The
            # altered transcript must still fail against the real acquisition.
            assess('after_header',{'rows':r,'acks':reference(r,1000),
                                  'guest_sent_received':result['guest_sent_received']},base)
        except ValueError:
            verified.append(name)
        else:
            raise ValueError('accepted changed acquisition '+name)
    return verified


def evidence(root,work,args):
    stop_path=root/STOP
    pinned(stop_path,PINS[STOP])
    stop=json.loads(stop_path.read_bytes())
    for name,h in stop['tools_sha256'].items():
        pinned(args.verus.parent/name,h)
    exe,count,semantic,staged=compile_observer(root,work,args.verus,stop)
    docs,_,profiles=capture(root,work,args,exe)
    emitted,results,seen_controls={}, {},{}
    for cpu in CPUS:
        native=docs[BLOCKED]['profiles'][cpu]
        outcomes=profiles[cpu]
        results[cpu]={}
        for case in CASES:
            r=outcomes[case]
            summary=assess(case,r,native)
            stopped_replays(exe,r['rows'])
            h=hashlib.sha256(canonical(r['rows'])).hexdigest()
            emitted[h]=r['rows']
            results[cpu][case]={**summary,'trace_sha256':h}
        cuts=[outcomes[name]['rows'] for name in CASES]
        require(cuts[0][:16]==cuts[1][:16]==cuts[2][:16] and len({tuple(r[16]) for r in cuts})==3,
                'changed shared cutoff or next observable action')
        seen_controls[cpu]=controls(outcomes['after_header'],native)
    require(results['max']==results['cortex-a53'],'different observable chronology across the two fixture CPUs')
    src={'proof/paired-socket-prefix-projection/'+n:sha(HERE/n) for n in
         ('README.md','check.py','native.py','projection.rs','scan.rs','scanner.py','verify.py')}
    return {'schema':'paired-socket-prefix-projection-v1','parents_sha256':PINS,'inputs_sha256':src,
            'native_client_sha256':docs[BLOCKED]['client_sha256'],'runner_sha256':docs[BLOCKED]['runner_sha256'],
            'native_tools_sha256':docs[BLOCKED]['native_tools_sha256'],'tools_sha256':stop['tools_sha256'],
            'staged_sources_sha256':staged,'strict_verified':count,'semantic_controls':semantic,
            'acquisition_controls':seen_controls,'profiles':results,'traces':emitted,
            'scope':{'fresh_native_pairs':6,'controlled_guests_per_pair':2,'shared_socket_prefix_events':16,
                     'sibling_ready_before_read':36,'sibling_fionread_after_four_receipt_bytes':32,
                     'earlier_lane_pending_guest_recv_bytes':1,'policy_only_observes_completed_sibling_receipt_prefix':True,
                     'per_lane_eof_is_pair_terminal':False,'explicit_second_peer_eof_is_pair_terminal':True,
                     'ordinary_peer_io_only':True,'published_private_guest_result':False,
                     'native_internal_service_order':None,'chronological_instruction_or_timing_law':None,
                     'production_probability':None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('client',type=Path)
    for n in ('qemu','lld','clang'):
        parser.add_argument('--'+n,type=Path,required=True)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    a=parser.parse_args()
    if not a.verus:
        parser.error('source scripts/env.sh or set --verus')
    for n in ('qemu','clang','lld','client','sources','verus'):
        setattr(a,n,getattr(a,n).resolve())
    with tempfile.TemporaryDirectory(prefix='paired-peer-') as d:
        r=evidence(a.sources,Path(d),a)
    output=json.dumps(r,sort_keys=True,indent=2)+'\n'
    if a.check:
        require(output==(HERE/'evidence.json').read_text(),'frozen native or formal evidence differs')
        print('Verified six fresh paired native socket traces and their stopped receipt prefixes')
    else:
        print(output,end='')


if __name__=='__main__':
    main()
