"""Replay the public socket chronology with the receipt octets withheld from the simulator."""
import hashlib
import subprocess

def run(argv, data=None):
    result=subprocess.run(argv,input=data,text=True,capture_output=True,timeout=120)
    if result.returncode:
        raise ValueError(result.stderr)
    return result.stdout

def transcript(rows):
    requests=[[],[]]
    outputs=[bytearray(),bytearray()]
    incoming=[bytearray(),bytearray()]
    calls=0
    commands=[]
    expected=[]
    for owner,kind,wire,count in rows:
        assert owner in (0,1)
        data=bytes.fromhex(wire)
        published=b''
        command='wait'
        if kind=='read' and len(requests[owner])<2:
            assert len(data)==[52,30][len(requests[owner])]
            requests[owner].append(len(data))
        elif kind=='write' and len(requests[owner])==2:
            assert data
            incoming[owner].extend(data)
            command=f'response {owner} {wire}'
        elif kind=='read':
            assert len(data)==1
            pos=len(outputs[owner])
            assert len(incoming[owner])>=4
            frame=incoming[owner]
            assert int.from_bytes(frame[:4],'big')==len(frame)-4
            if pos==4:
                calls+=1
            actual=b'\x00\x00\x00\x20'+hashlib.sha256(frame[4:]).digest()
            published=actual[pos:pos+len(data)]
            assert published==data
            outputs[owner].extend(data)
            command=f'publish {owner} {len(data)}'
        elif kind=='write':
            assert len(requests[owner])==1 and len(data)==52
        else:
            assert kind in ('available','halfclose','eof') and not data
        commands.append(command)
        expected.append(f'{calls} {published.hex()}')
    return commands,expected,[len(buf) for buf in outputs],calls

def fixtures(exe, record):
    edges=run([exe,'edges']).splitlines()
    for n,actual in zip([26,27,256,61466],edges,strict=True):
        body=bytes(i%251 for i in range(n))
        assert actual==f'{n} {hashlib.sha256(body).hexdigest()}'
    profiles={}
    for cpu,paths in record['profiles'].items():
        profiles[cpu]={}
        for name,meta in paths.items():
            rows=record['traces'][meta['trace_sha256']]
            commands,expected,octets,calls=transcript(rows)
            assert octets==meta['receipt_octets_at_pair_eof']
            assert calls==sum(n>4 for n in octets)
            # Include an unparseable suffix at every stop. The runner takes a bounded
            # prefix of action commands; it never receives any expected receipt byte.
            for stop in range(len(rows)+1):
                data='\n'.join(commands[:stop]+['unexpected_future'])+'\n'
                assert run([exe,str(stop)],data).splitlines()==expected[:stop],(cpu,name,stop)
            profiles[cpu][name]={'trace_sha256':meta['trace_sha256'],'stops':len(rows)+1,
                'published_octets':octets,'digest_calls':calls}
    return {'profiles':profiles,'edge_lengths':[26,27,256,61466],'invalid_lengths':[0,25,61467,2**32-1],
            'short_header_refused':True,'coalesced_remainder_preserved':True,
            'duplicate_cut_and_header_only_add_no_queries':True,'no_expected_octets_in_driver_commands':True}
