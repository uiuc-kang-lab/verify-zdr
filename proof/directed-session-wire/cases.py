"""Independent comparisons with public fixture frames and retained archive bodies."""
from hashlib import sha256
from io import BytesIO
import struct
import subprocess
import sys
from unittest.mock import patch

PHASES = ('challenge','offer','first','second','request','response','receipt')
FIELDS = ('challenge','offer','first_flight','second_flight',
          'request_ciphertext','response_ciphertext','receipt')
DIRECTIONS = ('client-to-service','service-to-client') * 3 + ('client-to-service',)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return sha256(data).hexdigest()


def wire(body):
    return struct.pack('>I', len(body)) + body


def streams(frames):
    return [b''.join(frames[lane::2]) for lane in (0,1)]


def run_encoder(exe, frames):
    output = subprocess.check_output([exe], text=True,
                                     input=''.join(f[4:].hex()+'\n' for f in frames))
    actual = [bytes.fromhex(line) for line in output.splitlines()]
    require(actual == streams(frames), 'verified encoder differs from complete directed bytes')
    return [{'bytes':len(raw), 'sha256':digest(raw)} for raw in actual]


def native_suffixes(root, exe):
    sys.path.insert(0,str(root/'proof/ideal-attestation'))
    from native_relay_stopping import archived
    result = {}
    for cpu, case in [('max','honest'),('cortex-a53','honest'),('max','model-answer')]:
        events = archived(case, cpu)
        for profile in ('original','framed'):
            read_phases = [e['phase'] for e in events
                           if e['kind']=='read' and e['source'].split('/')[0]==profile]
            require(tuple(read_phases)==PHASES[2:], 'changed native read chronology')
            original = []
            forwarded = []
            for i, phase in enumerate(PHASES[2:]):
                sender, receiver = ('client','service') if i%2==0 else ('service','client')
                reads = [e for e in events if e['kind']=='read' and e['phase']==phase
                         and e['source']==f'{profile}/{sender}' and e['destination']=='relay']
                writes = [e for e in events if e['kind']=='write' and e['phase']==phase
                          and e['source']=='relay' and e['destination']==f'{profile}/{receiver}']
                require(len(reads)==1 and writes, 'missing directed native frame or destination')
                frame = bytes.fromhex(reads[0]['bytes'])
                groups = [bytes.fromhex(e['bytes']) for e in writes]
                require(len(frame)>4 and wire(frame[4:])==frame and b''.join(groups)==frame,
                        'frame header or corresponding delivered byte sequence differs')
                original.append(frame)
                forwarded.append(len(groups))
            require([len(f) for f in original[:2]]==[52,52] and
                    sha256(original[3][4:]).digest()==original[4][4:], 'native receipt relation')
            result[f'{case}/{cpu}/{profile}'] = {
                'phase_payload_lengths':[len(f)-4 for f in original],
                'frame_sha256':[digest(f) for f in original],
                'directed_suffixes':run_encoder(exe,original),
                'existing_relay_write_groups':forwarded}
    return result


class Peer:
    """An in-memory stream. recv can fragment a header or body at any read."""
    def __init__(self, data, chunk):
        self.incoming = BytesIO(data)
        self.outgoing = []
        self.chunk = chunk

    def settimeout(self, interval):
        require(interval>0, 'fixture exhausted its deadline')

    def recv(self, size):
        return self.incoming.read(min(size,self.chunk))

    def sendall(self, data):
        self.outgoing.append(bytes(data))


def reject(fn, diagnostic):
    try:
        fn()
    except ValueError as err:
        require(diagnostic in str(err), 'unexpected negative control: '+str(err))
    else:
        raise ValueError('accepted negative control '+diagnostic)


def synthetic(root, exe):
    sys.path.insert(0,str(root/'tee/release'))
    import gate
    import observe_client_session as observer
    import qualify_client_session as session
    import session_frames as source
    require(tuple(observer.PAYLOAD_FIELDS)==FIELDS and tuple(source.DIRECTIONS)==DIRECTIONS
            and tuple(source.PHASES)==PHASES==tuple(observer.PHASE_NAMES),'archive mapping or journal roles differ')
    selected = {'public_reference_case':dict(observer.PUBLIC_CASE)}
    prompt, answer = (selected['public_reference_case'][key].encode() for key in ('prompt','completed_response'))
    sizes = [32,177,48,48,33+len(prompt),26+len(answer),32]
    source.check_lengths(sizes,len(prompt),len(answer))
    bodies = [bytes((17*j+3*i)%256 for j in range(n)) for i,n in enumerate(sizes)]
    bodies[-1] = sha256(bodies[-2]).digest()
    frames = list(map(wire,bodies))
    directed = run_encoder(exe,frames)
    required = [{'phase':phase,'direction':direction,'forwarded_at_unix_second':100,
                 'wire_hex':frame.hex()} for phase,direction,frame in zip(PHASES,DIRECTIONS,frames,strict=True)]
    # Keep each test reply explicitly outside the authentic offer-verification scope.
    # No signed evidence is synthesized or claimed. A rejecting verifier stays fatal.
    for cut in (1,3,32,4096):
        client, relay = [Peer(data,cut) for data in streams(frames)]
        with patch.object(observer,'_unix_second',return_value=100):
            fields, phases = observer._forward_session(client,relay,observer.time.monotonic()+30)
        require(client.outgoing==frames[1::2] and relay.outgoing==frames[::2]
                and not client.recv(1) and not relay.recv(1), 'original collector lost a directed frame')
        require(all(fields[key]==body for key,body in zip(FIELDS,bodies,strict=True)),
                'collector saved different payloads')
    # The identity object in this fixture is a marker for the tested profile.
    # The signed release validator and real offer verifier have their own receipts.
    selected = dict(selected, signed_release_sha256='1'*64, client_policy_sha256='2'*64,
                    trusted_client={'sha256':'3'*64},service_profile='original')
    archive = {'format':session.FORMAT,'release':session.identity(selected),'relay':'localhost:22',
               'capture_verifier_sha256':'6'*64,'public_case':selected['public_reference_case'],
               'started_at':99,'offer_ready_at':100,'finished_at':101,'phases':phases,
               'answer':answer.decode(),**{field:body.hex() for field,body in zip(FIELDS,bodies,strict=True)}}

    def replay(obj):
        def verify(binary, policy, policy_sha, challenge, at, offer):
            require((policy_sha,challenge,at,offer)==(selected['client_policy_sha256'],bodies[0],100,bodies[1]),
                    'wrong argument to verifier')
            return {'test_only':'archive mapping after the verifier returns'}
        with patch.object(session.offer,'verify_public_offer',side_effect=verify):
            return session.check_offer(None,None,selected,gate.canonical(obj))['wire_frames']

    require(replay(archive)==required,'v2 replay changed phase, direction, time, header, or payload')
    with patch.object(session.offer,'verify_public_offer',side_effect=ValueError('fixture verifier rejected')):
        reject(lambda:session.check_offer(None,None,selected,gate.canonical(archive)),'fixture verifier rejected')
    legacy = {k:v for k,v in archive.items() if k not in FIELDS[2:5]}
    legacy['format'] = session.LEGACY_FORMAT
    require(replay(legacy) is None, 'legacy archive supplied unobserved bytes')
    mixed = dict(legacy, first_flight=archive['first_flight'])
    reject(lambda:replay(mixed), 'session archive format')
    reject(lambda:replay(dict(archive,request_ciphertext='')), 'request_ciphertext')
    reject(lambda:replay(dict(archive,receipt='00'*32)),'receipt differs')
    changed = dict(archive, first_flight=archive['second_flight'])
    other = replay(changed)
    require(other!=required and changed['first_flight']!=archive['first_flight']
            and {k:v for k,v in changed.items() if k not in FIELDS[2:5]} ==
                {k:v for k,v in archive.items() if k not in FIELDS[2:5]},
            'same-length missing field indistinguishable after v1 projection')
    return {'payload_lengths':sizes,'directed_streams':directed,'read_chunk_bounds':[1,3,32,4096],
            'production_collector_then_replay':True, 'real_offer_approval':False,
            'v1_reports_complete_word':False,'distinct_v2_share_v1_projection':True}
