"""Offline replay of the two directional streams in the public paired-ARM fixtures."""
import hashlib
import hmac
import json
from pathlib import Path

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DECODER = 'proof/model-decoder/'
SHORT = DECODER + 'interleaved_peers_evidence.json'
MODEL = DECODER + 'interleaved_model_answers_evidence.json'
SNOW = 'proof/noise-packets/native_relay_evidence.json'
LINUX = 'assurance/evidence/encrypted-model-linux-2026-11-28.json'
GENERATOR = DECODER + 'check_interleaved_peers.py'
NOISE_REFERENCE = DECODER + 'responder_owner_vectors.py'
LINUX_TEST = 'tee/nitro/tests/session.rs'
PINS = {
    SHORT: 'bd3bcfa58498555e42142486cb7e2497e43fd9e7c13046f4009e5b6bfaeccbe6',
    MODEL: '8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf',
    SNOW: 'be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee',
    LINUX: 'b3a8522e46e81f7f3e98b26be130cbe0905061cbea3d3db2dc7f96bc915f31c2',
}
PHASES = ('first', 'second', 'request', 'response', 'receipt')
TO_SERVICE = ('first', 'request', 'receipt')
SERVICES = ('original', 'framed')
PROMPT = b'What is 2 + 2?'
ANSWER = b'2 + 2 = 4.'
ZERO_NONCE = bytes(12)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def hash_bytes(data):
    return hashlib.sha256(data).digest()


def load(name, digest):
    contents = (ROOT / name).read_bytes()
    require(sha(contents) == digest, 'different fixture ' + name)
    return json.loads(contents)


def pack(payload):
    return len(payload).to_bytes(4, 'big') + payload


def parse(wire, count):
    """Parse exactly count complete big-endian u32 frames ending at EOF."""
    offset = 0
    data = []
    for _ in range(count):
        require(offset + 4 <= len(wire), 'incomplete frame header')
        size = int.from_bytes(wire[offset:offset+4], 'big')
        offset += 4
        require(offset + size <= len(wire), 'incomplete frame payload')
        data.append(wire[offset:offset+size])
        offset += size
    require(offset == len(wire), 'trailing frame bytes')
    return data


def split_key(chaining, material):
    prk = hmac.digest(chaining, material, 'sha256')
    first = hmac.digest(prk, b'\x01', 'sha256')
    return first, hmac.digest(prk, first + b'\x02', 'sha256')


def flight(chaining, history, sender, receiver_public):
    public = sender.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    mixed = hash_bytes(history + public)
    following, key = split_key(chaining, sender.exchange(receiver_public))
    tag = ChaCha20Poly1305(key).encrypt(ZERO_NONCE, b'', mixed)
    return following, hash_bytes(mixed + tag), public + tag


def public_fixture(case, index):
    """Derive only this archive's published test vector, independently of relay bytes."""
    def seed(role):
        return hash_bytes(f'native paired session {case}/{index}/{role}'.encode())
    static, initiator, responder = (X25519PrivateKey.from_private_bytes(seed(role))
                                    for role in ('static', 'client', 'server'))
    name = b'Noise_NK_25519_ChaChaPoly_SHA256'
    public = static.public_key()
    history = hash_bytes(hash_bytes(name + seed('binding')) + public.public_bytes(Encoding.Raw, PublicFormat.Raw))
    chaining, history, first = flight(name, history, initiator, public)
    chaining, _, second = flight(chaining, history, responder, initiator.public_key())
    request_key, response_key = split_key(chaining, b'')
    good_prompt = index == 0 or case == 'model-answer'
    status = 0 if case == 'model-answer' else 2 if good_prompt else 1
    request = b'\x01' + bytes(8) + b'ZNR1' + (8).to_bytes(4, 'big') + (PROMPT if good_prompt else b'\xff')
    response = b'\x02' + bytes(8) + bytes([status]) + (ANSWER if status == 0 else b'')
    return first, second, request_key, response_key, request, response


def read_relay(schedule, case, snow):
    phases = PHASES[:-1] if case == 'cross-response' else PHASES
    records = schedule['relay']
    expected_digest = sha(json.dumps(records, sort_keys=True, separators=(',', ':')).encode())
    require(expected_digest == snow['relay_sha256'], 'Snow replay selected a different relay schedule')
    frames = {service:{} for service in SERVICES}
    writes = {service:{} for service in SERVICES}
    cursor = 0
    n_writes = total = 0
    for phase in phases:
        for service in SERVICES:
            row = records[cursor]
            cursor += 1
            require(set(row) == {'phase', 'read', 'frame'} and row['phase'] == phase
                    and row['read'] == service, 'relay emission phase or owner')
            wire = bytes.fromhex(row['frame'])
            parse(wire, 1)
            require(sha(wire) == schedule['peers'][service]['frame_sha256'][phase], 'endpoint emitted frame hash')
            frames[service][phase] = wire
        order = SERVICES[::-1] if phase in TO_SERVICE else SERVICES
        for destination in order:
            row = records[cursor]
            cursor += 1
            other = SERVICES[1 - SERVICES.index(destination)]
            origin = other if case == 'cross-' + phase else destination
            require(set(row) == {'phase', 'from', 'deliver_to', 'write_sizes'} and
                    (row['phase'], row['from'], row['deliver_to']) == (phase, origin, destination),
                    'relay delivered from a different recorded stream')
            wire = frames[origin][phase]
            sizes = row['write_sizes']
            require(all(type(n) is int and 0 < n <= 3 for n in sizes) and sum(sizes) == len(wire),
                    'incomplete relay writes for framed input')
            chunks = []
            offset = 0
            for n in sizes:
                chunks.append(wire[offset:offset+n])
                offset += n
            writes[destination][phase] = b''.join(chunks)
            total += offset
            n_writes += len(chunks)
    suffix = records[cursor:]
    expected_eof = [{'eof_to_service': p} for p in SERVICES] if case == 'cross-response' else []
    require(suffix == expected_eof and len(records) == snow['relay_events'], 'unexpected end of recorded relay')
    require(total == snow['bytes_delivered'] and n_writes == snow['relay_writes'], 'archived relay accounting')
    return frames, writes, n_writes, total


def joint_streams(frames, writes, peer, case):
    """Reconcile the directed relay bytes with the actual endpoint byte-count record."""
    result = {}
    for name, roles, sender, recipient in (
        ('to_service', TO_SERVICE, 'client', 'service'), ('to_client', ('second','response'), 'service', 'client')
    ):
        phases = [phase for phase in roles if phase in frames]
        outbound = b''.join(frames[phase] for phase in phases)
        inbound = b''.join(writes[phase] for phase in phases)
        expect_match = ((name != 'to_client' or case != 'cross-response') and
                        (name != 'to_service' or case != 'cross-receipt'))
        require((outbound == inbound) == expect_match, 'unexpected directional stream correspondence')
        require(len(outbound) == peer[sender + '_socket_bytes']['sendto'] and
                len(inbound) == peer[recipient + '_socket_bytes']['recvfrom'], 'endpoint directional count')
        payloads = parse(outbound, len(phases))
        received = parse(inbound, len(phases))
        require([pack(v) for v in received] == [writes[p] for p in phases], 'receive frame boundary')
        require([pack(v) for v in payloads] == [frames[p] for p in phases], 'send frame boundary')
        # The first/second flights are actual nonempty preceding bytes on these
        # archived streams. Compare the application suffix after each local cursor.
        a = len(frames[phases[0]])
        b = len(writes[phases[0]])
        require(a > 0 and b > 0 and (outbound[a:] == inbound[b:]) == expect_match,
                'duplex application suffix differs after its flight prefix')
        result[name] = {'phases':phases, 'payload_bytes':[len(v) for v in payloads],
                        'sender_bytes':len(outbound), 'recipient_bytes':len(inbound),
                        'sent_sha256':sha(outbound), 'delivered_sha256':sha(inbound),
                        'actual_prior_flight_bytes':[a,b], 'application_suffix_equal':expect_match}
    return result


def peer_check(case, index, frames, writes, peer, snow):
    first, second, req_key, resp_key, expected_request, expected_response = public_fixture(case,index)
    def body(store,phase):
        [packet] = parse(store[phase],1)
        return packet
    require(body(writes,'first') == first and body(writes,'second') == second, 'fixture handshake bytes')
    request = ChaCha20Poly1305(req_key).decrypt(ZERO_NONCE,body(writes,'request'),b'')
    own_cipher = body(frames,'response')
    require(request == expected_request, 'service request record or body')
    cipher = ChaCha20Poly1305(resp_key)
    require(cipher.decrypt(ZERO_NONCE,own_cipher,b'') == expected_response, 'emitted response record')
    try:
        received = cipher.decrypt(ZERO_NONCE,body(writes,'response'),b'')
    except InvalidTag:
        received = None
    if received is None:
        require(case == 'cross-response' and peer['client_authentication_error'] and
                peer['client_private_status'] is None and peer['private_response_hex'] is None and
                peer['service_verdict'] == '03' and 'receipt' not in frames,
                'crossed response endpoint decision')
    else:
        require(case != 'cross-response' and not peer['client_authentication_error'] and
                expected_response == received == bytes.fromhex(peer['private_response_hex']) and
                peer['client_private_status'] == received[9], 'client record projection')
        require(body(frames,'receipt') == hash_bytes(body(writes,'response')), 'client receipt payload')
        matched = body(writes,'receipt') == hash_bytes(own_cipher)
        require(matched == (case != 'cross-receipt') and peer['service_verdict'] == ('ff' if matched else '04'),
                'worker receipt verdict')
    require(all(snow[k] == peer[k] for k in ('client_authentication_error','private_response_hex',
                                              'client_private_status','service_verdict')), 'independent Snow endpoint result')
    streams = joint_streams(frames,writes,peer,case)
    return {'streams':streams,'request_record_length':len(request),'worker_response_record_length':len(expected_response),
            'client_status':peer['client_private_status'],'service_verdict_hex':peer['service_verdict'],
            'client_completed_body':received[10:].decode() if received is not None and received[9] == 0 else None}


def controls(frames):
    """Only local copies of already published bytes are supplied to these controls."""
    to_server = b''.join(frames[p] for p in TO_SERVICE)
    to_client = frames['second'] + frames['response']
    def matches(left, left_offset, right, right_offset, n):
        a = parse(left[left_offset:],n)
        b = parse(right[right_offset:],n)
        require(a == b, 'different directional frame bytes')
    prefixes = (b'old-client', b'earlier independent service journal')
    a,b = prefixes
    matches(a + to_server,len(a),b + to_server,len(b),3)
    matches(b + to_client,len(b),a + to_client,len(a),2)
    changed = bytes([to_client[-1] ^ 1])
    cases = (('reverse directed stream',lambda:matches(to_server,0,to_client,0,3),'incomplete frame header'),
             ('swap equal-length handshake directions',
              lambda:matches(to_client,0,frames['first']+frames['response'],0,2),'different directional frame bytes'),
             ('mutate equal-length response',lambda:matches(to_client,0,to_client[:-1]+changed,0,2),'different directional frame bytes'),
             ('truncate receipt body',lambda:parse(to_server[:-1],3),'incomplete frame payload'),
             ('truncate response header',lambda:parse(frames['second']+frames['response'][:3],2),'incomplete frame header'),
             ('append trailing byte',lambda:parse(to_client+b'\x00',2),'trailing frame bytes'))
    rejected=[]
    for label,action,reason in cases:
        try:
            action()
        except ValueError as err:
            require(str(err)==reason,'unexpected stream control result')
        else:
            raise ValueError('accepted control '+label)
        rejected.append(label)
    return {'rejected':rejected,'synthetic_prior_offsets':[len(a),len(b)],
            'successful_unequal_prior_offset_comparisons':2}


def linux_summary(data):
    run = data['pinned_executable_run']
    log = ('\n'+'\n'.join(run['runtime_lines'])+'\n\n').encode()
    require(data['pinned_executable_run']['exit_code']==0 and data['cargo_release_case']['exit_code']==0 and
            len(log)==run['log']['bytes'] and sha(log)==run['log']['sha256'] and
            data['test_source']==LINUX_TEST and data['target']=='x86_64-unknown-linux-gnu' and
            data['attestation']=='In-process Authority fixture' and not data['nitro_hardware_run'] and
            not data['deployment_qualified'] and data['prompt'].encode()==PROMPT and
            data['completed_response'].encode()==ANSWER and data['token_limit']==8 and
            data['cancelled_response_body_bytes']==0,'different independent Linux model test')
    return {'target':data['target'],'authority':data['attestation'],'transport':data['transport'],
            'log_sha256':sha(log),'verified_log_bytes':len(log),'completed_answer':data['completed_response'],
            'cancelled_body_bytes':data['cancelled_response_body_bytes'],'archived_wire_frames':False}


def replay():
    docs={name:load(name,h) for name,h in PINS.items()}
    snow=docs[SNOW]
    images=snow['native_image_sha256']
    dependencies=dict(PINS)
    for report in (docs[SHORT],docs[MODEL]):
        for name in (GENERATOR,NOISE_REFERENCE):
            expected=report['input_sha256'][name]
            require(sha((ROOT/name).read_bytes())==expected, 'changed deterministic fixture source '+name)
            dependencies[name]=expected
    linux=docs[LINUX]
    dependencies[LINUX_TEST]=linux['test_source_sha256']
    require(sha((ROOT/LINUX_TEST).read_bytes())==dependencies[LINUX_TEST] and
            linux['packed_weights']['sha256']==images['model_sha256'],'independent source or model identity')
    results={}
    all_frames=n_writes=byte_count=0
    negative=None
    for filename,cpus,cases in ((SHORT,('max','cortex-a53'),('honest','cross-response','cross-receipt')),
                                (MODEL,('max',),('model-answer',))):
        archive=docs[filename]
        require(snow['input_sha256'][filename]==PINS[filename] and all(archive[k]==v for k,v in images.items()),
                'archive and Snow replay disagree on selected native artifacts')
        require(set(archive['schedules'])==set(cpus),'CPU coverage differs')
        for cpu in cpus:
            require(set(archive['schedules'][cpu])==set(cases),'schedule coverage differs')
            for case in cases:
                schedule = archive['schedules'][cpu][case]
                corresponding = snow['schedules'][cpu][case]
                frame,writes,n,total=read_relay(schedule,case,corresponding)
                result={}
                for i,p in enumerate(SERVICES):
                    result[p]=peer_check(case,i,frame[p],writes[p],schedule['peers'][p],corresponding['peers'][p])
                    all_frames += len(frame[p])
                results[cpu+'/'+case]=result
                n_writes+=n
                byte_count+=total
                if case=='model-answer':
                    negative=controls(frame['original'])
    require((len(results),all_frames,n_writes,byte_count)==(7,66,986,2892) and negative is not None,
            'incomplete archived population')
    return {'schema':1,'inputs_sha256':dependencies,'native_image_sha256':images,'schedules':results,
            'paired_native_totals':{'schedules':len(results),'connections':2*len(results),
                                    'frames':all_frames,'relay_writes':n_writes,'relay_bytes':byte_count},
            'public_fixture_controls':negative,'independent_linux_test':linux_summary(linux),
            'same_session_challenge_and_offer_in_arm_archive':False,'new_native_executions':0,
            'scope':'The ARM archive begins at approved handshake inputs with published test seeds. '
                    'Relay output is reconstructed from its recorded source frames and successful chunk sizes. '
                    'Endpoint evidence records socket totals and decisions. Native I/O boundaries, transfer timing, '
                    'a Nitro issuer and deployment correspondence require separate evidence.'}


if __name__ == '__main__':
    print(json.dumps(replay(),indent=2,sort_keys=True))
