#!/usr/bin/env python3
"""Exercise the Linux collector's archival rejection on the pinned ARM64 client."""
import argparse
import contextlib
import hashlib
import inspect
import json
import os
from pathlib import Path
import socket
import stat
import subprocess
import sys
import tempfile
import threading
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'tee/release'),str(ROOT/'proof/offer-wire')]
import check_offer_prefix_observation as historical
import observe_client_session as observer
import qualify_client_session as wrapper

ARCHIVED_HELPER='29e81220fbdd0b7b8863e98522dd40acd4399c6bb92513b35e6c0d3ce68e0419'
PARENT=ROOT/'proof/offer-wire/offer_prefix_observation_evidence.json'
PARENT_SHA='c9d2b3f8fc7bc328d1faca0183dacdca0fc8f00b6bf0cbb5957e33f03e53dfa5'
SNAPSHOT_PROBE=b'#!/bin/sh\n: > "$0.invoked"\nexit 91\n'
CLOSED='connection closed before completing the public client session'

def require(condition,message):
    if not condition:raise ValueError(message)

def fixture_policy():
    # The JSON constructed by the pinned original paired public-socket case.
    fields=[hashlib.sha256(bytes([i])).hexdigest() for i in range(3)]
    return json.dumps(dict(manifest=dict(version=1,executable_sha256=fields[0],model_sha256=fields[1],
                                         tokenizer_sha256=fields[2],model_bytes=1192099840),
                           **{'pcr'+str(i):(bytes([i+1])*48).hex() for i in range(3)})).encode()

class PublicPeer:
    """Forward the actual collector's socket operations and tally only wire data."""
    def __init__(self,peer,owner):
        self.peer=peer
        self.owner=owner
    def __enter__(self):return self
    def __exit__(self,*_args):self.peer.close()
    def settimeout(self,value):self.peer.settimeout(value)
    def sendall(self,body):
        self.peer.sendall(body)
        self.owner.to_client.extend(body)
    def recv(self,n):
        part=self.peer.recv(n)
        self.owner.from_client.extend(part)
        if not part:
            # Observe exit after the real socket EOF, before ordinary final
            # cleanup races with QEMU finishing the guest's exit(1).
            self.owner.eof=True
            self.owner.exit=self.owner.child.wait(timeout=10)
        return part

class QemuLaunch:
    """Test-only adapter for this one fixed trusted command and its public socket."""
    def __init__(self,qemu,client,policy,selected,helper_sha):
        self.qemu=qemu
        self.original=client
        self.policy_source=policy
        self.selected=selected
        self.helper_sha=helper_sha
        self.child=None
        self.policy_snapshot=None
        self.eof=False
        self.exit=None
        self.pid_bound=0
        self.to_client=bytearray()
        self.from_client=bytearray()
    def __getattr__(self,name):return getattr(subprocess,name)
    def Popen(self,argv,**kwargs):
        image,policy,address,limit=argv
        require(self.child is None and image!=self.original and not image.samefile(self.original),'client snapshot not distinct')
        require(image.name=='nitro-client' and stat.S_IMODE(image.stat().st_mode)==0o500,'invalid private client snapshot')
        require(stat.S_IMODE(image.parent.stat().st_mode)==0o700,'invalid private client directory')
        require(wrapper.gate.record(image)==self.selected['trusted_client'],'selected client snapshot differs')
        require(policy==self.policy_snapshot and address.startswith('127.0.0.1:') and limit=='8','collector child argv differs')
        self.child=subprocess.Popen([self.qemu,*argv],**kwargs)
        return self.child
    @contextlib.contextmanager
    def snapshot(self,original,args,kw):
        with original(*args,**kw) as values:
            binary,policy,digest=values
            require(not policy.samefile(self.policy_source) and policy.read_bytes()==self.policy_source.read_bytes(),
                    'policy snapshot differs from historical public input')
            require(not binary.samefile(args[2]) and historical.sha(binary)==digest==self.helper_sha,'helper snapshot differs')
            require(stat.S_IMODE(binary.parent.stat().st_mode)==0o700 and stat.S_IMODE(binary.stat().st_mode)==0o500,
                    'invalid private verifier directory or file')
            self.policy_snapshot=policy
            try:yield values
            finally:require(not binary.with_name(binary.name+'.invoked').exists(),'snapshot helper executed')

def exact(sock,n):
    data=bytearray()
    while len(data)<n:
        part=sock.recv(n-len(data))
        if not part:raise ValueError('missing public challenge')
        data.extend(part)
    return bytes(data)

def one(client,qemu,archived_helper,frame):
    with tempfile.TemporaryDirectory(prefix='zdr-archived-client-fixture-') as tmp, socket.socket() as listener:
        folder=Path(tmp);policy=folder/'client-policy.json';out=folder/'observed-session.json'
        policy.write_bytes(fixture_policy())
        if archived_helper is None:
            helper=folder/'snapshot-only-helper'
            helper.write_bytes(SNAPSHOT_PROBE)
            helper.chmod(0o500)
            helper_sha=historical.digest(SNAPSHOT_PROBE)
        else:
            helper=archived_helper
            helper_sha=ARCHIVED_HELPER
        selected={'public_reference_case':dict(observer.PUBLIC_CASE),'client_policy_sha256':historical.sha(policy),
                  'trusted_client':wrapper.gate.record(client)}
        launch=QemuLaunch(qemu,client,policy,selected,helper_sha)
        listener.bind(('127.0.0.1',0));listener.listen(1);listener.settimeout(15)
        addr=f'127.0.0.1:{listener.getsockname()[1]}';relayed={};errors=[]
        def serve():
            try:
                with listener.accept()[0] as sock:
                    sock.settimeout(15)
                    require(exact(sock,4)==(32).to_bytes(4,'big'),'client challenge length differs')
                    relayed['challenge']=exact(sock,32)
                    sock.sendall(frame)
                    require(sock.recv(1)==b'','unexpected public flight after historical offer')
            except Exception as error:errors.append(error)
        thread=threading.Thread(target=serve);thread.start()
        original_snapshot=wrapper.offer.verifier_snapshot
        accept=observer._accept_child
        check_pid=observer._require_child_peer
        def verified_peer(peer,child):
            require(child is launch.child and child.poll() is None,'PID association used another process')
            check_pid(peer,child)
            launch.pid_bound+=1
        def stage_peer(listener,child,deadline):
            return PublicPeer(accept(listener,child,deadline),launch)
        def forbidden(*_args,**_kwargs):raise AssertionError('post-approval processing attempted on rejection')
        try:
            with (patch.object(observer,'subprocess',launch),
                  patch.object(observer,'_accept_child',stage_peer),
                  patch.object(observer,'_require_child_peer',verified_peer),
                  patch.object(wrapper.offer,'verifier_snapshot',lambda *a,**kw:launch.snapshot(original_snapshot,a,kw)),
                  patch.object(wrapper.offer,'verify_public_offer',side_effect=forbidden) as verify,
                  patch.object(wrapper.offer,'publish_new',side_effect=forbidden) as publish):
                try:wrapper.capture(folder,selected,client,helper,addr,out,20,expected_verifier_sha256=helper_sha)
                except ValueError as error:require(str(error)==CLOSED,'unexpected collector outcome: '+str(error))
                else:raise ValueError('historical client unexpectedly yielded a successful archive')
                require(verify.call_count==0 and publish.call_count==0,'unexpected verifier or publisher call')
        finally:thread.join(17)
        require(not thread.is_alive(),'local relay did not finish')
        if errors:raise errors[0]
        require(launch.pid_bound==1 and launch.eof and launch.exit==1,'selected guest peer or exit was not observed')
        require(launch.to_client==frame,'collector did not deliver the archived frame unchanged')
        challenge=relayed['challenge']
        require(launch.from_client==(32).to_bytes(4,'big')+challenge,
                'selected client emitted bytes beyond its challenge before EOF')
        require(not os.path.lexists(out),'unexpected session file')
        return challenge,{'child_socket_inode_verified':True,'client_challenge_body_bytes':len(challenge),
                          'guest_to_observer_bytes':len(launch.from_client),'observer_to_guest_bytes':len(launch.to_client),
                          'first_noise_bytes_before_eof':0,'client_exit_status':launch.exit,
                          'verified_distinct_private_client_policy_helper_snapshots':True,
                          'offer_verifier_calls':0,'archive_publish_calls':0,'archive_exists':False}

def verify(client,qemu,archived_helper=None):
    historical.check(PARENT,PARENT_SHA)
    archive,frame=historical.archive();shared=archive['shared_result'];paired=shared['paired_socket_run']
    historical.check(qemu,archive['tools_sha256']['qemu'])
    historical.check(client,shared['client_sha256'])
    if archived_helper is not None:historical.check(archived_helper,ARCHIVED_HELPER)
    runs=[one(client,qemu,archived_helper,frame) for _ in range(2)]
    require(runs[0][0]!=runs[1][0],'two actual guest challenges coincided')
    paths=[Path(__file__).resolve(),Path(historical.__file__),Path(observer.__file__),Path(wrapper.__file__),
           Path(wrapper.offer.__file__),Path(wrapper.gate.__file__),
           ROOT/'proof/client-session-frames/session_frames.py']
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PARENT_SHA,
            str(historical.ARCHIVE.relative_to(ROOT)):historical.PIN},'inputs_sha256':{str(p.relative_to(ROOT)):historical.sha(p) for p in paths},
            'source_functions_sha256':{'tee/release/validate_application_release.py::copy_trusted_client':
                historical.digest(inspect.getsource(wrapper.release.copy_trusted_client).encode())},
            'archival_public_input':{'document_sha256':paired['document_sha256'],'frame_sha256':paired['frame_sha256'],
                                     'fixture_policy_sha256':historical.digest(fixture_policy())},
            'client_sha256':historical.sha(client),'qemu_sha256':historical.sha(qemu),'snapshot_helper_sha256':historical.digest(SNAPSHOT_PROBE) if archived_helper is None else ARCHIVED_HELPER,
            'snapshot_helper_scope':'rejection-only deterministic probe' if archived_helper is None else 'pinned archival helper',
            'runs':[r[1] for r in runs],'two_distinct_guest_generated_challenges':True,
            'scope':'Historical offline honest-offer rejection. Test-supplied selection, loopback archival responder and QEMU guest launch.'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['client','qemu']:parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--archived-helper',type=Path,help='optional repeat with the previously recorded verifier snapshot')
    args=parser.parse_args()
    helper=args.archived_helper.resolve(strict=True) if args.archived_helper is not None else None
    print(json.dumps(verify(args.client.resolve(strict=True),args.qemu.resolve(strict=True),helper),sort_keys=True,indent=2))
