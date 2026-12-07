"""Fresh chronological reports from two local, ordinary post-approval fixture clients."""
import array
from contextlib import ExitStack
import fcntl
import hashlib
import json
from pathlib import Path
import runpy
import socket
import sys
import termios
from types import SimpleNamespace

from scanner import Feed

BLOCKED = 'proof/blocked-client-continuations/evidence.json'
PAIRED = 'proof/two-client-access-observation/evidence.json'
STOP = 'proof/ideal-attestation/stopped_public_observer_evidence.json'
PINS = {BLOCKED:'c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6',
        PAIRED:'5f0262f9761784f5ad9ec22f9f9db1a4420315b6f0c183e148e1d9aec67a4680',
        STOP:'e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929'}
CPUS = ('max','cortex-a53')
CASES = ('after_header','after_receipt','eof_after_header')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()


def pinned(path, wanted):
    require(sha(path) == wanted,'different input '+str(path))


class Peer:
    """Every append follows the completed operation on this controller thread."""
    def __init__(self, resources, frames, slot, report):
        self.sock, self.proc, self.fd, self.log, _ = resources
        self.frames, self.slot, self.report = frames, slot, report

    def record(self, kind, data='', count=0):
        self.report.append([self.slot,kind,data,count])

    def take(self, size):
        data = bytearray()
        while len(data) < size:
            part = self.sock.recv(size-len(data))
            require(part,'early EOF during a peer read')
            data.extend(part)
        self.record('read',data.hex())
        return bytes(data)

    def give(self, data):
        self.sock.sendall(data)
        self.record('write',data.hex())

    def occupancy(self):
        count = array.array('i',[0])
        fcntl.ioctl(self.sock.fileno(),termios.FIONREAD,count,True)
        self.record('available',count=count[0])
        return count[0]

    def eof(self):
        require(self.sock.recv(1)==b'','unexpected data at peer EOF')
        self.record('eof')

    def shutdown(self):
        self.sock.shutdown(socket.SHUT_WR)
        self.record('halfclose')

    def start(self, partial):
        first, second, request, response, _ = self.frames
        require(self.take(len(first))==first,'different first flight')
        self.give(second)
        require(self.take(len(request))==request,'different request frame')
        self.give(response[:-1] if partial else response)

    def wait_exit(self):
        # Exit is a fixture synchronization barrier. It is not a public item.
        require(self.proc.wait(timeout=20)==0,'fixture abnormal exit')

    def pending(self, held):
        def unfinished():
            return held.pending_read(self.log.read_text(),self.fd,87,1)
        held.wait_until(unfinished,self.proc,'ordinary one-byte blocked receive')
        held.quiet(self.sock,self.proc)
        require(sum(held.counts(self.log.read_text(),'sendto',self.fd))==82,'wrong pending sender')


def acquire(cpu,case,work,qemu,guest,fixtures,held,exe):
    with ExitStack() as stack:
        feed=stack.enter_context(Feed(exe))
        clients=[]
        for i,(setup,frames) in enumerate(fixtures):
            resource=stack.enter_context(held.session(work,f'{cpu}-{case}-{i}',qemu,cpu,guest,setup))
            clients.append(Peer(resource,frames,i,feed))
        left,right=clients
        require(left.proc.pid!=right.proc.pid,'expected simultaneous guests')
        left.start(partial=True)
        left.pending(held)
        left.occupancy()
        right.start(partial=False)
        right.wait_exit()
        right.occupancy()
        # This choice is triggered by the length and contents of a receipt
        # header that the peer has actually received, or by the full wire.
        seen=bytearray()
        while len(seen)<36:
            seen.extend(right.take(1))
            if len(seen)==4:
                require(seen==b'\0\0\0\x20','unexpected returned receipt header')
                right.occupancy()
                left.pending(held)
                left.occupancy()
            visible = feed.last[4]
            require(visible==seen,'observer exposed different receipt bytes')
            guard = feed.last[6] if case=='after_receipt' else feed.last[5]
            if guard:
                if case=='eof_after_header':
                    left.shutdown()
                else:
                    left.give(left.frames[3][-1:])
                left.wait_exit()
                left.occupancy()
                if case!='eof_after_header':
                    data=b''.join(left.take(1) for _ in range(36))
                    require(data==left.frames[4],'different slot-zero receipt')
                left.eof()
        require(bytes(seen)==right.frames[4],'different slot-one receipt')
        right.eof()
        totals=[]
        for c in clients:
            trace=c.log.read_text()
            totals.append([sum(held.counts(trace,'sendto',c.fd)),sum(held.counts(trace,'recvfrom',c.fd))])
            c.proc.stdout.close()
    return {'rows':feed.rows,'acks':feed.acks,'guest_sent_received':totals}


def acquisition_inputs(root, args):
    docs={}
    for name,h in PINS.items():
        pinned(root/name,h)
        docs[name]=json.loads((root/name).read_bytes())
    blocked,paired=docs[BLOCKED],docs[PAIRED]
    require(blocked['parents_sha256'][PAIRED]==PINS[PAIRED],'different paired source')
    inputs={}
    for d in (blocked,paired):
        for n,h in d['inputs_sha256'].items():
            pinned(root/n,h)
            inputs[n]=h
    tools=blocked['native_tools_sha256']
    for k,pin in tools.items():
        pinned(getattr(args,k),pin)
    pinned(args.client,blocked['client_sha256'])
    for name in ('native-client-record-sites','model-decoder'):
        sys.path.insert(0,str(root/'proof'/name))
    import observe
    joined=SimpleNamespace(**runpy.run_path(str(root/'proof/two-client-access-observation/check.py')))
    ancestors=joined.pins(root)
    held=joined.load(root/'proof/paused-native-client/check.py','socket_prefix_held')
    held.checked_inputs(root,tools)
    reference=joined.load(root/joined.VECTORS,'socket_prefix_fixture')
    return docs,inputs,observe,held,joined,reference,ancestors[joined.ARCHIVE]


def capture(root,work,args,exe):
    docs,inputs,observe,held,joined,reference,archive=acquisition_inputs(root,args)
    guest,_=observe.build(args.client,work,args.clang,args.lld,root)
    pinned(guest,docs[BLOCKED]['runner_sha256'])
    profiles={}
    for cpu in CPUS:
        fixtures=[joined.synthetic_session(i,cpu,archive,reference,held) for i in range(2)]
        profiles[cpu]={case:acquire(cpu,case,work,args.qemu,guest,fixtures,held,exe) for case in CASES}
    return docs,inputs,profiles
