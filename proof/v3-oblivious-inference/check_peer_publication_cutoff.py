"""Resume the original coordinator after a complete native peer exchange and worker publication."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from check_worker_peer_publication import PeerPublication,Peer,Provider,OPEN_FIELDS,DIRECT_CLIENT,Image,require,execute,extract,enrolled_elf
from check_child_start import native_row, run_startup
from check_worker_altstack import install, GUARD, PAGE, LEAF
from check_peer_cutoff_table import validate
from check_recipient_slot_count import substitute
from check_notification_start import Notification,CALLBACK
from check_dispatcher_birth import DISPATCH_STACK
from check_dispatcher_parent import PARENT, dispatcher
from check_notification_release import Release, coordinator, grant, restore, save
from check_worker_clone import CLONE, run_pthread


class Cutoff(PeerPublication):
    expected_bit = None
    alter_datagram_flags = False

    def worker_parent(self, m, tid):
        require(tid == 31338 and m.get("rip") == CLONE, "different native first clone")
        self.creator = save(m)

    def second_parent(self, m, tid):
        require(tid == 31339 and m.get("rip") == CLONE, "different native notification clone")
        self.coordinator = save(m)

    def extend(self, m, image, readable, writable):
        opened, cleanup, publication, bit = super().extend(m, image, readable, writable)
        self.delivery = opened, cleanup, publication
        expected = int(self.admitted) if self.expected_bit is None else self.expected_bit
        require(expected in (0,1) and m.get("rip") == 0xa7317e and bit == expected, "different peer publication")
        slot = m.fixed(m.mem(m.get("r13") + 8, 8))
        response = [m.mem(slot + i) for i in range(8, 49)]
        restore(m, self.creator)
        grant(m, CLONE, 31338)
        suffix = []
        while m.get("rip") != PARENT:
            require(len(suffix) < 100, "unresolved first parent return")
            pc = m.get("rip")
            suffix.append(native_row(m, image.load(pc, 15, 5), pc, readable, writable))
        setup, _ = dispatcher(m, image, readable, writable)
        arg = m.get("rcx")
        closure = m.fixed(m.mem(arg + 8, 8))
        dispatch = m.fixed(m.mem(closure + 32, 8))
        observer = m.fixed(m.mem(closure + 40, 8))
        latch = m.fixed(m.mem(dispatch, 8))
        birth, events = run_pthread(m, image, readable, writable, True, second_stack=DISPATCH_STACK,
                                    on_clone=self.second_parent)
        require(events == [9,10,14,435] and m.fixed(m.mem(latch)) == 2,
                "different pending notification state")
        self.notification_state = save(m)
        restore(m, self.coordinator)
        grant(m, CLONE, 31339)
        checked = []
        def published(cur, _image, _vdso, _readable, _writable, observed):
            require(observed == slot, "coordinator took a different worker record")
            cur.equal(observed + 8, response, "worker record changed before cutoff")
            checked.append(observed)
        latched = coordinator(m, image, self.vdso, readable, writable, latch, dispatch, published, bit)
        require(checked == [slot] and m.fixed(m.mem(latch)) == bit and m.fixed(m.mem(observer, 4)) == 4,
                "unbound public endpoint or latched bit")
        restore(m,self.notification_state)
        tls=m.get("fs")
        raw, initial_events=run_startup(m,image,readable,writable,True,31339,GUARD,True,arena_hint=0x74000000)
        require(m.get("rdi")==DISPATCH_STACK and m.get("rsi")==DISPATCH_STACK+2*PAGE,
                "different notification thread guard")
        registered = [m.mem(LEAF+0x60+i) for i in range(80)]
        guard=install(m,image,readable,writable,tls,31339,0x89000000,CALLBACK)
        m.equal(LEAF+0x60,registered,"notification registration changed a surviving guard")
        require(m.get("rip")==CALLBACK and m.get("rdi")==closure and m.fixed(m.mem(LEAF+0x21a,2))==3
                and m.fixed(m.mem(0xeb8c40,8))==3 and m.fixed(m.mem(LEAF+24,8))==tls-56
                and [m.fixed(m.mem(LEAF+0xb0+off,8)) for off in (16,24,32)]==
                    [DISPATCH_STACK,DISPATCH_STACK+2*PAGE,31339], "different third guard registration")
        self.returned_mask=2
        await_rows, events, bounds=Notification.await_timer(self,m,image,readable,writable,[],initial_events,
                                                          tls,closure,dispatch,observer)
        require(events[-3:]==[203,204,0] and "timerwait" in bounds, "timer wait on wrong task")
        self.slot=bit
        if self.alter_datagram_flags:
            image=substitute(image,0xa7eee5,bytes.fromhex("b940400000"),bytes.fromhex("b900400000"))
        sent, events, _=Release.finish_timer(self,m,image,readable,writable,latch,latched)
        require(events==[44,3], "missing notification send and close")
        return bit, (suffix, setup, birth, latched, raw, guard, await_rows, sent)


def check(client, kernel, service, output=None):
    image = Image(client)
    require(sha256(image.data).hexdigest() == DIRECT_CLIENT, "different framed client")
    vdso = extract(enrolled_elf(kernel))
    baseline = None
    for admit in (False, True):
        peer = Peer(Provider(image), service, admit, False)
        keys = peer.send_key + peer.receive_key
        fields = OPEN_FIELDS + tuple((i,8,int.from_bytes(keys[i:i+8],"little")) for i in range(0,64,8))
        worker = Cutoff(vdso, admit, True, peer=peer)
        _, _, (bit, stages) = execute(image, vdso, 0, False, continuation=worker, session_fields=fields)
        require(baseline is None or baseline == stages, "different private coordinator schedule")
        baseline = stages
        print(admit, bit, [len(rows) for rows in stages], flush=True)
    negative = Cutoff(vdso,True,True,peer=Peer(Provider(image),service,True,False))
    negative.alter_datagram_flags = True
    try:
        execute(image, vdso, 0, False, continuation=negative, session_fields=fields)
    except ValueError as exc:
        require(str(exc) == "different observer datagram", f"unexpected datagram control result: {exc}")
    else:
        raise ValueError("altered datagram flags accepted")
    first, setup, birth, latch, startup, guard, wait, sent = baseline
    split, = [i+1 for i, row in enumerate(birth) if row[0] == CLONE]
    phases = dict(creator=first+setup+birth[:split], trampoline=birth[split:],
                  latch=latch, notification=startup+guard+wait+sent)
    pcs = {name:[row[0] for row in rows] for name,rows in phases.items()}
    validate(pcs)
    if output:
        output.write_text(json.dumps(pcs,separators=(",",":")))
    return phases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client","kernel","service"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--pcs",type=Path)
    args = parser.parse_args()
    check(args.client,args.kernel,args.service,args.pcs)
