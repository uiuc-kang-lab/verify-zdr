"""Compare the fixed workspace against the archived public TCP prefixes and counts."""
from hashlib import sha256
import subprocess

WIRES = {
    'A': bytes.fromhex('0000003078cd2dc645a4180b92721540c9f5f5b64f3fb870e63e5078b0bb4ad154ba97446562e775979a78f0c742808fd4942f2f'),
    'B': bytes.fromhex('000000306fc6e10362aaf7a2e09bdc1e3710a7cb0ab19b9ca77a29278778b5c2783ec458204b7af411a2255784683f5138392901'),
}

class Scenario:
    def __init__(self, capacity):
        self.capacity = capacity
        self.lines = []
        self.results = []
        self.committed = self.returned = 0

    def add(self, op, lane, arg=0, expected='ok', data=b'', output=None, apply_only=False):
        output = self.capacity if output is None else output
        literal = (arg.hex() or '-') if isinstance(arg,bytes) else str(arg)
        self.lines.append(f'{op} {lane} {literal} {output}' + (' apply' if apply_only else ''))
        steps = 0
        if expected == 'ok' and op == 'c':
            steps = len(arg)
            self.committed += steps
        if expected == 'data':
            steps = len(data)
            self.returned += steps
        self.results.append(f'{expected} {steps} {data.hex()}'.rstrip())

    def run(self, exe):
        result = subprocess.run([exe,str(self.capacity)],input='\n'.join(self.lines)+'\n',
                                text=True,capture_output=True,check=True,timeout=20)
        if [x.rstrip() for x in result.stdout.splitlines()] != self.results:
            raise ValueError('bounded reader disagreed on bytes, count, EOF or capacity')
        return len(self.lines)


def run(exe, tcp):
    records = tcp['observations']
    totals = {'cases': 0, 'notices': 0, 'committed_bytes': 0, 'read_bytes': 0}
    for label, wire in WIRES.items():
        assert sha256(wire).hexdigest() == records['identities'][label]['second']
    for cut in range(53):
        pair = records['half_closed_pairs'][str(cut)]
        case = Scenario(52)
        for label,lane in (('A',0),('B',2)):
            row = pair[label]
            initial = WIRES[label][:row['prequeued']]
            assert sha256(initial).hexdigest() == row['peek_sha256']
            if initial:
                case.add('c',lane,initial)
            case.add('s',lane)
        # Interleave the two archived per-connection words without assuming a
        # joint Linux syscall order for the original independent captures.
        progress = dict(A=0,B=0)
        for step in range(max(len(pair[k]['recvfrom']) for k in ('A','B'))):
            for label,lane in (('B',2),('A',0)):
                if step >= len(pair[label]['recvfrom']):
                    continue
                demand,count = pair[label]['recvfrom'][step]
                case.add('i',lane,demand)
                if count:
                    start = progress[label]
                    case.add('r',lane,count,'data',WIRES[label][start:start+count])
                    progress[label] += count
                else:
                    case.add('e',lane)
        assert progress == {k:pair[k]['final_bytes'] for k in ('A','B')}
        totals['cases'] += 1
        totals['notices'] += case.run(exe)
        totals['committed_bytes'] += case.committed
        totals['read_bytes'] += case.returned
    # Four lanes share a scratch result, reuse seven cells each and keep cycling
    # past capacity. A failed commit or short destination must preserve the lane.
    small = Scenario(7)
    unread = [b'' for _ in range(4)]
    for step in range(100):
        lane = (3*step)%4
        n = 7-len(unread[lane])
        value = bytes((step+31*i)%256 for i in range(n))
        small.add('c',lane,value)
        unread[lane] += value
        small.add('c',lane,b'!',expected='full',apply_only=True)
        small.add('i',lane,9)
        k = 1 + step%7
        small.add('r',lane,k,'short',output=k-1,apply_only=True)
        small.add('r',lane,k,'data',unread[lane][:k])
        unread[lane] = unread[lane][k:]
    small.add('e',0,expected='invalid',apply_only=True)
    return {'tcp_archive': totals,
            'four_lane_stress': {'capacity_per_lane': 7, 'notices': small.run(exe),
                                'committed': small.committed, 'returned': small.returned,
                                'byte_steps': small.committed+small.returned,
                                'final_unread':sum(map(len,unread))}}
