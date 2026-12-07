"""FIPS 197 AES-256 words and columns, parameterized over byte expressions."""
from functools import reduce
from operator import xor


def double(x):
    return ((x << 1) & 255) ^ (0x1b if x & 0x80 else 0)


class Bytes:
    """XOR normal forms over symbolic bytes; nonlinear substitutions are interned by input."""
    def __init__(self):
        self.atoms = {}

    def variable(self, label):
        return self.atom(("input", label))

    def atom(self, label):
        n = self.atoms.setdefault(label, len(self.atoms))
        return 0, frozenset([n])

    @staticmethod
    def literal(byte):
        return byte, frozenset()

    @staticmethod
    def add(*terms):
        return reduce(xor, (t[0] for t in terms), 0), reduce(xor, (t[1] for t in terms), frozenset())

    def sub(self, term):
        return self.atom(("substitute", term))

    def times2(self, term):
        result = [self.literal(double(term[0]))]
        result.extend(self.atom(("double", k)) for k in sorted(term[1]))
        return self.add(*result)


def schedule(a, key):
    words = [key[i:i+4] for i in range(0, 32, 4)]
    rc = 1
    for i in range(8, 60):
        t = words[-1]
        if i % 8 == 0:
            t = [a.sub(b) for b in (t[1:] + t[:1])]
            t[0] = a.add(t[0], a.literal(rc))
            rc = double(rc)
        elif i % 8 == 4:
            t = [a.sub(b) for b in t]
        words.append([a.add(x, y) for x, y in zip(words[i-8], t)])
    return sum(words, [])


def encrypt(a, keys, block):
    state = [a.add(x, y) for x, y in zip(block, keys[:16])]
    for round_number in range(1, 15):
        state = [a.sub(state[row + 4*((column+row) % 4)]) for column in range(4) for row in range(4)]
        if round_number != 14:
            mixed = []
            for i in range(0, 16, 4):
                col = state[i:i+4]
                for j in range(4):
                    x, y, z, w = col[j:] + col[:j]
                    mixed.append(a.add(a.times2(x), a.times2(y), y, z, w))
            state = mixed
        state = [a.add(x, y) for x, y in zip(state, keys[16*round_number:16*(round_number+1)])]
    return state
