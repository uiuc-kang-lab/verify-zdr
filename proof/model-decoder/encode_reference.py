"""Independent table evaluator for finite native tokenizer qualification vectors."""

import bisect
import struct

from check_decoder import ROOT


class Reference:
    def __init__(self):
        directory = ROOT / "models/tokenizer"

        def rows(name, n):
            return struct.iter_unpack(
                "<" + "I" * n, (directory / (name + ".bin")).read_bytes()
            )

        self.decomp = {c: r[:n] for c, n, *r in rows("decompositions", 6)}
        self.composed = {(a, b): c for a, b, c in rows("compositions", 3)}
        self.classes = dict(rows("combining", 2))
        self.ranges = {
            name: list(rows(name, 2)) for name in ("letters", "spaces", "numbers")
        }
        self.byte = [i for (i,) in rows("byte_tokens", 1)]
        self.merges = {(a, b): (rank, tok) for a, b, rank, tok in rows("merges", 4)}
        offsets = [i for (i,) in rows("offsets", 1)]
        raw = (directory / "bytes.bin").read_bytes()
        self.added = {
            raw[offsets[i] : offsets[i + 1]].decode("ascii"): i
            for i in range(151643, 151669)
        }

    def normalize(self, text, sc, nc):
        vals = []
        for cp in map(ord, text):
            if 0xAC00 <= cp < 0xD7A4:
                d = cp - 0xAC00
                part = [0x1100 + d // 588, 0x1161 + d % 588 // 28] + (
                    [0x11A7 + d % 28] if d % 28 else []
                )
            else:
                part = self.decomp.get(cp, [cp])
            vals.extend(part)
        if len(vals) > sc:
            return 0, None

        def getclass(c):
            return self.classes.get(c, 0)

        # Independently stable-sort each run of non-starters.
        ordered = []
        run = []
        for cp in vals:
            if getclass(cp):
                run.append(cp)
            else:
                ordered.extend(sorted(run, key=getclass))
                run = []
                ordered.append(cp)
        ordered.extend(sorted(run, key=getclass))
        out = []
        starter = None
        prev = 0
        for cp in ordered:
            cc = getclass(cp)
            if starter is not None and (prev == 0 or prev < cc):
                left = out[starter]
                v = self.composed.get((left, cp))
                if 0x1100 <= left <= 0x1112 and 0x1161 <= cp <= 0x1175:
                    v = 0xAC00 + (left - 0x1100) * 588 + (cp - 0x1161) * 28
                elif (
                    0xAC00 <= left < 0xD7A4
                    and (left - 0xAC00) % 28 == 0
                    and 0x11A8 <= cp <= 0x11C2
                ):
                    v = left + cp - 0x11A7
                if v is not None:
                    out[starter] = v
                    continue
            if cc == 0:
                starter = len(out)
            prev = cc
            out.append(cp)
        norm = "".join(map(chr, out))
        return (None, norm) if len(norm.encode()) <= nc else (1, None)

    def piece(self, s):
        if not s:
            return 0

        def inside(name, c):
            x = ord(c)
            rows = self.ranges[name]
            k = bisect.bisect_right(rows, (x, 0x110000))
            return bool(k and x <= rows[k - 1][1])

        def letters(c):
            return inside("letters", c)

        def num(c):
            return inside("numbers", c)

        def space(c):
            return inside("spaces", c)

        def scan(at, f):
            while at < len(s) and f(s[at]):
                at += 1
            return at

        if s[0] == "'" and len(s) >= 2:
            if s[1] in "sStTmMdDſ":
                return 2
            if s[1:3].isascii() and s[1:3].lower() in ("re", "ve", "ll"):
                return 3
        i = int(s[0] not in "\r\n" and not letters(s[0]) and not num(s[0]))
        j = scan(i, letters)
        if j > i:
            return j
        if num(s[0]):
            return 1
        i = int(s[0] == " ")
        j = scan(i, lambda c: not (space(c) or letters(c) or num(c)))
        if j > i:
            return scan(j, lambda c: c in "\r\n")
        i = scan(0, space)
        newline = max(s[:i].rfind("\r"), s[:i].rfind("\n"))
        return newline + 1 if newline >= 0 else max(1, i - int(1 < i < len(s)))

    def encode(self, s, sc, oc):
        out = []
        while s:
            added = next((key for key in self.added if s.startswith(key)), None)
            if added:
                if len(out) == oc:
                    return 2, []
                out.append(self.added[added])
                s = s[len(added) :]
                continue
            end = min(
                (n for key in self.added if (n := s.find(key, 1)) != -1), default=len(s)
            )
            part, s = s[:end], s[end:]
            while part:
                i = self.piece(part)
                raw = part[:i].encode()
                part = part[i:]
                if len(raw) > sc:
                    return 0, []
                ids = [self.byte[b] for b in raw]
                while True:
                    best = min(
                        (
                            (self.merges[(a, b)][0], j, self.merges[(a, b)][1])
                            for j, (a, b) in enumerate(zip(ids, ids[1:]))
                            if (a, b) in self.merges
                        ),
                        default=None,
                    )
                    if best is None:
                        break
                    _, j, tok = best
                    ids[j : j + 2] = [tok]
                if len(out) + len(ids) > oc:
                    return 2, []
                out.extend(ids)
        return None, out
