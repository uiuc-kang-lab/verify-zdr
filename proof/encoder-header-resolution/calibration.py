"""Find a single best four-byte publication for each coarsened public view."""
from collections import Counter, defaultdict
from hashlib import sha256
import json

COUNT = 8192
GRANULARITIES = (1, 64, 4096)


def tables_by_intersection(residue, granularity):
    """Intersect each observed address bin with each possible third-byte bin."""
    start = residue + 215
    first, last = start // granularity, (start + COUNT - 1) // granularity
    answer = {}
    for q in range(first, last + 1):
        low = max(0, q * granularity - start)
        high = min(COUNT, (q + 1) * granularity - start)
        counts = {}
        for digit in range(low // 256, (high - 1) // 256 + 1):
            left = max(low, 256 * digit)
            right = min(high, 256 * (digit + 1))
            counts[digit + 1] = right - left
        # Break ties in favor of the largest digit. Its last admissible index
        # also maximizes the full-header score, since full values are injective.
        chosen = max(counts, key=lambda digit: (counts[digit], digit))
        full = min(256 + high, 256 * (chosen + 1)) - 1
        answer[q] = (full, counts[chosen], 1, high - low)
    return answer


def tables_by_addresses(base, granularity):
    """Construct the original store addresses and wire bytes for every prompt."""
    groups = defaultdict(list)
    for high_bits in range(32):
        for low_bits in range(256):
            body = 231 + 256 * high_bits + low_bits
            prompt = body - 8
            tail_store = base + 8 + prompt - 16
            public = (base // granularity, tail_store // granularity, 0x56C474, 16)
            header = (body + 25).to_bytes(4, "big")
            groups[public].append(header)

    answer = {}
    for (base_bin, tail_bin, _, _), words in groups.items():
        digits = Counter(word[:3] for word in words)
        prefix = max(digits, key=lambda item: (digits[item], item))
        prediction = max(word for word in words if word[:3] == prefix)
        matches = sum(word == prediction for word in words)
        if len(set(words)) != len(words) or matches != 1:
            raise ValueError("full header collision inside a reached observation")
        answer[tail_bin - base_bin] = (int.from_bytes(prediction, "big"), digits[prefix], matches, len(words))
    return answer


def all_cases():
    cases = {}
    for g in GRANULARITIES:
        rows = []
        for residue in range(0,g,16):
            table = tables_by_intersection(residue,g)
            # A second computation uses a nonzero page-aligned base and its
            # absolute observations. Only the residue matters after translation.
            actual = tables_by_addresses(0x100000 + residue,g)
            if table != actual or sum(entry[3] for entry in table.values()) != COUNT:
                raise ValueError("interval optimum disagrees with the absolute-address experiment")
            data = json.dumps(sorted(table.items()), separators=(",",":")).encode()
            rows.append({
                "residue":residue,
                "distinct_releases":len(table),
                "third_hits":sum(r[1] for r in table.values()),
                "full_hits":sum(r[2] for r in table.values()),
                "decision_table_sha256":sha256(data).hexdigest(),
            })
        cases[str(g)] = rows
    return cases
