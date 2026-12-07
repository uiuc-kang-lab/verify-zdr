"""Exhaust the admitted range using FIPS 180-4 §5.1.1 byte padding."""
import json


def reference_blocks(length):
    full, tail = divmod(length, 64)
    final = bytearray(tail)
    final.append(0x80)
    while len(final) % 64 != 56:
        final.append(0)
    final.extend((8 * length).to_bytes(8, 'big'))
    assert len(final) in (64, 128)
    return full + len(final) // 64


def verify():
    sizes = range(26, 61467)
    counts = [reference_blocks(n) for n in sizes]
    assert all((n + 72) // 64 == c and n + 9 <= 64 * c <= n + 72 for n, c in zip(sizes, counts))
    assert (min(counts), max(counts), sizes[counts.index(max(counts))]) == (1, 961, 61432)
    assert all(reference_blocks(n) == c for n, c in
               [(26, 1), (55, 1), (56, 2), (63, 2), (64, 2), (119, 2), (120, 3),
                (61431, 960), (61432, 961), (61466, 961)])

    examples = []
    for lengths in [[], [56] * 3, [55] * 2, [26, 55, 56, 61431, 61432, 61466]]:
        paid, size = len(lengths), sum(lengths)
        work = sum(map(reference_blocks, lengths))
        lower = (size + 9 * paid + 63) // 64
        upper = min(961 * paid, (size + 72 * paid) // 64)
        assert lower <= work <= upper
        examples.append({'lengths': lengths, 'calls': paid, 'bytes': size, 'blocks': work,
                         'lower': lower, 'upper': upper})
    # These two workloads have the same gross meter readings and different exact work.
    assert 55 + 57 == 56 + 56
    assert reference_blocks(55) + reference_blocks(57) == 3
    assert 2 * reference_blocks(56) == 4
    return {'lengths_checked': len(sizes), 'max_blocks': max(counts), 'first_max_size': 61432,
            'examples': examples, 'same_bytes_and_calls_distinct_work': {'bytes': 112, 'calls': 2,
                                                                        'blocks': [3, 4]}}


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True))
