"""Count and unrank canonical UTF-8 prompts for one illustrative public simulator draw."""
from fractions import Fraction

LIMIT = 64
# Each interval contains Unicode scalar values of one UTF-8 width.
RANGES = (((0, 0x80),), ((0x80, 0x800),),
          ((0x800, 0xD800), (0xE000, 0x10000)), ((0x10000, 0x110000),))


def length_counts(limit):
    counts = [1]  # The empty string
    for size in range(1, limit + 1):
        counts.append(sum((hi - lo) * counts[size - width]
                          for width, intervals in enumerate(RANGES, 1) if width <= size
                          for lo, hi in intervals))
    return counts


COUNTS = length_counts(LIMIT)
TOTAL = sum(COUNTS)
RANK_BITS = (TOTAL - 1).bit_length()
BITS = 1024  # Fixed 128-byte draw for the bounded-input model.
WORDS = 1 << BITS
COPIES, EXTRA = divmod(WORDS, TOTAL)
MIN_HIT = Fraction(COPIES, WORDS)


def guess(word):
    """Map a fresh uniform BITS-bit integer to a guess, using a balanced allocation."""
    if not 0 <= word < WORDS:
        raise ValueError("draw outside fixed-width word")
    word %= TOTAL
    for size, count in enumerate(COUNTS):
        if word < count:
            break
        word -= count
    chars = []
    while size:
        for width, intervals in enumerate(RANGES[:size], 1):
            suffixes = COUNTS[size - width]
            for lo, hi in intervals:
                block = (hi - lo) * suffixes
                if word < block:
                    scalar, word = divmod(word, suffixes)
                    chars.append(chr(lo + scalar))
                    size -= width
                    break
                word -= block
            else:
                continue
            break
    return "".join(chars)


if __name__ == "__main__":
    from itertools import product

    # Independently enumerate all valid byte strings through length two.
    valid = set()
    for size in range(3):
        for values in product(range(256), repeat=size):
            try:
                valid.add(bytes(values).decode("utf-8"))
            except UnicodeDecodeError:
                pass
    assert len(valid) == sum(COUNTS[:3])
    assert {guess(i) for i in range(len(valid))} == valid
    for size in range(1, LIMIT + 1):
        start = sum(COUNTS[:size])
        assert len(guess(start).encode()) == len(guess(start + COUNTS[size] - 1).encode()) == size
    assert guess(TOTAL) == guess(0)
    assert 0 < EXTRA < TOTAL
    assert guess(WORDS - 1) == guess(EXTRA - 1)
    # Ranks below EXTRA receive one extra preimage; the rest attain the floor.
    for rank in (0, EXTRA - 1, EXTRA, TOTAL - 1):
        copies = 1 + (WORDS - 1 - rank) // TOTAL
        assert copies == COPIES + (rank < EXTRA)
        assert guess((copies - 1) * TOTAL + rank) == guess(rank)
    assert 0 <= 1 - TOTAL * MIN_HIT < Fraction(1, 1 << (BITS - RANK_BITS))
    print(f"{TOTAL} prompts; {BITS} fair bits; minimum guess probability {float(MIN_HIT):.10g}")
    print(f"Improvement over the original floor: {float(MIN_HIT * (1 << RANK_BITS)):.8f}x")
