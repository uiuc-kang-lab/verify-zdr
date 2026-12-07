"""Index the bounded private prompt space for a one-shot simulator draw."""
from functools import lru_cache
from progress_forecast import draw_ticket


# Unicode scalar ranges grouped by the length of their canonical UTF-8.
SCALARS = ((1, 0, 0x80), (2, 0x80, 0x800), (3, 0x800, 0xD800),
           (3, 0xE000, 0x10000), (4, 0x10000, 0x110000))


@lru_cache(None)
def capacity(limit):
    """Number of valid UTF-8 strings of at most limit bytes, including empty."""
    if limit < 0:
        raise ValueError("negative byte budget")
    return 1 + sum((hi-lo) * capacity(limit-size)
                   for size, lo, hi in SCALARS if size <= limit)


def utf8_prompt(limit, ticket):
    if not 0 <= ticket < capacity(limit):
        raise ValueError("prompt ticket out of range")
    out = bytearray()
    while ticket:
        ticket -= 1  # First ticket in each subtree denotes the empty suffix.
        for size, lo, hi in SCALARS:
            if size <= limit:
                suffixes = capacity(limit-size)
                block = (hi-lo) * suffixes
                if ticket < block:
                    index, ticket = divmod(ticket, suffixes)
                    out.extend(chr(lo+index).encode("utf-8"))
                    limit -= size
                    break
                ticket -= block
    return bytes(out)


def utf8_rank(limit, prompt):
    if len(prompt) > limit:
        raise ValueError("prompt exceeds byte budget")
    rank = 0
    for ch in prompt.decode("utf-8"):
        rank += 1
        for size, lo, hi in SCALARS:
            if size <= limit:
                suffixes = capacity(limit-size)
                if lo <= ord(ch) < hi:
                    rank += (ord(ch)-lo) * suffixes
                    limit -= size
                    break
                rank += (hi-lo) * suffixes
    return rank


def raw_capacity(limit):
    if limit < 0:
        raise ValueError("negative byte budget")
    return ((1 << (8*(limit+1)))-1)//255


def raw_prompt(limit, ticket):
    if not 0 <= ticket < raw_capacity(limit):
        raise ValueError("prompt ticket out of range")
    for length in range(limit+1):
        size = 1 << (8*length)
        if ticket < size:
            return ticket.to_bytes(length, "big")
        ticket -= size


def sample(*, valid_only=False, ticket=None):
    """Choose the public profile before the run, independently of the private input."""
    size, decode = (capacity, utf8_prompt) if valid_only else (raw_capacity, raw_prompt)
    return decode(64, draw_ticket(size(64)) if ticket is None else ticket)


def record_prompt(ticket=None):
    """All ordinary request records, including one malformed representative."""
    count = capacity(64)
    if ticket is None:
        ticket = draw_ticket(count+1)
    return b"\xff" if ticket == count else utf8_prompt(64, ticket)


def prepare(encoder, *, profile="raw", ticket=None):
    """Run the enrolled byte-to-record program on the simulator's own draw."""
    import hashlib
    import subprocess
    from trusted_mailbox_epoch import CANONICAL_ENCODER, ORDERED_PACK_ENCODER
    if hashlib.sha256(encoder.read_bytes()).hexdigest() not in (CANONICAL_ENCODER, ORDERED_PACK_ENCODER):
        raise ValueError("wrong bounded record encoder")
    if profile == "record":
        prompt = record_prompt(ticket)
    elif profile in ("utf8", "raw"):
        prompt = sample(valid_only=profile=="utf8", ticket=ticket)
    else:
        raise ValueError("unknown prompt profile")
    body = subprocess.check_output([encoder.resolve()], input=prompt)
    if len(body) != 1052:
        raise ValueError("unexpected encoded record length")
    return body


if __name__ == "__main__":
    # Independently enumerate every raw string through two bytes and compare
    # decoder acceptance and the complete UTF-8 ranking to the recurrence.
    ranks = set()
    for i in range(raw_capacity(2)):
        prompt = raw_prompt(2, i)
        assert ((256**len(prompt)-1)//255 + int.from_bytes(prompt, "big")) == i
        try:
            rank = utf8_rank(2, prompt)
        except UnicodeDecodeError:
            continue
        assert utf8_prompt(2, rank) == prompt
        ranks.add(rank)
    assert ranks == set(range(capacity(2)))
    # Width and scalar ordinals agree with the native Unicode codec over
    # its entire domain, including the two sides of the surrogate gap.
    for size, lo, hi in SCALARS:
        assert all(len(chr(cp).encode()) == size for cp in range(lo, hi))
    for _, lo, hi in SCALARS:
        for scalar in (lo, hi-1):
            ch = chr(scalar).encode()
            for n in range(65//len(ch)):
                prompt = ch*n
                assert utf8_prompt(64, utf8_rank(64, prompt)) == prompt
    for budget in (0,1,2,3,4,64):
        for rank in (0, capacity(budget)//2, capacity(budget)-1):
            assert utf8_rank(budget, utf8_prompt(budget, rank)) == rank
    for label, size in (("valid UTF-8",capacity(64)),("all bytes",raw_capacity(64))):
        print(f"{label}: {size} candidates, {(size-1).bit_length()} index bits")

    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser()
    parser.add_argument("--encoder", type=Path)
    args = parser.parse_args()
    if args.encoder:
        from mailbox_shadow import public_hello_request
        assert prepare(args.encoder, profile="utf8", ticket=utf8_rank(64,b"hello")) == public_hello_request()
        assert prepare(args.encoder, ticket=1+255) == bytes(1052)  # one malformed byte
        assert prepare(args.encoder, ticket=0) == prepare(args.encoder, profile="utf8", ticket=0)
        assert prepare(args.encoder, profile="record", ticket=capacity(64)) == bytes(1052)
        print("matched pinned request records for hello, malformed input and both empty draws")
