"""Exhaust the three-byte decoder against the inverse checked by Verus."""
from public_ticks import decode_slots


def check():
    for spare in range(16):
        for close in range(1024):
            prefix = (spare << 20) | (close << 10)
            for write in range(1024):
                raw = (prefix | write).to_bytes(3, "big")
                if decode_slots(raw) != (write, close):
                    raise ValueError("release word decodes to a different index pair")
    for size in (0, 1, 2, 4):
        try:
            decode_slots(bytes(size))
        except ValueError:
            continue
        raise ValueError("accepted a draw of the wrong width")
    print("All 16,777,216 three-byte words agree with the inverse slot map.")


if __name__ == "__main__":
    check()
