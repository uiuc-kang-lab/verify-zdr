"""Decode finite independent uniform words into shrinking residual ranks."""

from hashlib import sha256
import re


def read_word(read, width):
    word = bytearray()
    while len(word) < width:
        chunk = read(width - len(word))
        if not chunk:
            raise ValueError("short residual entropy stream")
        word.extend(chunk)
    return int.from_bytes(word, "big")


def decode_ranks(stream, remaining, draws, *, expected_sha256=None):
    """Return the exact ranks, or reject the entire stream on any invalid word."""
    if type(remaining) is not int or type(draws) is not int or not 0 <= draws <= remaining:
        raise ValueError("expected nonnegative integer draws within the residual population")
    source = getattr(stream, "read", None)
    if not callable(source):
        raise ValueError("expected a binary entropy stream")
    digest = None
    if expected_sha256 is not None:
        if not isinstance(expected_sha256, str) or re.fullmatch("[0-9a-f]{64}", expected_sha256) is None:
            raise ValueError("expected a lowercase SHA-256 for residual entropy bytes")
        digest = sha256()

    def read(count):
        chunk = source(count)
        if not isinstance(chunk, bytes) or len(chunk) > count:
            raise ValueError("expected a binary stream respecting the requested read size")
        if digest is not None:
            digest.update(chunk)
        return chunk

    ranks = []
    for offset in range(draws):
        count = remaining - offset
        if count == 1:
            ranks.append(0)
            continue
        width = ((count - 1).bit_length() + 7) // 8 + 16
        total = 1 << (8 * width)
        cutoff = total - total % count
        word = read_word(read, width)
        if word >= cutoff:
            raise ValueError("residual entropy word is at or above the rejection cutoff")
        ranks.append(word % count)

    if read(1):
        raise ValueError("trailing bytes after the required residual entropy words")
    if digest is not None and digest.hexdigest() != expected_sha256:
        raise ValueError("residual entropy SHA-256 differs from the selected digest")
    return ranks
