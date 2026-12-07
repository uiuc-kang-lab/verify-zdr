"""Exact frame-payload lengths for a successful ordinary client and Complete output."""

DIRECTIONS = ('client-to-service', 'service-to-client', 'client-to-service', 'service-to-client',
              'client-to-service', 'service-to-client', 'client-to-service')
PHASES = ('challenge', 'offer', 'first', 'second', 'request', 'response', 'receipt')


def check_lengths(lens, prompt_bytes, completed_response_bytes):
    """Return the seven payload lengths, rejecting a mismatch. Each wire header adds four bytes."""
    if type(lens) not in (list, tuple) or len(lens) != 7 or any(type(n) is not int for n in lens):
        raise ValueError('expected seven integer frame payload lengths')
    if type(prompt_bytes) is not int or not 0 <= prompt_bytes <= 16384:
        raise ValueError('invalid UTF-8 prompt byte count')
    if type(completed_response_bytes) is not int or not 0 <= completed_response_bytes <= 61440:
        raise ValueError('invalid completed response byte count')
    if not 177 <= lens[1] <= 176 + 16384:
        raise ValueError('invalid offer payload length')
    expected = (32, lens[1], 48, 48, 33 + prompt_bytes, 26 + completed_response_bytes, 32)
    if tuple(lens) != expected:
        raise ValueError('frame payload lengths differ from successful client effects')
    return expected
