"""Build each side's observed word and terminal report separately."""
from hashlib import sha256
import json
from struct import pack


def must(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode('ascii')


def word(rows):
    # Low bit distinguishes Schedule(slot) from Access(address); encoding is injective.
    result = []
    for kind, value in rows:
        must(type(kind) is int and kind in (0, 1) and type(value) is int and 0 <= value < 2**63,
             'invalid watched event')
        result.append(2*value+kind)
    return result


def commitment(row):
    declared = [row[k] for k in ('receipt_sha256','receipt_wire_sha256') if row.get(k) is not None]
    wire = bytes.fromhex(row['receipt_wire_hex']) if isinstance(row.get('receipt_wire_hex'), str) else None
    size = len(wire) if wire is not None else row['receipt_bytes']
    must(type(size) is int and 0 <= size < 2**64, 'invalid receipt size')
    if 'receipt_bytes' in row:
        must(row['receipt_bytes'] == size, 'receipt length disagrees with wire')
    if wire is not None or size == 0:
        h = digest(wire or b'')
    else:
        must(bool(declared), 'missing nonempty receipt commitment')
        h = declared[0]
    must(len(bytes.fromhex(h)) == 32 and all(x == h for x in declared), 'inconsistent receipt commitments')
    return size, bytes.fromhex(h)


def build_arm(common, rows):
    rows = list(rows)
    must(len(rows) == 257 and rows[-1]['last_byte'] is None and
         all(type(r['last_byte']) is int and r['last_byte'] == i for i,r in enumerate(rows[:-1])),
         'expected one row per octet followed by EOF')
    output = []
    for r in rows:
        size, hashed = commitment(r)
        sent, received = r['slot0_sent_after'], r['slot0_received_after']
        must(type(sent) is int and type(received) is int and 0 <= sent < 2**64 and 0 <= received < 2**64,
             'invalid final socket counts')
        # terminal is one observation. No order between writes and intermediate PCs is inferred.
        output.append((word(r['watched_suffix']), [sent, received, size, *hashed]))
    return word(common), output


def encoded(arm):
    def column(values):
        return pack('<Q', len(values)) + b''.join(pack('<Q', value) for value in values)
    common, rows = arm
    return column(common) + pack('<Q', len(rows)) + b''.join(column(w) + column(t) for w,t in rows)
