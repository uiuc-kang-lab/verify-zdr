"""Finite examples of the byte-prefix relation and its independent offsets."""
import struct


def frame(payload):
    return struct.pack(">I", len(payload)) + payload


def prefix_after(reader, reader_start, writer, writer_start):
    return writer[len(writer_start):].startswith(reader[len(reader_start):])


def exercise():
    # These are only payloads for the framing layer.
    challenge, first, request = b"nonce", b"first flight", b"request bytes"
    offer, second, response = b"offer", b"second flight", b"response bytes"
    client_history, service_history = b"older client sends", b"an earlier service read"
    client_input, service_output = b"old input", b"prior service writes"
    received = service_history + b"".join(map(frame, (challenge, first, request)))
    receipt = bytes(range(32))
    client_sent = client_history + received[len(service_history):] + frame(receipt)
    first_writes = frame(offer) + frame(second)
    client_received = client_input + first_writes + frame(response)

    cases = 0
    matching = []
    for nwritten in range(len(frame(response)) + 1):
        service_sent = service_output + first_writes + frame(response)[:nwritten]
        for nread in range(37):
            service_received = received + frame(receipt)[:nread]
            aligned = prefix_after(service_received, service_history, client_sent, client_history)
            aligned &= prefix_after(client_received, client_input, service_sent, service_output)
            if aligned:
                matching.append((nwritten, nread))
            cases += 1
    expected = [(len(frame(response)), nread) for nread in range(37)]
    if matching != expected:
        raise ValueError("wrong partial-response or receipt classification")
    # A completed read carrying any other digest fails the directed prefix check.
    altered = bytes(reversed(receipt))
    if prefix_after(received + frame(altered), service_history, client_sent, client_history):
        raise ValueError("unequal complete receipt stayed related")
    return {"frame_byte_prefix_cases": cases, "compatible_receipt_lengths": list(range(37)),
            "response_frame_bytes": len(frame(response)), "distinct_prior_streams": 4,
            "altered_complete_receipt_rejected": True}
