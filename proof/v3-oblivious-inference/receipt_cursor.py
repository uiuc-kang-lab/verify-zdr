"""Infer possible native receipt-write progress at an observer's TCP return."""
from collections import defaultdict
from typing import NamedTuple


class State(NamedTuple):
    returned: int   # bytes from positive client send returns
    accepted: int   # bytes admitted to the ordered stream, including a pending call
    observed: int   # bytes read by the designated peer
    closed: bool    # ordinary client close after the writer finishes or fails
    eof: bool       # the designated peer has received orderly EOF
    delivered: bool # a successful private result has been delivered


def successors(s, *, contiguous=False):
    if s.closed and s.returned == 36 and not s.delivered:
        yield s._replace(delivered=True)
    if s.eof:
        return
    # A paused send can publish its whole offered slice before returning.
    limit = 4 if not contiguous and s.returned < 4 else 36
    if not s.closed:
        if s.accepted < limit:
            yield s._replace(accepted=s.accepted+1)
        if s.returned < s.accepted:
            yield s._replace(returned=s.accepted)
        else:
            # At an empty pending prefix, error can close the socket. At the
            # full count this also models normal close. EINTR is a stutter.
            yield s._replace(closed=True)
    if s.observed < s.accepted:
        yield s._replace(observed=s.observed+1)
    elif s.closed:
        yield s._replace(eof=True)


def cursor_bounds(observed, eof, *, contiguous=False):
    if not 0 <= observed <= 36:
        raise ValueError("invalid receipt prefix")
    if eof:
        return (observed,observed)
    return (4 if not contiguous and observed > 4 else 0,36)


def verify_projection(*, contiguous=False):
    # Explore to a fixed point. Peer reads and kernel publication use
    # single-byte steps so a positive short transfer of any size decomposes
    # into them. Only a send return moves the caller's cursor.
    pending = [State(0,0,0,False,False,False)]
    reached = set(pending)
    possible = defaultdict(set)
    deliveries = defaultdict(set)
    while pending:
        state = pending.pop()
        possible[state.observed,state.eof].add(state.returned)
        deliveries[state.observed,state.eof].add(state.delivered)
        if not 0 <= state.observed <= state.accepted <= 36:
            raise ValueError("observer consumed bytes outside the stream")
        for nxt in successors(state, contiguous=contiguous):
            if nxt not in reached:
                reached.add(nxt)
                pending.append(nxt)
    for n in range(37):
        for eof in (False,True):
            low,high = cursor_bounds(n,eof,contiguous=contiguous)
            if deliveries[n,eof] != ({False} if high < 36 else {False,True}):
                raise ValueError("incorrect possible delivery states")
            if possible[n,eof] != set(range(low,high+1)):
                raise ValueError("incorrect reachable client cursor set")
    return len(reached)


def receipt_cuts(trace, *, contiguous=False):
    """Project only the calls already returned at each cut of a validated trace."""
    phase = trace["phases"][-1]
    if phase["phase"] != "receipt" or phase["receive_socket"] != "client_loopback":
        raise ValueError("different designated receipt reader")
    counts = phase["header_recv_returns"] + phase["payload_recv_returns"]
    if sum(phase["header_recv_returns"]) != 4 or sum(counts) != 36:
        raise ValueError("incomplete recorded receipt")
    verify_projection(contiguous=contiguous)
    cuts = []
    def record(operation,observed,eof=False):
        lo,hi = cursor_bounds(observed,eof,contiguous=contiguous)
        evidence = "Complete" if lo == 36 else ("Pending" if hi < 36 else "Unknown")
        cuts.append(dict(operation=operation,peer_receipt_bytes=observed,writer_evidence=evidence,
                         private_delivery_evidence="Pending" if hi < 36 else "Unknown",
                         min_client_send_return_bytes=lo,max_client_send_return_bytes=hi))
    observed = 0
    record("response forwarded",observed)
    for amount in counts:
        observed += amount
        record("receipt read",observed)
    for _ in phase["frame_send_returns"]:
        record("forwarding write",observed)
    if trace["last_call"] != dict(socket="client_loopback",method="recv",demand=1,returned=0):
        raise ValueError("different final stream return")
    record("orderly EOF",observed,True)
    return cuts


if __name__ == "__main__":
    for contiguous in (False, True):
        label = "single cursor" if contiguous else "split cursor"
        print(f"{label}: {verify_projection(contiguous=contiguous)} reachable states, 74 exact peer-prefix cursor sets")
