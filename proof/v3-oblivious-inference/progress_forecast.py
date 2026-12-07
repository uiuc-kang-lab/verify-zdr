"""Online progress predictor for one invocation of the pinned V3 record reducer."""
from math import comb
from secrets import randbits


# Number of ordinary instructions certified by check_record_request_native.py.
RECORD_INSTRUCTIONS = 12_306_838_201


def draw_ticket(capacity, *, extra_bits=32, draw=randbits):
    """Use one fixed-width random word. Every ticket has at least copies preimages."""
    if capacity < 1 or extra_bits < 0:
        raise ValueError("expected positive capacity and nonnegative precision")
    if capacity == 1:
        return 0
    bits = (capacity - 1).bit_length() + extra_bits
    copies = (1 << bits) // capacity
    return min(draw(bits) // copies, capacity - 1)


class ProgressForecast:
    def __init__(self, cuts, *, end=RECORD_INSTRUCTIONS, ticket=None):
        if type(end) is not int or end < 0 or type(cuts) is not int or cuts < 0:
            raise ValueError("expected nonnegative integer extent and observation budget")
        self.end = end
        self.completed = False
        self.remaining = cuts
        self.progress = 0
        self.capacity = comb(end + cuts, cuts)
        if ticket is None:
            ticket = draw_ticket(self.capacity)
        if type(ticket) is not int or not 0 <= ticket < self.capacity:
            raise ValueError("ticket outside the initial capacity")
        self.ticket = ticket

    def observe(self):
        """Return the predicted increment at the next public observation."""
        if self.completed:
            return 0
        cuts = self.remaining
        if cuts == 0:
            raise ValueError("public observation budget exhausted")
        previous = self.progress
        low, high = previous, self.end
        # The suffix starting at x contains C(end-x+cuts,cuts) tickets.
        # Find the last block whose starting rank is at most our ticket.
        while low < high:
            mid = (low + high + 1) // 2
            if self.capacity - comb(self.end - mid + cuts, cuts) <= self.ticket:
                low = mid
            else:
                high = mid - 1
        self.ticket -= self.capacity - comb(self.end - low + cuts, cuts)
        self.remaining -= 1
        self.progress = low
        self.capacity = comb(self.end - low + self.remaining, self.remaining)
        return low - previous

    def before(self):
        """Use only at a public cut known to precede the invocation."""
        if self.progress or self.completed:
            raise ValueError("before-entry observation out of order")
        return 0

    def after(self):
        """Use when the public history establishes ordinary completion."""
        increment = self.end - self.progress
        self.progress = self.end
        self.completed = True
        return increment


if __name__ == "__main__":
    from itertools import combinations_with_replacement
    from collections import Counter
    for capacity in range(1, 38):
        for extra in range(4):
            size = 1 << ((capacity-1).bit_length()+extra)
            counts = Counter(draw_ticket(capacity, extra_bits=extra, draw=lambda _: word)
                             for word in range(size))
            assert set(counts) == set(range(capacity))
            assert min(counts.values()) >= size // capacity

    for end in range(8):
        for cuts in range(6):
            paths = combinations_with_replacement(range(end+1), cuts)
            count = 0
            for ticket, expected in enumerate(paths):
                sim = ProgressForecast(cuts, end=end, ticket=ticket)
                for cumulative in expected:
                    before = sim.progress
                    assert sim.observe() == cumulative-before
                    assert 0 <= sim.ticket < sim.capacity
                count += 1
            assert count == comb(end+cuts,cuts)

    for cuts in (1, 2, 5):
        size = comb(RECORD_INSTRUCTIONS+cuts,cuts)
        for ticket in (0, size//2, size-1):
            sim = ProgressForecast(cuts,ticket=ticket)
            assert sum(sim.observe() for _ in range(cuts)) <= RECORD_INSTRUCTIONS
        sim = ProgressForecast(cuts, ticket=size//2)
        assert sim.before() == sim.before() == 0
        assert sim.observe() + sim.after() == RECORD_INSTRUCTIONS
        assert sim.after() == sim.observe() == 0 and sim.remaining == cuts-1
        print(f"{cuts} public cuts: {size} tickets")
