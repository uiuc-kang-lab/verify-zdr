"""Online forecaster and exact ticket count for one V3 16-byte body."""
from fractions import Fraction
from math import comb
from secrets import randbelow

BODY = 16


def _natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative integer")
    return value


class ReadForecast:
    def __init__(self, slack, ticket=None, *, body=BODY):
        self.yes = _natural(body)
        if self.yes > BODY:
            raise ValueError("predicted byte count exceeds capacity")
        self.no = _natural(slack)
        total = comb(self.yes + self.no, self.yes)
        self.ticket = randbelow(total) if ticket is None else _natural(ticket)
        if self.ticket >= total:
            raise ValueError("ticket exceeds capacity")

    @classmethod
    def universal(cls):
        """Sample a deck before observing any requests, with full support on legal decks."""
        body = randbelow(BODY + 1)
        level = 0
        while randbelow(2):
            level += 1
        width = 1 << level
        return cls(width - 1 + randbelow(width), body=body)

    def read(self, request, *, capacity=BODY):
        got = 0
        for _ in range(min(_natural(request), _natural(capacity), BODY, self.yes + self.no)):
            skip = comb(self.yes + self.no - 1, self.yes) if self.no else 0
            if self.ticket < skip:
                self.no -= 1
            else:
                self.ticket -= skip
                self.yes -= 1
                got += 1
        return got


def matching_tickets(slack, reads):
    """Count initial tickets for a stopped sequence of (requested, returned) pairs."""
    yes, no = BODY, _natural(slack)
    ways = 1
    for request, got in reads:
        width = min(_natural(request), BODY, yes + no)
        if _natural(got) > min(width, yes) or width - got > no:
            return 0
        ways *= comb(width, got)
        yes -= got
        no -= width - got
    return ways * comb(yes + no, yes)

class BodyReadPhase:
    """Decode offer/close markers from an existing public observation before calling advance."""

    def __init__(self):
        self.phase = "waiting"

    def advance(self, marker):
        capacity = BODY if self.phase == "active" else 0
        if marker == "close":
            self.phase = "closed"
        elif marker == "offer" and self.phase == "waiting":
            self.phase = "active"
        elif marker not in ("keep", "offer"):
            raise ValueError("unknown public buffer marker")
        return capacity


class MixedCapacityForecast:
    """Choose the public-capacity or unrestricted publisher once per epoch."""

    def __init__(self):
        self.use_capacity = bool(randbelow(2))
        self.deck = ReadForecast.universal()

    def read(self, request, *, capacity):
        return self.deck.read(request, capacity=capacity if self.use_capacity else BODY)


def mixed_floor(rows):
    rows = tuple(rows)
    plain = universal_floor((n, got) for n, got, _ in rows)
    return (plain + capped_floor(rows)) / 2


def capped_floor(rows):
    """Score (requested, returned, public capacity) rows under the causal capacity rule."""
    return universal_floor((min(_natural(request), _natural(cap)), got) for request, got, cap in rows)


def universal_floor(reads):
    """Probability credited to one deck size for these counts followed by stalls forever."""
    spent = returned = last_end = 0
    layouts = last_layouts = 1
    for request, got in reads:
        width = min(_natural(request), BODY)
        if _natural(got) > width or returned + got > BODY:
            return Fraction()
        if got:
            # End the deck after the first got positions of this read. Earlier
            # reads can place their successes anywhere in their own blocks.
            last_end = spent + got
            last_layouts = layouts
        layouts *= comb(width, got)
        returned += got
        spent += width
    if not returned:
        return Fraction(1, BODY + 1)
    slack = last_end - returned
    level = (slack + 1).bit_length() - 1
    return Fraction(last_layouts, (BODY + 1) * (1 << (2 * level + 1)) * comb(last_end, returned))
