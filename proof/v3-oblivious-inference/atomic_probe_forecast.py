"""Predict the presence of a returned readiness byte once in a stopped epoch."""
from collections import Counter
from secrets import randbits

from progress_forecast import ProgressForecast, draw_ticket


def hidden_probe(budget, *, extra_bits=32, draw=randbits):
    if type(budget) is not int or budget < 0:
        raise ValueError("expected a nonnegative observation budget")
    # Zero is the never-hit path. Give it the surplus random words. This
    # helps every no-hit prefix without reducing the minimum label mass.
    ticket = budget - draw_ticket(budget+1, extra_bits=extra_bits, draw=draw)
    return ProgressForecast(budget, end=1, ticket=ticket)


def check():
    for budget in range(14):
        for extra in range(3):
            bits = budget.bit_length() + extra
            words = 1 << bits
            copies, surplus = divmod(words, budget+1)
            mass = Counter()
            for word in range(words):
                predictor = hidden_probe(budget, extra_bits=extra, draw=lambda _: word)
                hits = [i for i in range(budget) if predictor.observe()]
                assert len(hits) <= 1
                mass[hits[0] if hits else budget] += 1
            assert all(mass[i] == copies for i in range(budget))
            assert mass[budget] == copies + surplus
            for k in range(budget+1):
                assert sum(mass[i] for i in range(k,budget+1)) == words - k*copies


if __name__ == "__main__":
    check()
    print("verified fixed-word hit and no-hit counts at every prefix through 13 rounds")
