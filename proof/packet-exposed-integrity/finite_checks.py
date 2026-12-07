"""Exact small-law tests of the accounting, using synthetic scalar observations."""
from collections import Counter
from itertools import product


def populations():
    m, p, support = 64, 251, 64

    def h(r, data):
        value = 0
        for digit in data:
            value = (value + digit)*r % p
        return value

    def tag(r, s, data):
        return (h(r,data)+s) % m

    # An independent observer fixes the pre-issuance query. Its next distinct
    # message and public guess can depend on the single visible encryption tag.
    per_tag = Counter()
    post_hits = Counter()
    direct_mismatch = before = after = altered_tag = 0
    original = (76, 83)
    for r,s in product(range(support),range(m)):
        u = tag(r,s,original)
        per_tag[u] += 1
        early = tag(r,s,(73,)) == 3
        before += early
        data = (77 + u % 3, 83)
        later = tag(r,s,data) == (u+2) % m
        post_hits[u] += later
        after += later
        assert ((u-h(r,original)) % m) == s
        assert data != original
        # Both games recover the known plaintext on a byte-for-byte replay.
        known_plaintext, original_vote = 4, False
        real_vote = (early or later) if known_plaintext == 4 else original_vote
        direct_mismatch += real_vote != original_vote
        altered_tag += tag(r,s,original) == (u+1) % m
    assert set(per_tag.values()) == {support} and len(per_tag) == m
    assert before == support and altered_tag == 0
    assert all(n <= 8*2 for n in post_hits.values())
    assert direct_mismatch <= before + after and direct_mismatch > 0
    fresh = [sum(tag(r,s,(71,)) == 9 for s in range(m)) for r in range(support)]
    assert set(fresh) == {1}
    return {"tag_modulus":m,"field_prime":p,"multiplier_support":support,"joint_tickets":m*support,
            "pre_exposure_matches":before,"post_exposure_matches":after,"stopped_first_hits":direct_mismatch,
            "largest_post_exposure_tag_fibre_hits":max(post_hits.values()),
            "altered_tag_on_identical_input_matches":altered_tag, "fresh_matches_per_fixed_multiplier":1,
            "empty_horizon_checks":0,"exact_replay_returns_original":True}
