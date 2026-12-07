from fractions import Fraction
import lzma
from pathlib import Path
import runpy
import unittest

from check import ARCHIVE, NATIVE, read_local, select


class FixedProfile(unittest.TestCase):
    def test_identity_and_bounds(self):
        profile = select()
        self.assertEqual(profile["status"], "selected_fixed_profile_requires_release_qualification")
        self.assertEqual(profile["architecture"], "x86_64")
        self.assertEqual(profile["limits"], {
            "sessions_per_epoch": 1, "honest_client_token_argument": 2,
            "producer_maximum_new_tokens": 256, "request_capacity_bytes": 16392,
            "response_capacity_bytes": 61440, "max_traffic_block_queries_per_role": 962,
        })
        self.assertEqual(profile["network"][-1], "VSOCK to the enrolled enclave")

    def test_conditional_corollary_matches_release_pricing_and_transfer(self):
        release_dir = Path(__file__).resolve().parents[1] / "padded-v2-serial-release-bound"
        release = runpy.run_path(str(release_dir / "check.py"))
        transfer = runpy.run_path(str(release_dir / "execution_law_transfer.py"))
        unit = Fraction(1, 65536)
        packet_roster = unit.denominator
        outer, uncovered = {}, {}
        for arm, scale in (("real", 2), ("ideal", 3)):
            # Ticket volume and attached root weight have different denominators.
            volume = scale * packet_roster
            root = {"weight": volume, "reserve": volume - scale}
            _, loss, attached = release["PRICING"].exterior(
                {"width": volume, "depth": 1, "roots": [root], "evidence_sha256": "0" * 64}, arm)
            outer[arm] = {"loss": str(loss)}
            uncovered[arm], _ = release["PRICING"].partial_packet_charge(
                {"uncovered_weight": scale}, attached, packet_roster, arm)
        price = {"audited_same_row_ballots": {"policy_uniform_packet_upper": str(unit)},
                 "price": {"outer": outer, "partial_packet": uncovered}}
        tapes = [("first", 2), ("second", 5), ("first", 3), ("absent", 0)]
        prices = {"first": price, "second": price}
        reviewed = release["aggregate_all_policy_bound"](tapes, prices, 5 * unit)
        self.assertEqual(reviewed["original_weighted_gap_upper"], "5/65536")
        self.assertEqual(reviewed["maximum_per_tape_gap_upper"], "5/65536")

        schedules = {tape: {
            "real": {"initial_mismatch_upper": str(unit), "round_mismatch_uppers": ["0", "0"]},
            "ideal": {"initial_mismatch_upper": "0", "round_mismatch_uppers": ["0", str(unit)]},
        } for tape in prices}

        def bound():
            return transfer["compute"](schedules, reviewed["per_tape"], 2, str(7 * unit), tapes)

        self.assertEqual(bound()["original_weighted_gap_upper"], "7/65536")
        schedules["first"]["real"]["round_mismatch_uppers"][0] = str(unit)
        repeated = bound()
        self.assertEqual(Fraction(repeated["per_tape"]["first"]["clipped_gap_upper"]), 8 * unit - unit**2)
        self.assertFalse(repeated["fits_original_weighted_target_conditionally"])

    def test_reject_substituted_selection_inputs(self):
        for name in (ARCHIVE + "/policy.json", ARCHIVE + "/summary.json",
                     NATIVE + "/build-evidence.json", NATIVE + "/host_capture.py"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "fixed profile input changed"):
                    select(lambda path: b"substituted" if path == name else read_local(path))

    def test_reject_substituted_client(self):
        with self.assertRaisesRegex(ValueError, "selected client"):
            select(lambda path: lzma.compress(b"substituted")
                   if path == NATIVE + "/nitro-client-x86.xz" else read_local(path))


if __name__ == "__main__":
    unittest.main()
