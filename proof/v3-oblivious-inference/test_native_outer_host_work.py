import unittest
from private_detached_completion_pair import native_subsets


class RelaySubsets(unittest.TestCase):
    def test_disjoint_full_helpers_and_byte_price(self):
        outer=dict(helper_instructions=200,helper_at_signed_receipt_given_order=[80,131])
        inner=dict(helper_instructions=50)
        roles=dict(launcher=[600,620],service_proxy=[80,90],manager=[0,10])
        result=native_subsets(outer,inner,roles)
        self.assertEqual(result["complete_helpers"],250)
        self.assertEqual(result["launcher_outside_both_helpers"],[430,470])
        with self.assertRaisesRegex(ValueError,"exceeds"):
            native_subsets(outer,dict(helper_instructions=81),roles)
        with self.assertRaisesRegex(ValueError,"receipt price"):
            native_subsets(dict(outer,helper_at_signed_receipt_given_order=[80,132]),inner,roles)


if __name__=="__main__":
    unittest.main()
