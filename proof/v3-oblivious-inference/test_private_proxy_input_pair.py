import json
import unittest
from private_proxy_input_pair import ARCHIVE,opening


class ProxyOpening(unittest.TestCase):
    def test_native_work_can_fall_anywhere_in_its_receipt_bracket(self):
        from private_proxy_input_pair import remaining_host_at_receipt
        self.assertEqual(remaining_host_at_receipt([100,120],[20,35]),[65,100])
        self.assertEqual(remaining_host_at_receipt([10,120],[20,35]),[0,100])
        with self.assertRaisesRegex(ValueError,"inconsistent"):
            remaining_host_at_receipt([10,19],[20,35])

    def test_measured_opening_and_substitutions(self):
        for arm in ("admitted","refused"):
            path=ARCHIVE/arm
            host=json.loads((path/"host.json").read_bytes())
            trace=json.loads((path/"host-lifecycle.json").read_bytes())
            value=opening(trace,host)
            self.assertEqual(value["proxy_tid"],host["input_proxy_tid"])
            self.assertGreater(value["launcher_tree_user_before_opening"][0],0)
            for key,bad,reason in (
                ("input_proxy_tid",host["host_lifecycle_root_tid"],"input proxy TID"),
                ("input_boundary","prepared-detached-v1","missing private input opening"),
                ("receipt_sweeps","unmarked","missing outer receipt markers"),
                ("before_request_tid",host["response_received_tid"],"receipt marker TID"),
                ("response_received_tid",host["before_request_tid"],"receipt marker TID"),
                ("final_cpu_pool","different","not restored"),
                ("caller_exit",1,"action or cleanup incomplete"),
            ):
                changed=dict(host)
                changed[key]=bad
                with self.subTest(arm=arm,key=key),self.assertRaisesRegex(ValueError,reason):
                    opening(trace,changed)


if __name__=="__main__":
    unittest.main()
