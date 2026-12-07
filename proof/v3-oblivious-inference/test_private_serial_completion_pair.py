import unittest
from unittest.mock import patch

from private_serial_completion_pair import PROFILE, proxy_phases


class SerialPhaseCounts(unittest.TestCase):
    def test_byte_landmarks_at_causal_boundaries(self):
        from private_fixed_relay import read_frame_after_first,write_request_with_last_cut
        payload=bytes(range(154))
        wire=len(payload).to_bytes(4,"big")+payload
        consumed=[]
        written=bytearray()
        class Reader:
            def recv_into(self,view):
                view[0]=wire[len(consumed)]
                consumed.append(view[0])
                return 1
        class Writer:
            def send(self,view):
                written.extend(view)
                return len(view)
        self.assertEqual(read_frame_after_first(Reader(),154,154,lambda:self.assertEqual(consumed,[wire[0]])),payload)
        write_request_with_last_cut(Writer(),payload,lambda:self.assertEqual(written,wire[:-1]))
        self.assertEqual(written,wire)

    def test_interval_attribution_and_child_rejection(self):
        tasks = {
            1: {"tid":51,"parent":0}, 2: {"tid":52,"parent":1}, 3: {"tid":53,"parent":1},
            4: {"tid":54,"parent":1}, 5: {"tid":55,"parent":1}, 6: {"tid":56,"parent":1}, 7: {"tid":57,"parent":1},
        }
        host = dict(input_proxy_tid=52,recipient_teardown_cli_pid=57,service_relay_profile=PROFILE)
        opening = dict(birth=2,before_request_birth=3,after_response_birth=6,
                       before_last_request_birth=4,first_response_byte_birth=5)
        def sample(record,current,birth):
            value = (birth-2)*12
            return {1:(value,value),2:(value,value+1)}
        with patch("private_serial_completion_pair.replay",return_value=tasks), \
                patch("private_serial_completion_pair.cut",sample):
            result = proxy_phases(host,{},opening)
            self.assertEqual(result["proxy_at_signed_receipt"],[11,49])
            self.assertEqual(result["phases"]["request_to_response"],
                             dict(service_proxy=[35,37],whole_launcher=[71,73]))
            self.assertEqual(result["proxy_at_signed_receipt_from_bytes"],[23,37])
            self.assertEqual(result["service_wire_bytes_after_offer"],1275)
            tasks[3]["parent"] = 2
            with self.assertRaisesRegex(ValueError,"has a child"):
                proxy_phases(host,{},opening)
            from native_serial_bytes import PROFILE as native
            for reported,requested in (("threaded",PROFILE),(PROFILE,native),(native,PROFILE),("other","other")):
                with self.subTest(reported=reported,requested=requested), self.assertRaisesRegex(ValueError,"wrong inner"):
                    proxy_phases(dict(host,service_relay_profile=reported),{},opening,profile=requested)


if __name__=="__main__":
    unittest.main()
