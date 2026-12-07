import unittest

from check_offer_binding import sampled_second


class ClockTraceTests(unittest.TestCase):
    def test_requires_one_successful_return_from_the_selected_client(self):
        trace = ("# probe: p:v3clock_" + "a" * 32 + "/clock_return /tmp/nitro-client:0xa7cd86 "
                 "tag=%ax:u64 second=%dx:u64\n"
                 "# entries-in-buffer/entries-written: 1/1   #P:62\n"
                 " nitro-client-321 [013] DBZff 123.456: clock_return: (0xfee) tag=1 second=100\n")
        self.assertEqual(sampled_second(trace, 321), 100)
        for original, replacement in (("client-321", "client-320"), ("tag=1", "tag=0"),
                                      ("1/1 ", "1/2 "), ("0xa7cd86", "0xa7cd85"),
                                      ("%dx:u64", "%ax:u64")):
            with self.subTest(replacement=replacement), self.assertRaises(AssertionError):
                sampled_second(trace.replace(original, replacement), 321)
        with self.assertRaises(ValueError):
            sampled_second(trace + trace.splitlines()[-1], 321)
