import copy
import json
import os
from pathlib import Path
import unittest

from check_recipient_completion_order import Routine
from service_exchange_floor import caller, costs, native, HERE


class ServiceExchangeFloor(unittest.TestCase):
    def test_every_record_width(self):
        codec=json.loads((HERE/"noise-transport-codec-evidence.json").read_bytes())["service"]
        providers=json.loads((HERE/"noise-aead-count-evidence.json").read_bytes())["service"]["widths"]
        minima,minimum=costs(codec,providers)
        self.assertEqual((minima[0],minima[-1],min(minima),minimum),(17,17,11,6164))
        damaged=copy.deepcopy(codec)
        damaged["send"]["10"]["libc"]=[["memset",30,0],["memcpy",26,4]]
        with self.assertRaisesRegex(ValueError,"packing operands"):
            costs(damaged,providers)

    @unittest.skipUnless(os.getenv("V3_SERVICE_ELF"),"set the enrolled V3_SERVICE_ELF")
    def test_enrolled_call_graph_and_mutation(self):
        elf=Path(os.environ["V3_SERVICE_ELF"])
        self.assertEqual(native(elf),dict(request_open=38781,open_call=1,caller=80,response_seal=6164,service_floor=45026))
        routine=Routine(elf,0x1fde0,0x1242)
        # Give the error arm a direct route to the response seal.
        routine.edges[0x20b2b].add(0x20e93)
        with self.assertRaisesRegex(ValueError,"bypassed successful open"):
            caller(routine)

    @unittest.skipUnless(all(os.getenv(key) for key in
                         ("V3_BOUND_RECIPIENT_VERIFIER","V3_OFFER_VERIFIER","V3_ACK_ORIGIN",
                          "V3_BOOTSTRAP_CLIENT","V3_SERVICE_ELF")),"set signed sweep and native executable paths")
    def test_signed_swept_pair(self):
        from service_exchange_floor import certified
        actual=certified(HERE/"recipient-pair-v2-byte-relay/swept",HERE/"recipient-pair-v2-fixture/guest-image.json",
                         *(Path(os.environ[k]) for k in ("V3_BOUND_RECIPIENT_VERIFIER","V3_OFFER_VERIFIER",
                                                        "V3_ACK_ORIGIN","V3_BOOTSTRAP_CLIENT","V3_SERVICE_ELF")))
        for arm,expected in (("admitted",7028336),("refused",7027370)):
            self.assertEqual(actual[arm]["physical_conditional_floor"],expected)
            self.assertEqual(actual[arm]["service_abi_floor"],45026)
