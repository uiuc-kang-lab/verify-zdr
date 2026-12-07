import os
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest


class PrivateCompletion(unittest.TestCase):
    @unittest.skipUnless(os.getenv("V3_PRIVATE_COMPLETION_ORIGIN"),"set enrolled signed-completion origin")
    def test_native_custody_and_epoch_mutations(self):
        from check_private_completion_order import check,check_body
        origin=Path(os.environ["V3_PRIVATE_COMPLETION_ORIGIN"])
        check(origin)
        raw=origin.read_bytes()
        phoff,=struct.unpack_from("<Q",raw,32)
        step,count=struct.unpack_from("<HH",raw,54)
        with TemporaryDirectory() as tmp:
            dst=Path(tmp)/"origin"
            for pc,original,changed in [(0x1a069e,"448964243c","4489642438"),
                                         (0x1afe1e,"488d5320","488d5328")]:
                for i in range(count):
                    kind,flags,offset,va,_,size=struct.unpack_from("<IIQQQQ",raw,phoff+i*step)
                    if kind==1 and flags&1 and va<=pc<va+size:
                        at=offset+pc-va
                        break
                else:
                    self.fail("instruction outside executable segment")
                old,new=bytes.fromhex(original),bytes.fromhex(changed)
                self.assertEqual(raw[at:at+len(old)],old)
                dst.write_bytes(raw[:at]+new+raw[at+len(old):])
                with self.assertRaisesRegex(ValueError,"unexpected instruction"):
                    check_body(dst)

    @unittest.skipUnless(all(os.getenv(k) for k in ("V3_PRIVATE_COMPLETION_OFFER_VERIFIER",
        "V3_PRIVATE_COMPLETION_VERIFIER","V3_PRIVATE_COMPLETION_SERVICE_VERIFIER")), "set both guest verifiers and the completion verifier")
    def test_archived_signed_pair(self):
        from private_completion_hardware import both,ARCHIVE
        rows=both(ARCHIVE,*[Path(os.environ[k]) for k in ("V3_PRIVATE_COMPLETION_OFFER_VERIFIER",
            "V3_PRIVATE_COMPLETION_SERVICE_VERIFIER","V3_PRIVATE_COMPLETION_VERIFIER")])
        self.assertTrue(all(row["caller_observed_success"] for row in rows))
