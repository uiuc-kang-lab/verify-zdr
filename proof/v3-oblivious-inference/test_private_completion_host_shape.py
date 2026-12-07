import tempfile
import unittest
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch
from private_completion_host_shape import FIELDS,frame_reads,shape


class CompletionReader(unittest.TestCase):
    def test_both_permitted_grants(self):
        data=bytes(range(251))*65+bytes(130)
        self.assertEqual(len(data),16445)
        self.assertEqual(frame_reads(data,16445,16445),[2,16449])
        for invalid in (data[:-1],data+b"x"):
            with self.assertRaisesRegex(ValueError,"protocol bounds"):
                frame_reads(invalid,16445,16445)

    def test_native_price_on_verified_wire_widths(self):
        from private_fixed_relay import NATIVE_PROFILE
        import json
        root=Path(__file__).with_name("serial-service-fixture")
        arm="admitted"
        digest=json.loads((root/"verified.json").read_text())["arms"][arm]["signed_action"]["ingress_wire_sha256"]
        offer=(root/arm/"origin-offer.bin").stat().st_size
        for marked in (False,True):
            result=shape(root/arm,digest,NATIVE_PROFILE,byte_cuts=marked)
            self.assertEqual(result["helper_instructions"],672110+40*offer+60*marked)
            self.assertEqual(result["native_invocations"],21+2*marked)
            if marked:
                self.assertEqual(result["helper_at_signed_receipt_given_order"],
                                 [12546+40*offer,12597+40*offer])
            else:
                self.assertNotIn("helper_at_signed_receipt_given_order",result)

    def test_changed_profile_fails(self):
        from private_completion_host_shape import validate_profile
        changed=list(FIELDS)
        changed[4]=("caller","request",155,155)
        with patch("private_completion_host_shape.FIELDS",changed),self.assertRaisesRegex(ValueError,"formal profile"):
            validate_profile()

    def test_verified_flights(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)
            digest=sha256()
            for _,name,lo,_ in FIELDS:
                data=bytes([127])*lo
                (path/f"{name}.bin").write_bytes(data)
                digest.update(lo.to_bytes(4,"big")+data)
            report=shape(path,digest.hexdigest())
            self.assertEqual(report["successful_framed_recv"],[14,16964])
            self.assertEqual((report["successful_framed_sendall"],report["successful_final_eof_recv"]),(7,2))
            from private_fixed_relay import PROFILE
            fixed=shape(path,digest.hexdigest(),PROFILE)
            self.assertEqual(fixed["successful_framed_recv"],[16964,16964])
            self.assertEqual((fixed["successful_framed_sendall"],fixed["successful_single_byte_send"]),(0,16964))
            with self.assertRaisesRegex(ValueError,"unrecognized ingress relay"):
                shape(path,digest.hexdigest(),"unknown")
            (path/"request.bin").write_bytes(bytes(154))
            with self.assertRaisesRegex(ValueError,"verified action"):
                shape(path,digest.hexdigest())


if __name__=="__main__":
    unittest.main()
