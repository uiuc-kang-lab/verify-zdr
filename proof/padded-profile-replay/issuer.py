"""Sign a live offer binding with the existing offline test CA and fixed test clock."""
from pathlib import Path
import os
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"ideal-attestation"))
import issuer_offer_origin_fixture as fixture

def issue(binding):
    if len(binding)!=32:
        raise ValueError("invalid test report-data width")
    ec=fixture.ec
    leaf_key=ec.derive_private_key(203,ec.SECP384R1())
    root=Path(os.environ["FIXTURE_ROOT"]).read_bytes()
    leaf=Path(os.environ["FIXTURE_LEAF"]).read_bytes()
    protected=bytes.fromhex("a1013822")
    payload=fixture.cbor({"module_id":"local origin fixture","timestamp":fixture.NOW*1000,"digest":"SHA384",
        "pcrs":{j:bytes([j+1])*48 for j in range(3)},"certificate":leaf,
        "cabundle":[root],"user_data":binding})
    signed=fixture.cbor(["Signature1",protected,b"",payload])
    rs=fixture.utils.decode_dss_signature(leaf_key.sign(signed,ec.ECDSA(fixture.hashes.SHA384())))
    return fixture.cbor([protected,{},payload,b"".join(v.to_bytes(48,"big") for v in rs)])

if __name__=="__main__":
    sys.stdout.buffer.write(issue(bytes.fromhex(sys.argv[1])))
