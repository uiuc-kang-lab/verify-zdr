"""Create only local, fixed test issuances. No hardware keys or remote service."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import sys

from cryptography import x509
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils
from cryptography.x509.oid import NameOID

NOW = 1_790_000_000


def header(major, n):
    if n < 24:
        return bytes([32*major+n])
    for i, size in enumerate((1, 2, 4, 8)):
        if n < 1 << (8*size):
            return bytes([32*major+24+i])+n.to_bytes(size,'big')
    raise ValueError(n)


def cbor(value):
    if isinstance(value, int):
        return header(0,value)
    if isinstance(value, (str,bytes)):
        raw = value.encode() if isinstance(value,str) else value
        return header(3 if isinstance(value,str) else 2,len(raw))+raw
    if isinstance(value, dict):
        return header(5,len(value))+b''.join(cbor(k)+cbor(v) for k,v in value.items())
    if isinstance(value, list):
        return header(4,len(value))+b''.join(map(cbor,value))
    raise ValueError(value)


def certificate(key,name,issuer,signer,ca):
    subject = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME,name)])
    build = (x509.CertificateBuilder().subject_name(subject).issuer_name(issuer or subject)
             .serial_number(1 if ca else 2).public_key(key.public_key())
             .not_valid_before(datetime.fromtimestamp(NOW-3600, timezone.utc))
             .not_valid_after(datetime.fromtimestamp(NOW+3600, timezone.utc))
             .add_extension(x509.BasicConstraints(ca,None),True)
             .add_extension(x509.KeyUsage(not ca,False,False,False,False,ca,False,None,None),True))
    return build.sign(signer, hashes.SHA384(), ecdsa_deterministic=True)


def prepare(path):
    rootkey = ec.derive_private_key(101,ec.SECP384R1())
    leafkey = ec.derive_private_key(203,ec.SECP384R1())
    root = certificate(rootkey,'FV test root',None,rootkey,True)
    leaf = certificate(leafkey,'FV test issuer',root.subject,rootkey,False)
    der = serialization.Encoding.DER
    (path/'root').write_bytes(root.public_bytes(der))
    (path/'leaf-point').write_bytes(leafkey.public_key().public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint))
    nonce = bytes([3])*32
    req,rsp = 257,4098
    cfg = sha256(b'confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256'
                 +req.to_bytes(4,'big')+rsp.to_bytes(4,'big')).digest()
    fields = bytes([4])*32+bytes([5])*32+bytes([6])*32+cfg
    deploy = sha256(b'zdr-tee/deployment-identity/v1\0'+fields).digest()
    for label,key_byte,delta in (('current',47,0),('reissued',47,1),('prior',35,0),('stale',47,-800_000)):
        key = bytes([key_byte])*32
        binding = sha256(b'confined-tee/attested-channel/v1\0Noise_NK_25519_ChaChaPoly_SHA256'+nonce+key+deploy).digest()
        payload = cbor({'module_id':'local origin fixture','timestamp':NOW*1000+delta,'digest':'SHA384',
                        'pcrs':{i:bytes([i+1])*48 for i in range(3)},'certificate':leaf.public_bytes(der),
                        'cabundle':[root.public_bytes(der)],'user_data':binding})
        protected = bytes.fromhex('a1013822')
        signature = leafkey.sign(cbor(['Signature1',protected,b'',payload]),ec.ECDSA(hashes.SHA384(),deterministic_signing=True))
        r,s = utils.decode_dss_signature(signature)
        evidence = cbor([protected,{},payload,r.to_bytes(48,'big')+s.to_bytes(48,'big')])
        wire = b'ZTO1'+key+fields+req.to_bytes(4,'big')+rsp.to_bytes(4,'big')+len(evidence).to_bytes(4,'big')+evidence
        (path/label).write_bytes(wire)
    (path/'measurement').write_bytes(sha256(b'confined-nitro/pcr012/v1\0'+b''.join(bytes([i+1])*48 for i in range(3))).digest())


def verify(key,digest,signature):
    k = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP384R1(),bytes.fromhex(key))
    sig = bytes.fromhex(signature)
    try:
        k.verify(utils.encode_dss_signature(int.from_bytes(sig[:48],'big'),int.from_bytes(sig[48:],'big')),
                 bytes.fromhex(digest),ec.ECDSA(utils.Prehashed(hashes.SHA384())))
    except InvalidSignature:
        return False
    return True


if __name__=='__main__':
    if sys.argv[1]=='verify':
        sys.exit(0 if verify(*sys.argv[2:]) else 1)
    prepare(Path(sys.argv[1]))
