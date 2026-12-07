"""Check framed census evidence and refuse incomplete signed comparisons."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import startup_census as census


def wrapped(class_code):
    # A complete helper ends at the unique read-of-stdin boundary. An
    # incomplete helper may record zero syscalls before the platform refusal.
    inner = bytearray(4112)
    inner[:4] = b"PCS1"
    if class_code == 0:
        inner[7] = 2
        inner[16:24] = bytes.fromhex("0142080100000102")
    else:
        inner[4] = 1
    return b"V3CR0001" + bytes([class_code]) + (4112).to_bytes(4,"big") + inner


def frame(blob):
    return len(blob).to_bytes(4,"big") + blob


def flip(data, offset):
    result = bytearray(data)
    result[offset] ^= 1
    return bytes(result)


class CensusFraming(unittest.TestCase):
    def test_exact_layout_and_limits(self):
        for i,label in enumerate(("complete","incomplete","incomplete-no-offer")):
            body=wrapped(i)
            self.assertEqual(len(body),4125)
            for width in (1,16384):
                data=frame(body)+frame(bytes(width))
                self.assertEqual(census.unpack(data),body)
                self.assertEqual(census.status(census.unpack(data)),label)

    def test_truncation_lengths_and_trailing_bytes(self):
        body=wrapped(0)
        data=frame(body)+frame(b"signed")
        for length in (0,1,3,4,4+4124,4+4125,7+4125,len(data)-1):
            with self.subTest(length=length), self.assertRaises(ValueError):
                census.unpack(data[:length])
        for bad in (frame(body[:-1])+frame(b"x"),frame(body+b"x")+frame(b"x"),frame(body)+frame(b""),
                    frame(body)+frame(bytes(16385)),data+b"x",data+data,data[:4129]+b"\xff"*4+b"x"):
            with self.subTest(length=len(bad)), self.assertRaises(ValueError):
                census.unpack(bad)

    def test_report_magic_class_and_inner_extent(self):
        body=wrapped(1)
        for bad in (body[1:],body+b"x",flip(body,0),body[:8]+b"\x03"+body[9:],flip(body,12),flip(body,13)):
            with self.subTest(header=bad[:17]), self.assertRaises(ValueError):
                census.status(bad)

    def test_complete_inventory_boundary(self):
        valid=wrapped(0)
        self.assertEqual(census.inventory(valid)["events"],2)
        for name,offset in (("exec_syscall",13+17),("terminal_descriptor",13+22),
                            ("terminal_outcome",13+23),("padding",13+25)):
            with self.subTest(name=name), self.assertRaises(ValueError):
                census.inventory(flip(valid,offset))
        extra=bytearray(valid)
        extra[13+7]=3
        extra[13+20:13+28]=bytes.fromhex("0000010100000102")
        with self.assertRaises(ValueError):
            census.inventory(bytes(extra))

    def test_live_frame_reader_and_failure_class(self):
        class Fragmented:
            def __init__(self,data):
                self.data=data
                self.request=b""

            def sendall(self,data):
                self.request+=data

            def recv(self,length):
                take=min(3,length)
                chunk,self.data=self.data[:take],self.data[take:]
                return chunk

        nonce=bytes(range(32))
        with tempfile.TemporaryDirectory() as tmp:
            work=Path(tmp)
            enrollment=work/"enrollment.json"
            enrollment.write_text("{}")
            for kind in (0,1,2):
                body=wrapped(kind)
                reply=frame(body)+frame(b"public-evidence")
                for damaged in (None,"trailing","truncated"):
                    payload=reply if damaged is None else (reply+b"x" if damaged=="trailing" else reply[:-1])
                    stream=Fragmented(payload)
                    out=work/f"{kind}-{damaged}"
                    out.mkdir()
                    def session(service,guest,identity,extra,mib,directory,timeout,metadata,port,exchange):
                        self.assertEqual((directory,mib,port),(out,512,5122))
                        self.assertEqual(metadata,{"selector":1,"public_challenge":nonce.hex()})
                        self.assertEqual(exchange(stream,out,metadata),kind!=2)
                    with self.subTest(kind=kind,damaged=damaged), patch.object(census,"PIN",enrollment), \
                            patch.object(census,"run_exchange",session):
                        if damaged:
                            with self.assertRaises(ValueError):
                                census.collect("service","guest",{},set(),1,out,nonce,5)
                            self.assertFalse((out/"reply.bin").exists())
                        else:
                            census.collect("service","guest",{},set(),1,out,nonce,5)
                            self.assertEqual((out/"reply.bin").read_bytes(),reply)
                        self.assertEqual(stream.request,nonce+b"\x01")

    def test_either_incomplete_arm_blocks_complete_pair(self):
        for status in ("incomplete","incomplete-no-offer"):
            for position in (0,1):
                summaries=[{"status":"complete"},{"status":"complete"}]
                summaries[position]={"status":status}
                with self.subTest(status=status,position=position), patch.object(census,"verify",side_effect=summaries):
                    with self.assertRaisesRegex(ValueError,"incomplete startup census"):
                        census.verify_pair(Path("."),Path("census-verifier"),Path("offer-verifier"))


@unittest.skipUnless(os.environ.get("V3_CENSUS_VERIFIER") and os.environ.get("V3_OFFER_VERIFIER"),
                     "set V3_CENSUS_VERIFIER and V3_OFFER_VERIFIER for signed startup census replay")
class SignedCensus(unittest.TestCase):
    def test_two_enrolled_signed_arms_and_substitutions(self):
        archive=Path(os.environ.get("V3_CENSUS_RUNS",str(census.PIN.parent)))
        verifier=Path(os.environ["V3_CENSUS_VERIFIER"]).resolve()
        service_verifier=Path(os.environ["V3_OFFER_VERIFIER"]).resolve()
        pair=census.verify_pair(archive,verifier,service_verifier)
        for expected,arm in enumerate(("admitted","refused")):
            run=archive/arm
            host=json.loads((run/"host.json").read_bytes())
            retained=run/"request.hex"
            if not retained.exists():
                retained=archive/f"{arm}.request.hex"
            challenge=bytes.fromhex(retained.read_text().strip())
            verified=pair[arm]
            self.assertEqual((verified["public_challenge"],verified["selector"]),(challenge.hex(),expected))
            self.assertEqual(verified["status"],"complete")
            self.assertEqual(verified["inventory"]["events"],73)
            self.assertEqual(verified["inventory"]["event_sha256"],
                             "d69be83328248a81959caf01aae5dd45b7250b0923c27941a88788a48f295678")
            reply=(run/"reply.bin").read_bytes()
            body=census.unpack(reply)
            pcrs=verified["guest_pcrs"]
            args=[str(verifier),*[pcrs[f"PCR{i}"] for i in range(3)],challenge.hex(),str(expected),
                  str(host["completion_observed_at"])]
            args += [(run/"service-challenge.bin").read_bytes().hex(),str(run/"service-offer.bin")]
            with tempfile.TemporaryDirectory() as tmp:
                def rejected(label, argv, payload):
                    with self.subTest(arm=arm,mutation=label):
                        r=subprocess.run(argv,input=payload,capture_output=True,timeout=30)
                        self.assertNotEqual(r.returncode,0)
                        self.assertEqual(r.stdout,b"")
                for name,index,value in (("guest_pcr",1,flip(bytes.fromhex(args[1]),0).hex()),
                        ("challenge",4,flip(challenge,0).hex()),("selector",5,str(1-expected)),
                        ("observation_time",6,"1")):
                    argv=list(args)
                    argv[index]=value
                    rejected(name,argv,reply)
                # Flip a report diagnostic integer; the altered report still
                # has identical lengths/classes and reaches signature binding.
                for name,altered in (("report",flip(reply,4+13+8)),("signature",flip(reply,-1)),
                                     ("trailing",reply+b"x"),("truncated",reply[:-1])):
                    rejected(name,args,altered)
                altered=Path(tmp)/"offer.bin"
                altered.write_bytes(flip((run/"service-offer.bin").read_bytes(),-1))
                rejected("service_offer",[*args[:-1],str(altered)],reply)
                rejected("service_nonce",[*args[:-2],flip(bytes.fromhex(args[-2]),0).hex(),args[-1]],reply)
            self.assertEqual(verified["verified_report"]["status"],census.status(body))


@unittest.skipUnless(os.environ.get("V3_CENSUS_HISTORICAL_VERIFIER") and os.environ.get("V3_OFFER_VERIFIER"),
                     "set V3_CENSUS_HISTORICAL_VERIFIER and V3_OFFER_VERIFIER for the first signed attempt")
class HistoricalCensus(unittest.TestCase):
    def test_historical_incomplete_and_guest_substitution(self):
        arm=census.PIN.parent/"attempts"/"1"/"admitted"
        verifier=Path(os.environ["V3_CENSUS_HISTORICAL_VERIFIER"]).resolve()
        service=Path(os.environ["V3_OFFER_VERIFIER"]).resolve()
        request=(bytes.fromhex((arm/"request.hex").read_text().strip()),0)
        old=census.verify(arm,verifier,service,expected=request,historical=True)
        self.assertEqual(old["status"],"incomplete")
        self.assertEqual(old["inventory"]["events"],51)
        self.assertEqual(old["inventory"]["stopping_syscall"],257)
        self.assertEqual(old["report_sha256"],"db3e679054c85b89f21c27549ebea91e07a673252717090564c8082e6bcca9a9")
        # An authentic older receipt cannot be used as the current guest's
        # receipt, even with the authentic old verifier and same caller nonce.
        with self.assertRaisesRegex(ValueError,"different guest enrollment"):
            census.verify(arm,verifier,service,expected=request)
        # Re-label the original signed bytes with the new PCRs at the native
        # quote-verifier boundary as well, bypassing the JSON identity check.
        new=json.loads(census.PIN.read_bytes())["pcrs"]
        self.assertNotEqual(new,old["guest_pcrs"])
        host=json.loads((arm/"host.json").read_bytes())
        args=[verifier,*[new[f"PCR{i}"] for i in range(3)],request[0].hex(),"0",
              str(host["completion_observed_at"]),(arm/"service-challenge.bin").read_bytes().hex(),arm/"service-offer.bin"]
        r=subprocess.run(args,input=(arm/"reply.bin").read_bytes(),capture_output=True,timeout=30)
        self.assertNotEqual(r.returncode,0)
        self.assertEqual(r.stdout,b"")
