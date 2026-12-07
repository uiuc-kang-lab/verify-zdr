import hashlib
import json
import unittest

import padded_qualification as padded
import qualify_client_session as legacy


class Profiles(unittest.TestCase):
    def setUp(self):
        self.hashes = {name: ch * 64 for name, ch in [('executable_sha256', '1'), ('model_sha256', '2'), ('tokenizer_sha256', '3')]}
        self.policy = json.dumps({'manifest': self.hashes}).encode()
        self.selected = {'service': {'sha256': self.hashes['executable_sha256']}, 'model': {'sha256': self.hashes['model_sha256']},
                         'tokenizer_sha256': self.hashes['tokenizer_sha256'], 'pcrs': {f'PCR{i}': 'ab'*48 for i in range(3)}}
        self.selected['eif_byte_measurements'] = {'bootstrap_components': {'kernel': {}},
            'customer_ramdisk_files': {'rootfs/service': self.selected['service'], 'rootfs/model.bf16': self.selected['model']},
            'measurements': self.selected['pcrs']}
        self.selected['eif'] = {}
        self.challenge = bytes(range(32))
        self.stock_domain = bytes.fromhex('8a97e07106ba1940c73ef83196df2fd46027ad21de00b7ccf4154c243ef39075')

    def offer(self, tag):
        fields = b''.join(bytes.fromhex(h) for h in self.hashes.values())
        return b'ZTO1' + b'k'*32 + fields + tag + b''.join(n.to_bytes(4,'big') for n in padded.LIMITS) + b'\x00\x00\x00\x01x'

    def test_crossed_offers(self):
        self.assertEqual(padded.CONFIGURATION.hex(),'eb99358663ba7e8e57740a918ed808a601b0ae115533b118ce34e8b8ab151eb7')
        padded.check_identity(self.policy,self.offer(padded.CONFIGURATION))
        legacy.measured_offer(self.selected,self.challenge,self.offer(self.stock_domain))
        with self.assertRaises(ValueError):
            padded.check_identity(self.policy,self.offer(self.stock_domain))
        with self.assertRaises(ValueError):
            legacy.measured_offer(self.selected,self.challenge,self.offer(padded.CONFIGURATION))

    def test_frames(self):
        offer = self.offer(padded.CONFIGURATION)
        response = bytes(61470)
        pieces = [self.challenge,offer,bytes(48),bytes(48),bytes(16421),response,hashlib.sha256(response).digest()]
        wire = lambda frames: b''.join(len(b).to_bytes(4,'big') + b for b in frames)
        self.assertEqual(padded.check_frames(wire(pieces),self.challenge,offer)['request'],16421)
        for index, replacement in [(4,bytes(47)),(5,bytes(61466)),(6,bytes(32))]:
            bad = pieces.copy()
            bad[index] = replacement
            with self.assertRaises(ValueError):
                padded.check_frames(wire(bad),self.challenge,offer)
        for bad in [wire(pieces)[:-1],wire(pieces)+b'x']:
            with self.assertRaises(ValueError):
                padded.check_frames(bad,self.challenge,offer)
        with self.assertRaises(ValueError):
            legacy.check_lengths(list(map(len,pieces)),14,16)


if __name__=='__main__':
    unittest.main()
