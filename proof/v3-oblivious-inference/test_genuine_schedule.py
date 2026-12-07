"""Independently expand the Verus expression at every enrolled instruction offset."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import unittest

from check_genuine_schedule import verify_table


class GenuineSchedule(unittest.TestCase):
    def test_every_pc_in_the_verus_table(self):
        table = Path(__file__).with_name("genuine_pc_table.rs").read_text()
        arrays = {name:[int(pc,16) for pc in re.findall(r"0x([0-9a-f]+)u64",body)]
                  for name,body in re.findall(r"spec fn (block_\d+)\(j:int\)->u64 \{ seq!\[([^\]]*)",table)}
        wipe_steps = [(int(a,16),int(b,16)) for _,b,a in re.findall(
            r"if phase==(\d+) \{ if second \{ (0x[0-9a-f]+) \} else \{ (0x[0-9a-f]+) \} \}",table)]
        sequence = []
        for low, high, expression in re.findall(r"if (\d+)<=i<(\d+) \{ ([^}]+) \} else",table):
            self.assertEqual(int(low),len(sequence))
            if expression.startswith("bounded("):
                m = re.fullmatch(r"bounded\((block_\d+)\(\(i-(\d+)\)%(\d+)\),(0x[0-9a-f]+),(0x[0-9a-f]+)\)",expression)
                self.assertIsNotNone(m)
                name,origin,width,first,last=m.groups()
                pcs=arrays[name]
                self.assertEqual(len(pcs),int(width))
                self.assertTrue(all(int(first,16)<=pc<=int(last,16) for pc in pcs))
                sequence.extend(pcs[(i-int(origin))%int(width)] for i in range(int(low),int(high)))
            elif expression.startswith("wipe_pc"):
                m=re.fullmatch(r"wipe_pc\((true|false),\(i-(\d+)\)%7\)",expression)
                steps=[row[int(m[1]=="true")] for row in wipe_steps]
                sequence.extend(steps[(i-int(m[2]))%7] for i in range(int(low),int(high)))
            else:
                sequence.extend([int(expression.removesuffix("u64"),16)]*(int(high)-int(low)))
        sites = re.findall(r"if site==(0x[0-9a-f]+) \{ Some\((\d+)\) \}",table)
        self.assertEqual(len(sites),14)
        for encoded,offset in sites:
            self.assertEqual([i+1 for i,pc in enumerate(sequence) if pc==int(encoded,16)],[int(offset)])
        self.assertEqual(len(sequence),4982)
        self.assertEqual(sha256(struct.pack("<4982Q",*sequence)).hexdigest(),
                         "08c6c5b7cc23e32af0b34bbc3781be02bdbaf7f0e5cce1dc85e3e1b0c96a77e4")
        for side,base in enumerate((1167,3129)):
            for phase,row in enumerate(wipe_steps):
                hits=[i for i,site in enumerate(sequence) if site==row[side]]
                self.assertEqual(hits,list(range(base+phase,base+1841,7)))
        verify_table(sequence)
        sequence[5],sequence[6] = sequence[6],sequence[5]
        with self.assertRaisesRegex(ValueError,"Verus PC table differs"):
            verify_table(sequence)
