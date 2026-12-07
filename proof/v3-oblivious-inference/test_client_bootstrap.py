"""Retain negative controls for the syscall boundary of the enrolled client."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_client_bootstrap import audit, check, classify_trace, trace_prefix
from test_recipient_ack_io import change_instruction


class Bootstrap(unittest.TestCase):
    def test_reject_additional_descriptor_access(self):
        with self.assertRaisesRegex(ValueError,"unexpected descriptor data access"):
            classify_trace(['execve("/guest/client", [], []) = 0',
                            'read(0<pipe:[123]>, "x", 1) = 1'],"/policy")
        with self.assertRaisesRegex(ValueError,"unexpected file-backed mapping"):
            classify_trace(['mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, 0, 0) = 0x400000'],"/policy")

    @unittest.skipUnless(os.getenv("V3_BOOTSTRAP_CLIENT"), "set V3_BOOTSTRAP_CLIENT")
    def test_pinned_prefix_and_syscall_mutation(self):
        image=Path(os.environ["V3_BOOTSTRAP_CLIENT"])
        result=check(image)
        self.assertEqual(result["reachable_instruction_sites"],201)
        self.assertEqual(result["syscalls"],[])
        with TemporaryDirectory() as tmp:
            changed=Path(tmp)/"modified-client"
            change_instruction(image,0xd6b667,bytes.fromhex("660f1f840000000000"),
                               bytes.fromhex("0f0590909090909090"),changed)
            with self.assertRaisesRegex(ValueError,"unexpected startup instruction d6b667 syscall"):
                audit(changed)

    @unittest.skipUnless(os.getenv("V3_BOOTSTRAP_CLIENT"), "set V3_BOOTSTRAP_CLIENT")
    def test_normal_host_syscall_inventory(self):
        image=Path(os.environ["V3_BOOTSTRAP_CLIENT"])
        check(image)
        for inventory in trace_prefix(image):
            self.assertEqual(inventory[0],"execve")
            self.assertEqual(inventory[-1],"openat")
