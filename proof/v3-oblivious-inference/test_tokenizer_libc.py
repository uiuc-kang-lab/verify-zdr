"""Regression controls for the tokenizer's linked byte-routine trace analysis."""
import unittest

from check_tokenizer_libc import trace_check


def audit(*listing):
    body = {i:(i+1,op) for i,op in enumerate(listing)}
    return trace_check(body,[0],{},{})


class LibraryTraceTest(unittest.TestCase):
    def test_payload_may_be_copied(self):
        self.assertEqual(audit("mov (%rsi),%rax","mov %rax,(%rdi)","ret"),3)

    def test_branch_or_address_cannot_consume_payload(self):
        with self.assertRaisesRegex(ValueError, "branch|jne"):
            audit("cmp (%rsi),%rax","jne 3","ret","ret")
        with self.assertRaisesRegex(ValueError, "mov"):
            audit("mov (%rsi),%rax","mov (%rdi,%rax,1),%xmm0","ret")

    def test_branch_facts_must_hold_on_both_predecessors(self):
        with self.assertRaisesRegex(ValueError, "mov"):
            audit("test %rdx,%rdx","je 4","mov (%rsi),%rax","jmp 5","mov %rdx,%rax",
                  "mov (%rdi,%rax,1),%xmm0","ret")

    def test_partial_write_cannot_recover_a_private_address(self):
        with self.assertRaisesRegex(ValueError, "mov"):
            audit("mov (%rsi),%rax","mov $0x0,%al","mov (%rax),%xmm0","ret")

    def test_mask_and_repeated_copy_count_are_observable(self):
        with self.assertRaisesRegex(ValueError, "kmovq"):
            audit("mov (%rsi),%rax","kmovq %rax,%k1","vmovdqu8 %zmm1,(%rdi){%k1}","ret")
        with self.assertRaisesRegex(ValueError, "rep"):
            audit("mov (%rsi),%rcx","rep movsb %ds:(%rsi),%es:(%rdi)","ret")
