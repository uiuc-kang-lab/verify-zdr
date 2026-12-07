"""Semantic counterfactuals over local decoded words, without executing init."""
from copy import copy
from struct import pack, unpack
from image import main_graph, require
from machine import symbolic, path_shapes


def arm_controls(elf):
    def relative(pc, dst):
        return 0x14000000 | (((dst-pc)//4) & 0x03ffffff)

    def tb_target(word, pc, dst):
        return (word & ~(0x3fff << 5)) | ((((dst-pc)//4) & 0x3fff) << 5)

    cases = [
        ('second_fork_after_reboot', 0x410738, lambda w: relative(0x410738, 0x4106d4),
         main_graph, 'refork possible'),
        ('accept_unrelated_child', 0x4106f8, lambda w: w ^ 1,
         symbolic, 'wait_for_original_pid'),
        ('retry_negative_wait', 0x4106f0, lambda w: tb_target(w, 0x4106f0, 0x4106e8),
         symbolic, 'negative_wait_is_fatal'),
        ('ignore_nonzero_exit_byte', 0x41070c, lambda w: 0xd503201f,
         symbolic, 'status_exit_byte'),
        ('change_linux_restart_command', 0x410714, lambda w: w ^ (1 << 5),
         symbolic, 'reboot_linux_x2'),
        ('replace_exec_environment_with_argv', 0x4107a8, lambda w: (w & ~(31 << 16)) | (25 << 16),
         symbolic, 'child_execvpe_x2'),
        ('keep_line_delimiter', 0x410ca0, lambda w: 0xd503201f,
         path_shapes, 'wrong ordinary /cmd vector'),
    ]
    rejected = {}
    for name, pc, convert, check, diagnostic in cases:
        altered = copy(elf)
        before = unpack('<I', elf.read(pc, 4))[0]
        after = convert(before)
        require(before != after, 'ineffective control')
        def read(addr, size):
            return pack('<I', after) if (addr, size) == (pc, 4) else elf.read(addr, size)
        altered.read = read
        try:
            check(altered)
        except ValueError as error:
            require(diagnostic in str(error), 'unrelated diagnostic: ' + str(error))
            rejected[name] = {'pc': hex(pc), 'check': str(error)}
        else:
            raise ValueError('accepted binary control: ' + name)
    return rejected
