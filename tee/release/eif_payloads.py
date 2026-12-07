"""Check selected signed application files in the Nitro CLI two-ramdisk profile."""
import hashlib
import re
import stat

FIELDS = re.compile(rb'[0-9a-fA-F]{104}')
ARTIFACTS = ('service', 'model.bf16', 'deployment.json', 'MODEL-LICENSE')
COMMAND = b'/service\n'
BOOT_FILES = ('init', 'nsm.ko')


def record(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def check_padding(stream, count):
    if any(stream.read(count)):
        raise ValueError('nonzero newc padding')


def pathname(raw, directory):
    if not raw.endswith(b'\0') or b'\0' in raw[:-1]:
        raise ValueError('invalid newc filename')
    name = raw[:-1].decode('utf-8')
    if directory and name in ('.', './'):
        return '.'
    name = name.removeprefix('./')
    if directory:
        name = name.removesuffix('/')
    if any(part in ('', '.', '..') for part in name.split('/')):
        raise ValueError('ambiguous newc path')
    return name


def check_ramdisk(stream, index, artifacts, bootstrap_profile=None):
    """Consume one uncompressed newc archive, including its complete trailing padding."""
    if index not in (0, 1):
        raise ValueError('expected exactly one bootstrap and one customer ramdisk')
    if index == 1:
        expected = {'rootfs/' + name: artifacts['image/' + name] for name in ARTIFACTS}
        expected['cmd'] = record(COMMAND)
        protected = set(expected) | {'env'}
    else:
        expected = {name: bootstrap_profile[name] for name in BOOT_FILES} if bootstrap_profile is not None else {}
        protected = set(expected)
    file_paths = protected | (set(BOOT_FILES) if bootstrap_profile is not None else set())
    files = {}
    while True:
        header = stream.read(110)
        if header[:6] != b'070701' or not FIELDS.fullmatch(header[6:]):
            raise ValueError('invalid uncompressed newc header')
        fields = [int(header[i:i + 8], 16) for i in range(6, 110, 8)]
        mode, links, size, name_length, checksum = fields[1], fields[4], fields[6], fields[11], fields[12]
        if not 1 <= name_length <= 4096 or checksum:
            raise ValueError('invalid newc name length or checksum field')
        raw_name = stream.read(name_length)
        name = pathname(raw_name, stat.S_ISDIR(mode))
        check_padding(stream, -(110 + name_length) % 4)
        if name == 'TRAILER!!!':
            if raw_name != b'TRAILER!!!\0' or size or mode:
                raise ValueError('invalid newc trailer')
            for chunk in stream.blocks(stream.remaining):
                if any(chunk):
                    raise ValueError('data after newc trailer')
            break
        if not index and (name in ('rootfs', 'cmd', 'env') or name.startswith('rootfs/')):
            raise ValueError('bootstrap archive shadows application path')
        if index and bootstrap_profile is not None and name in BOOT_FILES:
            raise ValueError('bootstrap file also appears in the customer ramdisk: ' + name)
        if ((index and name == 'rootfs' and not stat.S_ISDIR(mode))
                or any(name.startswith(path + '/') for path in file_paths)):
            raise ValueError('path conflicts with expected application layout')
        if stat.S_ISDIR(mode):
            if size or name in protected:
                raise ValueError('invalid newc directory')
            continue
        # No link aliases in this profile. Other ordinary files are streamed and
        # measured as usual. Only the selected paths are reported as qualified.
        if not stat.S_ISREG(mode) or links != 1:
            raise ValueError('expected a single-link regular file or a directory')
        check = name in protected
        if check and name in files:
            raise ValueError('duplicate selected newc member: ' + name)
        if check and name in expected and size != expected[name]['bytes']:
            raise ValueError('embedded length differs: ' + name)
        digest = hashlib.sha256() if check else None
        for block in stream.blocks(size):
            if check:
                digest.update(block)
        check_padding(stream, -size % 4)
        if check:
            result = {'bytes': size, 'sha256': digest.hexdigest()}
            if name in expected and result != expected[name]:
                raise ValueError('embedded digest differs: ' + name)
            if name == 'init' and not mode & stat.S_IXUSR:
                raise ValueError('bootstrap init lacks owner execute permission')
            if name == 'rootfs/service' and not mode & stat.S_IXUSR:
                raise ValueError('embedded service lacks owner execute permission')
            files[name] = result
    if set(files) != protected:
        which = 'customer' if index else 'bootstrap'
        raise ValueError(which + ' ramdisk is missing selected files')
    return files
