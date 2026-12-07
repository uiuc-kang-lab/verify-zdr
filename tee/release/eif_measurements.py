"""Stream the three ARM64 application measurements from the signed EIF v4 bytes."""
import hashlib
import struct
import zlib

import eif_payloads

# aws-nitro-enclaves-image-format 0.8.1, src/defs and src/utils/eif_reader.rs.
HEADER_PREFIX = struct.Struct('>4sHHQQHH')
SECTION_TABLE = struct.Struct('>32Q')
HEADER_END = struct.Struct('>II')
HEADER_SIZE = HEADER_PREFIX.size + 2 * SECTION_TABLE.size + HEADER_END.size
SECTION = struct.Struct('>HHQ')
KERNEL, CMDLINE, RAMDISK, SIGNATURE, METADATA = range(1, 6)
CHUNK = 1024 * 1024


def read_exact(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise ValueError('truncated EIF')
    return data


class SectionReader:
    def __init__(self, image, length, account):
        self.image = image
        self.remaining = length
        self.account = account

    def read(self, size):
        if not 0 <= size <= self.remaining:
            raise ValueError('read exceeds EIF section')
        data = read_exact(self.image, size)
        self.account(data)
        self.remaining -= size
        return data

    def blocks(self, size):
        if size > self.remaining:
            raise ValueError('payload exceeds EIF section')
        while size:
            block = self.read(min(size, CHUNK))
            size -= len(block)
            yield block


def verify(path, signed_file, signed_pcrs, signed_image, *, payload_artifacts=None, bootstrap_profile=None):
    """Check one signed artifact and its claimed PCR0..2 on the same read."""
    if bootstrap_profile is not None and payload_artifacts is None:
        raise ValueError('bootstrap qualification requires the customer payload check')
    boot_components = {}
    with path.open('rb') as image:
        raw = read_exact(image, HEADER_SIZE)
        magic, version, flags, _, _, reserved, count = HEADER_PREFIX.unpack_from(raw)
        offsets = SECTION_TABLE.unpack_from(raw, HEADER_PREFIX.size)
        sizes = SECTION_TABLE.unpack_from(raw, HEADER_PREFIX.size + SECTION_TABLE.size)
        unused, saved_crc = HEADER_END.unpack_from(raw, HEADER_SIZE - HEADER_END.size)
        if magic != b'.eif' or version != 4 or flags != 1:
            raise ValueError('expected an ARM64 EIF v4 image')
        if not 1 <= count <= len(offsets) or reserved or unused or any(offsets[count:]) or any(sizes[count:]):
            raise ValueError('invalid EIF section table or reserved fields')

        whole = hashlib.sha256(raw)
        crc = zlib.crc32(raw[:-4])
        image_hash, bootstrap_hash, app_hash = (hashlib.sha384() for _ in range(3))
        end = HEADER_SIZE
        kinds = []
        ramdisks = 0
        embedded = {}
        for offset, size in zip(offsets[:count], sizes[:count], strict=True):
            if offset != end or offset + SECTION.size + size > signed_file['bytes']:
                raise ValueError('EIF section table exceeds or skips signed bytes')
            header = read_exact(image, SECTION.size)
            kind, section_flags, length = SECTION.unpack(header)
            if size != length or section_flags != 0 or kind not in (KERNEL, CMDLINE, RAMDISK, SIGNATURE, METADATA):
                raise ValueError('invalid EIF section header')
            whole.update(header)
            crc = zlib.crc32(header, crc)
            kinds.append(kind)
            targets = ()
            if kind in (KERNEL, CMDLINE):
                targets = (image_hash, bootstrap_hash)
            elif kind == RAMDISK:
                targets = (image_hash, bootstrap_hash if ramdisks == 0 else app_hash)
                ramdisks += 1
            def account(block):
                nonlocal crc
                whole.update(block)
                crc = zlib.crc32(block, crc)
                for digest in targets:
                    digest.update(block)

            stream = SectionReader(image, length, account)
            if kind == RAMDISK and payload_artifacts is not None:
                members = eif_payloads.check_ramdisk(stream, ramdisks - 1, payload_artifacts, bootstrap_profile)
                if ramdisks == 1:
                    boot_components.update(members)
                else:
                    embedded.update(members)
            elif bootstrap_profile is not None and kind in (KERNEL, CMDLINE):
                name = 'kernel' if kind == KERNEL else 'cmdline'
                if length != bootstrap_profile[name]['bytes']:
                    raise ValueError('bootstrap section length differs: ' + name)
                digest = hashlib.sha256()
                for block in stream.blocks(length):
                    digest.update(block)
                member = {'bytes': length, 'sha256': digest.hexdigest()}
                if member != bootstrap_profile[name]:
                    raise ValueError('bootstrap section digest differs: ' + name)
                boot_components[name] = member
            else:
                for _ in stream.blocks(length):
                    pass
            if stream.remaining:
                raise ValueError('unconsumed bytes in EIF section')
            end += SECTION.size + length

        if image.read(1) or end != signed_file['bytes'] or whole.hexdigest() != signed_file['sha256']:
            raise ValueError('EIF bytes differ from the signed artifact')
        if crc != saved_crc:
            raise ValueError('EIF CRC differs from the image contents')
        if kinds.count(KERNEL) != 1 or kinds.count(CMDLINE) != 1 or ramdisks < 2:
            raise ValueError('missing or ambiguous kernel, command line or application ramdisk')
        if kinds.count(METADATA) > 1 or kinds.count(SIGNATURE) != int(signed_image):
            raise ValueError('EIF metadata or signature sections differ from the release profile')
    pcrs = {f'PCR{i}': hashlib.sha384(bytes(48) + h.digest()).hexdigest()
            for i, h in enumerate((image_hash, bootstrap_hash, app_hash))}
    if pcrs != signed_pcrs:
        raise ValueError('recomputed EIF measurements differ from the approved PCRs')
    result = {'version': version, 'architecture': 'aarch64', 'sections': count, 'ramdisks': ramdisks,
              'crc32': f'{crc:08x}', 'measurements': pcrs}
    if bootstrap_profile is not None:
        if boot_components != bootstrap_profile:
            raise ValueError('EIF does not contain the selected bootstrap components')
        result['bootstrap_components'] = boot_components
    if payload_artifacts is not None:
        result['customer_ramdisk_files'] = embedded
    return result
