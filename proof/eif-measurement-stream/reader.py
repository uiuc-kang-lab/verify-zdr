"""Lower the reader's three-way digest routing and check its stream interface."""
import ast
import textwrap

KINDS = dict(KERNEL='Kernel', CMDLINE='Cmdline', RAMDISK='Ramdisk',
             SIGNATURE='Signature', METADATA='Metadata')
DIGESTS = ('image_hash', 'bootstrap_hash', 'app_hash')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def shape(node):
    return ast.dump(node, include_attributes=False)


def pattern(source):
    return ast.parse(textwrap.dedent(source)).body


def sequence(body, source):
    expected = list(map(shape, pattern(source)))
    actual = list(map(shape, body))
    hits = [pos for pos in range(len(actual)) if actual[pos:pos + len(expected)] == expected]
    require(len(hits) == 1, 'changed statement sequence: ' + source.strip().splitlines()[0])
    return hits[0]


def expression(node):
    if isinstance(node, ast.Name) and node.id in ('kind', 'ramdisks', *KINDS):
        return {'kind':'k', 'ramdisks':'rd'}.get(node.id, 'Kind::' + KINDS.get(node.id,''))
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return str(node.value)
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        left = expression(node.left)
        right = node.comparators[0]
        if isinstance(node.ops[0], ast.In) and isinstance(right, ast.Tuple):
            return '(' + ' || '.join(f'{left}=={expression(x)}' for x in right.elts) + ')'
        if isinstance(node.ops[0], ast.Eq):
            return f'{left}=={expression(right)}'
    raise ValueError('unsupported routing expression: ' + ast.unparse(node))


def destinations(elements):
    # Expand a conditional tuple element in place. Duplicate updates to a single
    # digest cannot be represented by a set of flags and must be rejected.
    for i, elem in enumerate(elements):
        if isinstance(elem, ast.IfExp):
            yes = destinations([*elements[:i], elem.body, *elements[i+1:]])
            no = destinations([*elements[:i], elem.orelse, *elements[i+1:]])
            return f'if {expression(elem.test)} {{ {yes} }} else {{ {no} }}'
    require(all(isinstance(x,ast.Name) and x.id in DIGESTS for x in elements), 'unknown digest')
    names = [x.id for x in elements]
    require(len(names)==len(set(names)), 'repeated digest')
    return '(' + ','.join(str(d in names).lower() for d in DIGESTS) + ')'


def routing(stmts, targets='(false,false,false)', count='rd'):
    if not stmts:
        return f'({targets},{count})'
    node, *rest = stmts
    if isinstance(node, ast.If):
        yes = routing(node.body+rest,targets,count)
        no = routing(node.orelse+rest,targets,count)
        return f'if {expression(node.test)} {{ {yes} }} else {{ {no} }}'
    if isinstance(node, ast.Assign) and len(node.targets)==1 and ast.unparse(node.targets[0])=='targets':
        require(isinstance(node.value,ast.Tuple),'non-tuple PCR target')
        return routing(rest,destinations(node.value.elts),count)
    if (isinstance(node,ast.AugAssign) and ast.unparse(node.target)=='ramdisks'
            and isinstance(node.op,ast.Add)):
        return routing(rest,targets,f'({count}+{expression(node.value)})')
    raise ValueError('unsupported routing statement: ' + ast.unparse(node))


def generate(source):
    module = ast.parse(source)
    sequence(module.body, """
        HEADER_PREFIX = struct.Struct('>4sHHQQHH')
        SECTION_TABLE = struct.Struct('>32Q')
        HEADER_END = struct.Struct('>II')
        HEADER_SIZE = HEADER_PREFIX.size + 2 * SECTION_TABLE.size + HEADER_END.size
        SECTION = struct.Struct('>HHQ')
        KERNEL, CMDLINE, RAMDISK, SIGNATURE, METADATA = range(1, 6)
        CHUNK = 1024 * 1024
    """)
    defs = {node.name:node for node in module.body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}
    members = {node.name:node for node in defs['SectionReader'].body if isinstance(node,ast.FunctionDef)}
    def exact(fn, src):
        require(list(map(shape,fn.body)) == list(map(shape,pattern(src))), 'changed function: '+fn.name)
    exact(defs['read_exact'], """
        data = stream.read(size)
        if len(data) != size: raise ValueError('truncated EIF')
        return data
    """)
    exact(members['__init__'], """
        self.image = image
        self.remaining = length
        self.account = account
    """)
    exact(members['read'], """
        if not 0 <= size <= self.remaining: raise ValueError('read exceeds EIF section')
        data = read_exact(self.image, size)
        self.account(data)
        self.remaining -= size
        return data
    """)
    exact(members['blocks'], """
        if size > self.remaining: raise ValueError('payload exceeds EIF section')
        while size:
            block = self.read(min(size, CHUNK))
            size -= len(block)
            yield block
    """)
    fn = defs['verify']
    scope, = [x for x in fn.body if isinstance(x,ast.With)]
    require(ast.unparse(scope.items[0].context_expr) == "path.open('rb')", 'changed file source')
    sequence(scope.body, """
        raw = read_exact(image, HEADER_SIZE)
        magic, version, flags, _, _, reserved, count = HEADER_PREFIX.unpack_from(raw)
    """)
    sequence(scope.body, """
        whole = hashlib.sha256(raw)
        crc = zlib.crc32(raw[:-4])
        image_hash, bootstrap_hash, app_hash = (hashlib.sha384() for _ in range(3))
        end = HEADER_SIZE
        kinds = []
        ramdisks = 0
        embedded = {}
    """)
    loop, = [x for x in scope.body if isinstance(x,ast.For)]
    require(ast.unparse(loop.iter) == 'zip(offsets[:count], sizes[:count], strict=True)', 'changed section iteration')
    sequence(loop.body, """
        if offset != end or offset + SECTION.size + size > signed_file['bytes']:
            raise ValueError('EIF section table exceeds or skips signed bytes')
        header = read_exact(image, SECTION.size)
        kind, section_flags, length = SECTION.unpack(header)
        if size != length or section_flags != 0 or kind not in (KERNEL, CMDLINE, RAMDISK, SIGNATURE, METADATA):
            raise ValueError('invalid EIF section header')
        whole.update(header)
        crc = zlib.crc32(header, crc)
        kinds.append(kind)
    """)
    callback, = [x for x in loop.body if isinstance(x,ast.FunctionDef) and x.name=='account']
    exact(callback, """
        nonlocal crc
        whole.update(block)
        crc = zlib.crc32(block, crc)
        for digest in targets:
            digest.update(block)
    """)
    start = sequence(loop.body,'kinds.append(kind)')+1
    generated = routing(loop.body[start:loop.body.index(callback)])
    end = sequence(loop.body, """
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
    """)
    require(end==loop.body.index(callback)+1 and end+4==len(loop.body), 'changed reader loop boundary')
    sequence(scope.body, """
        if image.read(1) or end != signed_file['bytes'] or whole.hexdigest() != signed_file['sha256']:
            raise ValueError('EIF bytes differ from the signed artifact')
        if crc != saved_crc:
            raise ValueError('EIF CRC differs from the image contents')
    """)
    sequence(fn.body, """
        pcrs = {f'PCR{i}': hashlib.sha384(bytes(48) + h.digest()).hexdigest()
                for i, h in enumerate((image_hash, bootstrap_hash, app_hash))}
        if pcrs != signed_pcrs:
            raise ValueError('recomputed EIF measurements differ from the approved PCRs')
    """)
    return 'spec fn python_route(k:Kind,rd:nat)->(Route,nat) {\n'+generated+'\n}'


def payload_interface(source):
    """The archive consumer may observe the remainder and request reads only."""
    fn, = [n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='check_ramdisk']
    for n in ast.walk(fn):
        if isinstance(n,ast.Name) and n.id=='stream':
            parent, = [p for p in ast.walk(fn) if n in ast.iter_child_nodes(p)]
            direct = (isinstance(parent,ast.Attribute) and parent.attr in ('read','blocks','remaining')
                      and isinstance(parent.ctx,ast.Load))
            helper = isinstance(parent,ast.Call) and ast.unparse(parent.func)=='check_padding' and parent.args[0] is n
            require(direct or helper,'archive accesses underlying stream outside checked interface')
    pad, = [n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='check_padding']
    require(list(map(shape,pad.body))==list(map(shape,pattern("""
        if any(stream.read(count)): raise ValueError('nonzero newc padding')
    """))),'archive padding uses different reader')
