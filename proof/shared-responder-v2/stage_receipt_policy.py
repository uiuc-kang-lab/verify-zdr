"""Expose the callback law honored by the addressed writer in its pre-call state."""
def mixed(root):
    source = root.read_text()
    replacements = [
        ('    spec fn events(&self)->Seq<HostCall>;',
         '    spec fn events(&self)->Seq<HostCall>;\n    open spec fn allows(&self, call:HostCall)->bool { true }'),
        ('ensures r matches RawWrite::Bytes(n) ==> n<=offered,',
         'ensures old(self).allows(HostCall::Write(address,offered,r)), r matches RawWrite::Bytes(n) ==> n<=offered,'),
        ('ensures final(self).events()==old(self).events().push(HostCall::Flush(address,r));',
         'ensures old(self).allows(HostCall::Flush(address,r)),\n            final(self).events()==old(self).events().push(HostCall::Flush(address,r));'),
        ('Some(ret)=>ret.exact(address,window) && t.events()==h.events().push(ret.call()),',
         'Some(ret)=>ret.exact(address,window) && h.allows(ret.call()) && t.events()==h.events().push(ret.call()),'),
    ]
    for before, after in replacements:
        if source.count(before) != 1:
            raise ValueError('unexpected receipt host at ' + before)
        source = source.replace(before, after)
    root.write_text(source)
