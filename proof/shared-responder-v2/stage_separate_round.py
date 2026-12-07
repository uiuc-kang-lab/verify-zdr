"""Expose the ordinary server return to the separate endpoint composition."""
from pathlib import Path
from stage_certified_socket import joined

HERE = Path(__file__).resolve().parent
INPUTS = (Path(__file__),)


def attach(entries):
    path = entries["confined_boundary"][0].with_name("effects.rs")
    anchor = "    pub closed spec fn returned(&self)->Result<ServiceReceipt<'run>,super::super::Error>{self.result}"
    source = joined.once(path.read_text(), anchor, anchor + """
    pub fn into_receipt(self)->(v:Result<ServiceReceipt<'run>,super::super::Error>)
        ensures v==self.returned(),
    {self.result}""")
    anchor = "26<=cipher.len()<=61440+26 && out.sent().is_prefix_of(frame(cipher))"
    path.write_text(joined.once(source, anchor, anchor + " && response.len()+16==cipher.len()"))
