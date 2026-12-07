"""Expose the exact returned response transfer and the recipient of an independently scheduled completion."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "response_cut_observer.rs"
INPUTS = (Path(__file__), ARTICLE)


def attach(root):
    steps = root.with_name("application_steps.rs.in")
    src = steps.read_text()
    begin = src.index("    pub fn progress(&mut self,socket:usize,output:Output,n:usize)")
    end = src.index("    pub fn returned(", begin)
    old = src[begin:end]
    anchor = "            bytes.len()>0 ==> {let old_writer="
    if old.count(anchor) != 1 or root.with_name(ARTICLE.name).exists():
        raise ValueError("different response transfer contract")
    extra = """            final(self).seats().len()==old(self).seats().len(),
            output==Output::Response ==> bytes@==response_cut_observer::transferred(
                response_cut_observer::writer_at(old(self).seats(),socket),Some(n)),
"""
    src = src[:begin] + old.replace(anchor, extra + anchor) + src[end:]
    if root.stem == "committed_application":
        anchor = "result.0==result.1@.is_some(),forall|i:int|"
        if src.count(anchor) != 1:
            raise ValueError("different committed completion contract")
        # Expose the same completion conditions already checked on the real application.
        src = src.replace(anchor, """result.0==result.1@.is_some(),
            final(self).seats().len()==old(self).seats().len(),
            result.0 ==> socket<old(self).seats().len(),
            result.0==(socket<old(self).seats().len() && (old(self).seats()[socket as int].account() matches Account::Active(w)
                && (w.receipt_write() matches Some(wr) && wr.part()==Part::Done))),forall|i:int|""")
    steps.write_text(src)
    shutil.copyfile(ARTICLE, root.with_name(ARTICLE.name))
    with root.open("a") as stream:
        stream.write("\npub mod response_cut_observer;\n")
