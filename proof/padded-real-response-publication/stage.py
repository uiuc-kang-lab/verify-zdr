"""Strengthen the checked endpoint contracts with the original canonical wire layout."""
import runpy
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORIGIN = HERE.parent / "padded-active-request-origin"


def endpoint(work):
    lib = runpy.run_path(str(ORIGIN / "stage.py"))["stage"](work)
    def strengthen(file, anchor, fact):
        path = lib.with_name(file)
        text = path.read_text()
        if text.count(anchor) != 1:
            raise ValueError(f"changed {file} endpoint contract")
        path.write_text(text.replace(anchor, fact + anchor))

    strengthen("operations.rs", "final(ch).sent()==old(ch).sent(),", "final(ch).send_key()==old(ch).send_key(),\n        ")
    strengthen("issued.rs", "&&& next.transport().session()==state.transport().session()",
               "&&& next.transport().send_key()==state.transport().send_key()\n            ")
    strengthen("issued.rs", "&&& next.transport().session()==self.transport().session()",
               "&&& next.transport().send_key()==self.transport().send_key()\n                ")
    strengthen("request_origin.rs", "&&& r.addr()==owner && pending.opened_record()", """&&& pending.transport().send_key()==ready.transport().send_key()
            &&& n<=final(response).len() && pending.response_limit()==ready.response_limit()
            """)
    strengthen("issued.rs", "&&& crate::origin::encoded_len(final(operand)@)==record.len()", """&&& final(operand)@.len()==op::plain(op::Kind::Response(state.identifier()),state.response_limit())
            &&& final(operand)@[0]==0 && final(operand)@[1]==0
            &&& forall|j:int|4+record.len()<=j<final(operand)@.len() ==> #[trigger] final(operand)@[j]==0
            """)
    return lib


def application(work, native):
    lib = runpy.run_path(str(ORIGIN / "stage.py"))["dynamic"](work,native)
    shutil.copyfile(HERE / "source.rs", lib.with_name("response_source.rs"))
    with lib.open("a") as stream:
        stream.write("pub mod response_source;\n")
    return lib
