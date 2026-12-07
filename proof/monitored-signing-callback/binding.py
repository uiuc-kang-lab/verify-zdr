"""Bind the erasure of each caller and every executable handoff to its predecessor."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
UPSTREAM = runpy.run_path(str(HERE.parent / "online-signing-adapter/binding.py"))
body, erase, tokens, compare = (UPSTREAM[k] for k in ("body","erase","token","compare"))


def check(lib):
    results = {}
    names = {"p384_signature": ["dispatch", "verify"], **UPSTREAM["NAMES"]}
    for module, functions in names.items():
        source = lib.with_name(module + ".rs").read_text()
        for name in functions:
            indented = name == "verify_evidence"
            prior = erase(body(source, name + "_online", indented))
            monitored = erase(body(source, name + "_monitored", indented))
            translated = [t.removesuffix("_monitored") + "_online" if t.endswith("_monitored") else t
                          for t in monitored]
            compare(module + "::" + name, prior, translated, results)
    stages = {
        "send": "{let key=self.keys.normalize(point);self.oracle.send_check_raw(&key,raw,sig);Ticket{key,raw,signature:sig}}",
        "receive": "{let answer=self.oracle.receive_check_raw();self.audit.observe(Input::Verify(&ticket.key,ticket.raw,ticket.signature,answer));answer}",
        "submit": "{let current=self.send(point,raw,sig,cose);self.receive(current)}",
        "enrollment_report": "{self.audit.observe(Input::Enroll(key));}",
        "signing_report": "{self.audit.observe(Input::Sign(key,raw));}",
        "enrollment_point": "{let key=crate::signing_key_identity::canonical_key(point);self.enrollment_report(&key);}",
        "signing_point": "{let key=crate::signing_key_identity::canonical_key(point);self.signing_report(&key,raw);}",
    }
    source = lib.with_name("monitored_signing_callback.rs").read_text()
    for name, expected in stages.items():
        compare("Port::" + name, tokens(expected), erase(body(source, name, True)), results)
    return results
