"""Lift the checked registered writer to adaptive transcripts across the current session table."""
from pathlib import Path

import stage_first_use_writer as writer

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "adaptive_first_use.rs"
NATIVE = HERE / "adaptive_first_use_vectors.rs.in"
INPUTS = (Path(__file__), SOURCE, NATIVE)
APPS = writer.APPS
once = writer.once
EXPECTED = "Both V2 dispatchers resumed an adaptive public transcript and stopped before the selected registered route or protected fallback"


def attach(entries):
    for app in APPS:
        root = entries[app][0]
        anchor = "pub mod first_use_writer;"
        root.write_text(once(root.read_text(), anchor, anchor + "\npub mod adaptive_first_use;"))
        root.with_name(SOURCE.name).write_bytes(SOURCE.read_bytes())


def attach_native(entries):
    for app in APPS:
        path = entries[app][0].with_name("live_mailbox.rs")
        anchor = "    pub fn first_use_step("
        addition = """    pub fn compare_first_use<O:super::adaptive_first_use::Observer>(
        &mut self,actual:&mut Vec<issued_outputs::public_second_writer::Cursor>,
        delayed:&mut Vec<issued_outputs::public_second_writer::Cursor>,
        left:&mut Vec<super::adaptive_first_use::Record>,right:&mut Vec<super::adaptive_first_use::Record>,
        observer:&O,budget:usize,
    )->super::adaptive_first_use::Boundary {
        super::adaptive_first_use::compare(self.parts.scheduler(),actual,delayed,left,right,observer,budget)
    }
"""
        path.write_text(once(path.read_text(), anchor, addition + anchor))


def fixture(source):
    import stage_first_use_vectors as vectors
    for app, pred in zip(APPS, ("", "Prediction{request_body:3,response_body:3},")):
        old = vectors.CASES.read_text().replace("APP_CRATE", app).replace("/*prediction*/", pred)
        new = once(old, "        BadReceipt,", "        BadReceipt,\n        Adaptive,")
        new = once(new, "        for eager in [true, false] {",
                   "        for eager in [true, false] {\n            if !eager && matches!(plan,Schedule::Adaptive) {break;}")
        anchor = "                        if eager {\n                            let mut host = Wire::default();"
        test = NATIVE.read_text().replace("APP_CRATE", app)
        start, implementation = test.split("// Test implementation\n")
        new = once(new, anchor, start + anchor)
        anchor = "    pub fn run(d: &Deployment,"
        new = once(new, anchor, implementation + anchor)
        source = once(source, old, new)
    anchor = '    println!("' + vectors.EXPECTED + '");'
    return once(source, anchor, anchor + '\n    first_use_cases::adaptive(&d,&model);\n    predicted::first_use_cases::adaptive(&d,&model);\n    println!("' + EXPECTED + '");')


CONTROLS = (
    ("adaptive_policy_ignores_public_prefix", APPS[0], SOURCE.name, "adaptive_first_use", "compare",
     "let r=observer.next(right.as_slice());", "let r=observer.next(&[]);"),
    ("adaptive_delayed_step_targets_another_row", APPS[1], SOURCE.name, "adaptive_first_use", "compare",
     "let y=public[j.unwrap()].step(peer_action);", "let y=public[0].step(peer_action);"),
    ("adaptive_spends_registered_route_inside_prefix", APPS[0], SOURCE.name, "adaptive_first_use", "compare",
     "if first || second {", "if first && !second {"),
    ("adaptive_quietly_skips_protected_fallback", APPS[1], SOURCE.name, "adaptive_first_use", "compare",
     "return Boundary::Outside(ctx,act);", "return Boundary::Stop;"),
    ("adaptive_loses_pause_on_resume", APPS[0], SOURCE.name, "adaptive_first_use", "compare",
     "left.push(Record::Pause);right.push(Record::Pause);", "left.push(Record::Pause);"),
)
