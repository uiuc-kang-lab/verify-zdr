"""Extend the unchanged literal application crate with the actual committed-reader modules."""
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent


def add(entry, root, physical_parent, with_application):
    folder = entry.parent
    fragment = root / "proof/stopped-native-fragment-driver/fragment.rs"
    original = fragment.read_text()
    effects = (root / "tee/boundary/src/effects.rs").read_text()
    start = effects.index("pub open spec fn prefix(")
    end = effects.index("\n}", start) + 2
    prefix = "use vstd::prelude::*;\nverus! {\n"
    files = {
        "effects.rs": prefix + effects[start:end] + "\n}\n",
        "fragment_driver.rs": "use crate::literal_observation::Full;use crate::stopped_public_observer::Item;\n"
        + prefix + physical_parent.excerpt(original, "pub open spec fn event", "pub open spec fn bytes")
        + physical_parent.excerpt(original, "pub open spec fn want", "pub open spec fn frame") + "}\n",
    }
    for name, src in files.items():
        (folder / name).write_text(src)
    shutil.copyfile(root / "proof/multiplexed-session-relay/relay.rs", folder / "multiplexed_session_relay.rs")
    shutil.copyfile(root / "proof/stopped-committed-reader/observer.rs", folder / "observer.rs")
    additions = ["compare.rs", "physical.rs", "diagnostic.rs"]
    if with_application:
        additions.append("application.rs")
    with entry.open("a") as output:
        output.write("\nextern crate alloc;\npub mod effects;\npub mod multiplexed_session_relay;\n"
                     "pub mod fragment_driver;\npub mod observer;\n")
        for name in additions:
            dest = "reader_" + name
            shutil.copyfile(HERE / name, folder / dest)
            output.write(f'include!("{dest}");\n')
