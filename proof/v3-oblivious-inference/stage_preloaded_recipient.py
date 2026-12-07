"""Build the private evaluator against the shared client's staged tokenizer."""
from pathlib import Path
import argparse
import shutil


def install(stage):
    prompt = (stage / "src/v3_prompt.rs").read_text()
    if "pub fn prepare_padded_read(" not in prompt:
        raise ValueError("preloaded recipient requires the staged padded tokenizer")
    helper = (stage / "examples/v3_private_record.rs").read_text()
    start = helper.index("// The trusted input owner")
    end = helper.index("fn main()", start)
    reader = Path(__file__).with_name("preloaded_addressed_input.rs").read_text()
    dest = stage / "tee/nitro/examples/v3_preloaded_recipient.rs"
    dest.write_text(helper[:start] + reader + "\n" + helper[end:])

    driver = Path(__file__).resolve().parent
    crate = stage / "verified-recipient"
    src = crate / "src"
    src.mkdir(parents=True, exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(driver / "verified-recipient" / name, crate / name)
    reader = (driver / "verified-recipient/input.rs").read_text()
    if (stage / "src/canonical_record.rs").exists():
        reader = reader.replace("mod preloaded_request_proof;",
                                "use confined_inference::canonical_record as preloaded_request_proof;")
    else:
        for name in ("preloaded_request_proof.rs", "fixed_utf8.rs", "rejection_padding.rs", "canonical_input.rs"):
            shutil.copyfile(driver / name, src / name)
    (src / "main.rs").write_text(helper[:start] + reader + "\n" + helper[end:])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", type=Path)
    install(cli.parse_args().stage)
