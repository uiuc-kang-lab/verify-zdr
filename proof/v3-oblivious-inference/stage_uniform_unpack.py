"""Install full-capacity envelope unpacking in an explicitly selected candidate."""
from pathlib import Path


def install(dest, replace):
    operations = dest / "tee/boundary/src/operations.rs"
    baseline = Path(__file__).resolve().parent.parent / "padded-channel-operations/operations.rs"
    original = baseline.read_text()
    begin = original.index("/// Verify the complete canonical padded envelope")
    end = original.index("pub fn open<", begin)
    source = Path(__file__).with_name("uniform_unpack.rs").read_text()
    replace(operations, original[begin:end], source + "\n")


if __name__ == "__main__":
    import argparse
    from stage import replace

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    install(parser.parse_args().source, replace)
