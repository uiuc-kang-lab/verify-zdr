"""Install fixed-work response header validation in the uniform qualifier profile."""
from pathlib import Path


def install(dest, replace):
    records = dest/"tee/boundary/src/records.rs"
    text = records.read_text()
    a = text.index("pub fn validate_response(")
    b = text.index("\n/// The permitted", a)
    source = Path(__file__).with_name("uniform_response_header.rs").read_text()
    replace(records,text[a:b],source[source.index("#[inline(never)]"):])
