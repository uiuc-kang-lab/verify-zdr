"""Bind the opt-in semantic proof to the staged client's preparation, I/O and readers."""
import hashlib
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
ERASURE = runpy.run_path(str(HERE.parent / "offer-verifier-queries/erasure.py"))

# The checker hashes the executable body tokens of these small adapters together.
# The public role, owner byte, callback and worker result remain separate in the
# proof. The two long cryptographic operations use their verified crate exports.
ADAPTERS = {
    "bin/client.rs": ("encode_preloaded", "prepare_genuine", "genuine_request", "prepare_cover", "cover_request"),
    "protocol.rs": ("request", "request_with_admission"),
    "bin/public_notification/uniform_exchange.rs": ("mask_request", "qualifies"),
    "bin/public_notification/checkpoint_publication.rs": ("publish",),
    "bin/public_notification/response_qualification.rs": ("qualifies",),
    "bin/client_checkpoint/mod.rs": ("run",),
    "bin/genuine_checkpoint/mod.rs": ("run",),
}


POSTCUT_ADAPTERS = {
    **ADAPTERS,
    "bin/client.rs": (*ADAPTERS["bin/client.rs"], "release_response"),
    "bin/genuine_checkpoint/mod.rs": ("run", "cutoff_ready", "take_joined"),
    "bin/public_notification/uniform_decode.rs": ("finish", "select_record"),
    "../../src/channel.rs": ("copy_fixed_body",),
}


def adapter_digest(source, adapters=ADAPTERS):
    root = source / "tee/nitro/src"
    digest = hashlib.sha256()
    for file, functions in adapters.items():
        text = (root / file).read_text()
        for name in functions:
            site, = re.finditer(r"\bfn\s+" + name + r"\s*[<(]", text)
            begin = text.index("{", site.end())
            body = text[begin:ERASURE["block_end"](text, begin)]
            tokens = " ".join(ERASURE["tokens"](body))
            digest.update(f"{file} {name} {tokens}\n".encode())
    return digest.hexdigest()


def check(source, uniform_decode=False, allocation_free_withheld=False, common_refusal=False):
    if adapter_digest(source, {"bin/client.rs": ("unbuffered", "read_preloaded")}) != "cad8bfd3a907ba466d7bcc3eed8dd551e791147c4543936d71ad251814cd973e":
        raise ValueError("different staged stdin duplication or fixed-record reader")
    if common_refusal:
        if not uniform_decode or allocation_free_withheld:
            raise ValueError("common refusal requires its post-cutoff decoder")
        if adapter_digest(source, POSTCUT_ADAPTERS) != "714b63cc559c75ba13c1c98a5ee810336d010ce5f5d587fd3abba46937e5ad4d":
            raise ValueError("different staged common refusal gate")
    elif allocation_free_withheld:
        if not uniform_decode:
            raise ValueError("allocation-free withholding requires the post-cutoff decoder")
        if adapter_digest(source, POSTCUT_ADAPTERS) != "199be8d97b781c704b72705467f15d1c87394c430b0d4d31a752febf10ce1a12":
            raise ValueError("different staged allocation-free checkpoint decoder")
    elif uniform_decode:
        if adapter_digest(source, POSTCUT_ADAPTERS) != "15e89a71991a7db7544b7b89e3b086e584246cdba6f9f2fa4a6d073c13f82195":
            raise ValueError("the staged post-cutoff decoder differs from the checked client")
    elif adapter_digest(source) != "9db9a609e42bab440d16aa280e1e5ccae56f96a4983f35973cce02fc771c13fb":
        raise ValueError("the staged refusal exchange differs from the checked client")
