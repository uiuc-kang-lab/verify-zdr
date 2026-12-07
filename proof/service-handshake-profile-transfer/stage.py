"""Build the focused HOL input from the published theorem and original definitions."""
from pathlib import Path
import re
from images import CODE, EXPERIMENT, HERE, SLOTS, require, sha

BLOCKS = {
    "hmac_sha256_native.ml": ("candidate_hmac_domain", "candidate_linked_programs"),
    "hmac_value_domain.ml": ("candidate_hmac_value_programs", "candidate_hmac_value_domain", "candidate_hmac_value_members"),
    "noise_writer_fixed_images.ml": ("noise_writer_fixed_images",),
    "stream_input.ml": ("SHA_STREAM_CODE_IMAGE",),
    "entry_example.ml": ("candidate_example_reads", "candidate_example_other", "candidate_example_write_num"),
}


def stage(source, work, parent):
    out = ["open Hol_lib;;", "open Arm_base;;"]
    for name, *_ in CODE:
        out.append(f'let {name} = define_word_list "{name}" '
                   f'(term_of_bytes(load_file(Filename.concat (Sys.getenv "ZDR_TRANSFER_DIR") "{name}.bin")));;')
    out.append("let image_definitions = [" + ";".join(row[0] for row in CODE) + "];;")
    for file, names in BLOCKS.items():
        path = EXPERIMENT / file
        raw=(source/path).read_bytes()
        require(sha(raw) == parent["repository_inputs"][str(path)], f"original definition source {file}")
        for name in names:
            pattern=rf"^let {name} =.*?;;"
            matches=re.findall(pattern, raw.decode(), re.M|re.S)
            require(len(matches)==1, f"definition {name}")
            out.append(matches[0])
    term=(HERE/"constructor.term").read_text().strip()
    require(term.startswith("|- forall") and term.count("ensures arm")==1 and '`' not in term, "constructor statement")
    # These four constants occur solely in the unchanged geometry and postcondition.
    # The focused theorem quantifies over *all* functions of the exact original
    # types, which includes the published definitions by direct specialization.
    sorts = {
        "candidate_hash_pair_layout":"int64->int64->int64->int64->int64->int64->bool",
        "x25519_rfc7748_value":"int256->int256->num",
        "noise_nk_protocol_name":"int256",
        "noise_handshake_public_hash":"int256->int256->int256",
    }
    for name, sort in sorts.items():
        term=re.sub(rf"\b{name}\b",f"({name}:{sort})",term)
    out.append("let parent_statement = `"+term[3:]+"`;;")
    out.append("let patch_ranges = ["+";".join(f"(`word {a}:int64`,`{n}:num`)" for a,n in SLOTS)+"];;")
    out.append((HERE/"transfer.ml").read_text())
    (work/"focused.ml").write_text("\n".join(out)+"\n")
