"""Bind the ARM64 response-authentication composition to the revised client's kernel and machine-code records."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path.cwd()
REVISED_PROOF = ROOT / "proof/v2-arm64"
DECODER = ROOT / "proof/model-decoder"
sys.path[:0] = [str(REVISED_PROOF), str(DECODER)]
import request_seal as seal
import check_client_response_open as reference
import open_kernel

STOCK_OPEN = "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828"
PARENTS = {
    "response-handoff.json": ("response_handoff.py", "7ee64b55f8cc30f56c0eb2b55cc6d370adb7a02a4766e623a22a18ccbfdf31cc"),
    "response-open-paths.json": ("response_open_paths.py", "a2f79d92005bb469d649dacaf77cd350565b38e490dcbc8ab1f0923d2385351f"),
    "response-open-vectors.json": ("response_open_vectors.py", "9b577682ff234e4e98d95c100ab7df1a0126806591e179b0b455b209bdb3e12a"),
}
# The canonical full kernel receipt and log are authenticated separately from
# their printed theorem text, which intentionally retains the stock names.
KERNEL_RECEIPT = "bfbb7a5de6ef0071bcac92bb70cf919a1cfee517460aa5e6a0dfca4f11819f5a"
KERNEL_LOG = "b2d233114986ab2888735ab5912523d927ce93b2952ccf08f1f61f89db7f30f5"
CODE_NAMES = {
    "candidate_chacha_apply_mc": "chacha_apply",
    "candidate_chacha_block_mc": "chacha_block",
    "candidate_poly_key_mc": "poly_key",
    "candidate_poly_final_mc": "poly_final",
    "candidate_poly_block_mc": "poly_block",
    "poly_proc_mc": "poly_proc",
    "snow_public_memcpy_mc": "memcpy",
    "client_snow_decrypt_mc": "client_decrypt",
    "client_snow_stream_mc": "client_stream_apply",
    "client_aead_detached_decrypt_mc": "client_detached_decrypt",
    "client_aead_black_box_mc": "client_tag_byte",
}
UNCHANGED = {
    "CANDIDATE_CHACHA20_BULK_SUBROUTINE": {"chacha_apply"},
    "CANDIDATE_CHACHA20_BLOCK": {"chacha_block"},
    "CANDIDATE_POLY1305_FINAL": {"poly_final"},
    "CANDIDATE_POLY1305_PROC_BLOCK": {"poly_block", "poly_proc"},
    "CANDIDATE_MUSL_MEMCPY": {"memcpy"},
    "POLY1305_FULL_BLOCK_MAC": set(),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    raw = path.read_bytes()
    return gzip.decompress(raw) if raw.startswith(b"\x1f\x8b") else raw


def pinned_json(path, expected):
    data = read(path)
    require(sha(data) == expected, "different evidence " + str(path))
    return json.loads(data)


def definitions(statement):
    return {CODE_NAMES[word] for word in re.findall(r"\b\w+_mc\b", statement)}


def checked_inputs(stock, revised):
    base = pinned_json(DECODER / "client_response_open_evidence.json", STOCK_OPEN)
    require(sha(stock.read_bytes()) == base["client_elf_sha256"] == seal.STOCK
            and sha(revised.read_bytes()) == seal.REVISED, "different client ELF")
    for name, expected in base["input_sha256"].items():
        require(sha((ROOT/name).read_bytes()) == expected, "different stock input " + name)
    records = {}
    for name, (checker, expected) in PARENTS.items():
        record = pinned_json(REVISED_PROOF/name, expected)
        require(record["client_sha256"] == seal.REVISED
                and record["checker_sha256"] == sha((REVISED_PROOF/checker).read_bytes()),
                "different measured executable/checker in " + name)
        records[name] = record
    paths = records["response-open-paths.json"]
    require(paths["stock_open_sha256"] == STOCK_OPEN and paths["paths"].keys() == base["trace"].keys()
            and len(paths["paths"]) == 87, "different response authentication routes")
    for name, row in paths["paths"].items():
        require(all(row[k] == base["trace"][name][k] for k in ("obligations", "unsat_batches"))
                and set(row["unsat_batches"]) == {"Z3", "Bitwuzla"}
                and min(row["unsat_batches"].values()) > 0, "different symbolic checks " + name)
    vectors = records["response-open-vectors.json"]
    require(vectors["stock_open_evidence_sha256"] == STOCK_OPEN
            and vectors["revised_open_paths_sha256"] == PARENTS["response-open-paths.json"][1]
            and vectors["executed"] == base["executed"], "different executable vector suite")
    return base, records


def native_inventory(stock, revised, base):
    images = [stock.read_bytes(), revised.read_bytes()]
    symbols = [seal.symbols(stock), seal.symbols(revised)]
    out = {}
    for name, row in base["symbols"].items():
        address = int(row["pc"],16)
        original, new = (table[row["symbol"]] for table in symbols)
        require(original == (address,row["bytes"]) and new[1] == original[1], "different symbol range " + name)
        old_bytes, new_bytes = [seal.section(image, pc, size, 5)
                                for image,(pc,size) in zip(images, [original,new],strict=True)]
        require(sha(old_bytes) == row["sha256"], "different stock code " + name)
        out[name] = {"stock_pc":hex(address), "revised_pc":hex(new[0]), "bytes":new[1],
                     "stock_sha256":row["sha256"], "revised_sha256":sha(new_bytes),
                     "identical":old_bytes == new_bytes}
    require({k for k,v in out.items() if not v["identical"]} ==
            {"client_open","client_decrypt","client_detached_decrypt","client_stream_apply"},
            "different native change inventory")
    return out


def shared_imports(base, inventory):
    numerical = reference.read_json(reference.TRANSCRIPT)
    copy = reference.read_json(reference.COPY)
    terms = reference.read_json(reference.MARKERS)
    log = read(DECODER/"snow-open-complete-kernel.log.gz")
    require(sha(log) == copy["common_results"]["kernel_log_sha256"], "different original copy kernel")
    name = "CANDIDATE_MUSL_MEMCPY"
    text = log.decode()
    begin, end = "ZDR_THEOREM " + name + "\n", "\nZDR_END_THEOREM " + name + "\n"
    require(text.count(begin) == text.count(end) == 1, "ambiguous copy theorem in original kernel")
    terms[name] = text.split(begin)[1].split(end)[0]
    require(terms.keys() == UNCHANGED.keys() and set(reference.LEAVES) == set(terms) - {"POLY1305_FULL_BLOCK_MAC"},
            "different stock numerical imports")
    for name, term in terms.items():
        digest = sha(term.encode())
        original = (copy["common_results"]["statements_sha256"] if name == "CANDIDATE_MUSL_MEMCPY"
                    else numerical["all_statements_sha256"])
        require(digest == original[name] == base["hol_statement_sha256"][name], "different proved term " + name)
        require(definitions(term) == UNCHANGED[name] and all(inventory[k]["identical"] for k in UNCHANGED[name]),
                "changed machine definition in imported theorem " + name)
        if name in reference.LEAVES:
            symbol, _ = reference.LEAVES[name]
            require(term.startswith("|- forall pc ") and term.count("ensures arm") == 1
                    and symbol in UNCHANGED[name], "non-relocatable numerical import " + name)
    require(int(inventory["poly_proc"]["revised_pc"],16) == int(inventory["poly_block"]["revised_pc"],16)+348,
            "different POLY1305_PROC_BLOCK displacement")
    return {n:sha(t.encode()) for n,t in terms.items()}


def kernel_record(receipt_bytes, log, revised, base, *, archived):
    if archived:
        require(sha(receipt_bytes) == KERNEL_RECEIPT and sha(log) == KERNEL_LOG, "different completed revised kernel run")
    receipt = json.loads(receipt_bytes)
    require(receipt["passed"] is True and receipt["elf_sha256"] == seal.REVISED
            and receipt["whole_application"] is False and receipt["conditional_machine_theorems"] == []
            and receipt["logs"]["kernel.log"] == sha(log), "different revised kernel record")
    kernel = open_kernel.primitives.integration.native
    checked = kernel.validate_log(log.decode(), open_kernel.TARGETS)
    require(checked == receipt["theorems"] and set(checked) == set(open_kernel.TARGETS), "different closed theorem exports")
    files = receipt["verified_files"]

    def authenticated(name, digest):
        matches = [value for path,value in files.items() if Path(path).name == name]
        require(matches == [digest], "different or ambiguous kernel input " + name)

    upstream = {}
    for name, source in receipt["upstream"].items():
        require(source["archive_sha256"] == kernel.reuse.LOCK[name]["sha256"] and source["source_sha256"],
                "different upstream kernel inventory " + name)
        # These keys are archive-relative. They identify the locked sources
        # without tying an independent run to the original installation path.
        upstream[name] = {"archive_sha256":source["archive_sha256"],
                          "source_map_sha256":sha(json.dumps(source["source_sha256"], sort_keys=True,
                                                              separators=(",",":")).encode())}
    require(set(receipt["upstream"]) == {"s2n_bignum","hol_light"}, "missing pinned kernel source")
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        _, article, manifest = open_kernel.prepare(revised, temp)
        layout = json.loads(manifest.read_bytes())
        require(receipt["layout"] == layout, "different freshly extracted revision layout")
        for path in [article, manifest, *sorted(temp.glob("*.bin")), Path(open_kernel.__file__), Path(seal.__file__)]:
            authenticated(path.name, sha(path.read_bytes()))
        text = article.read_text()
        for name, term in checked.items():
            require(sha(term.encode()) == base["hol_statement_sha256"][name] and term.count("ensures arm") == 1,
                    "different revised closed statement " + name)
            # Its logical constant has the same printed name in both HOL sessions.
            # Check that each code definition in the revised term really imports
            # the designated image input for this run.
            for constant in set(re.findall(r"\b\w+_mc\b", term)):
                symbol = CODE_NAMES[constant]
                found = re.findall(r"^let " + constant + r" = .*?;;", text, flags=re.S|re.M)
                require(len(found)==1 and re.findall(r'"ZDR_CAND_(\w+)_BIN"', found[0]) == [symbol.upper()]
                        and symbol in layout, "unbound revised machine constant " + constant)
        return {"receipt_sha256":sha(receipt_bytes), "kernel_log_sha256":sha(log),
                "generated_article_sha256":sha(article.read_bytes()), "layout":layout, "upstream":upstream,
                "statements_sha256":{n:sha(t.encode()) for n,t in checked.items()}}


def verify(stock, revised, kernel_receipt, kernel_log, compare_receipt=None, compare_log=None):
    base, records = checked_inputs(stock, revised)
    inventory = native_inventory(stock, revised, base)
    shared = shared_imports(base, inventory)
    revised_hol = kernel_record(read(kernel_receipt), read(kernel_log), revised, base, archived=True)
    if compare_receipt is not None:
        candidate = kernel_record(read(compare_receipt), read(compare_log), revised, base, archived=False)
        # The archived result always passed first. Independently produced kernel
        # artifacts can contain absolute paths, different build products and
        # log timings; require equality of the actual mathematical inputs.
        for key in ("generated_article_sha256", "layout", "upstream", "statements_sha256"):
            require(candidate[key] == revised_hol[key], "independent kernel differs at " + key)
    require(set(shared) | set(revised_hol["statements_sha256"]) == set(base["hol_statement_sha256"]),
            "incomplete numerical import set")
    paths = records["response-open-paths.json"]["paths"]
    return {"schema":"fv-zdr-revised-arm64-response-open-v1", "checker_sha256":sha(Path(__file__).read_bytes()),
            "stock_client_sha256":seal.STOCK, "revised_client_sha256":seal.REVISED,
            "stock_numerical_composition_sha256":STOCK_OPEN, "parent_sha256":{k:v[1] for k,v in PARENTS.items()},
            "native_symbols":inventory, "unchanged_hol_sha256":shared, "revised_kernel":revised_hol,
            "native_call":base["call"], "revised_path_count":len(paths),
            "revised_checked_conditions":sum(v["obligations"] for v in paths.values()),
            "native_vectors":records["response-open-vectors.json"]["executed"],
            "composition":"HOL Light arithmetic interfaces and AArch64 symbolic execution",
            "scope":base["scope"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("revised", type=Path)
    parser.add_argument("--kernel-receipt", type=Path, default=REVISED_PROOF/"open-kernel.json.gz")
    parser.add_argument("--kernel-log", type=Path, default=REVISED_PROOF/"open-kernel.log.gz")
    parser.add_argument("--compare-kernel-receipt", type=Path, help="receipt from a separate genuine open_kernel.py replay")
    parser.add_argument("--compare-kernel-log", type=Path, help="full log from the same separate replay")
    args = parser.parse_args()
    if (args.compare_kernel_receipt is None) != (args.compare_kernel_log is None):
        parser.error("both comparison kernel paths are required")
    print(json.dumps(verify(args.stock, args.revised, args.kernel_receipt, args.kernel_log,
                            args.compare_kernel_receipt, args.compare_kernel_log), indent=2, sort_keys=True))
