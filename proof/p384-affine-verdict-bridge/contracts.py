"""Interface correspondence for the selected verifier and field/order arithmetic."""
import hashlib
import json

PARENTS = {
    "proof/client-p384-affine/evidence.json": "4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7",
    "proof/client-p384-equation/evidence.json": "b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a",
    "proof/client-p384-field-inversion/evidence.json": "05fb49a60071a37f1a5f4b4dffe2964850c287f3f5e31ac3ccb04749e2051da1",
    "proof/client-p384-mont-context/evidence.json": "1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
    "proof/client-p384-mont-decode/evidence.json": "5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "proof/client-p384-mont-product/evidence.json": "d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e",
    "proof/client-p384-mont-short/evidence.json": "ca542d62e29796e865a7e12801dc7bea69a54bc5147835d219c2b7b6a3577a09",
    "proof/client-p384-native-contract/evidence.json": "446869b47dff461516bbfa13fc745e1628257191744522e023300b34e2b495d3",
    "proof/client-p384-remainder/evidence.json": "8d860770380acaae403a68550b21ce8e8ca3bada400b17743ece44a878f3f4f5",
    "proof/client-p384-verdict/evidence.json": "7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d",
    "proof/client-p384-wide-remainder/evidence.json": "711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def load_receipts(root, client):
    docs = {}
    for path, pin in PARENTS.items():
        raw = (root/path).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == pin, "changed proof parent "+path)
        doc = json.loads(raw)
        require(doc["client_sha256"] == client, "different native client "+path)
        docs[path.split("/")[1].removeprefix("client-p384-")] = doc
    return docs


def join(docs, prime, order, code, entries):
    affine = docs["affine"]
    field = docs["mont-context"]["contexts"]["field"]
    n_ctx = docs["mont-context"]["contexts"]["order"]
    require(int(field["modulus_hex"], 16) == prime and int(n_ctx["modulus_hex"], 16) == order
            and field["modulus_top"] == 6 and field["ri"] == 384 and prime != order,
            "wrong field/order pair")
    require(f"0x{prime:x}" == docs["mont-product"]["parameters"]["field"]["modulus"]
            == docs["mont-decode"]["parameters"]["field"]["modulus"]
            and int(docs["field-inversion"]["modulus_hex"], 16) == prime,
            "different decode, inversion or Montgomery-product modulus")
    mul = docs["mont-short"]
    all_tops = {(a, b) for a in range(7) for b in range(7)}
    require({tuple(p) for p in mul["distinct_factor_physical_top_pairs"]} == all_tops-{(6, 6)}
            and "separate output" in mul["proven_distinct_object_layouts"]
            and docs["mont-product"]["parameters"]["field"]["radix_inverse"] == hex(pow(1<<384,-1,prime)),
            "Montgomery multiplication is missing physical layouts")
    context = docs["native-contract"]
    require(context["consumer"]["point_mul"] == "0x3cbc84"
            and int(context["order_hex"], 16) == order, "different incoming scalar boundary")
    require("FIELD_POWER_INVERSE" in docs["field-inversion"]["field_hol_theorems"]
            and "P384_PROJECTIVE_X" in affine["arithmetic"]["closed_theorems"], "missing coordinate theorem")
    sites = ["0x3d3608 BN_from_montgomery", "0x3cc9a4 BN_set_word", "0x3cc9b8 BN_sub",
             "0x3cc9d8 BN_mod_exp_mont", "0x3d36a8 BN_mod_sqr", "0x3d3754 BN_mod_mul_montgomery"]
    for case in ("general_z", "general_multilimb_z"):
        trace = affine["native_paths"][case]
        require(trace["arithmetic_calls"] == sites and trace["callback_cut"] == "0x3a7950",
                "different affine arithmetic trace")
    require(affine["native_paths"]["unit_z"]["arithmetic_calls"] ==
            ["0x3d3608 BN_from_montgomery", "0x3d3640 BN_from_montgomery"]
            and affine["native_paths"]["infinity"]["callback_cut"] == "0x3cbd9c",
            "unit/infinity dispatcher differs")
    require(affine["routine_sha256"]["BN_mod_sqr"] == entries["BN_mod_sqr"]["sha256"]
            and code[0x3d36a8] == ("bl", "#0x3a80ac")
            and code[0x3cbcb8] == ("bl", "#0x3a7950")
            and code[0x3cbcc8] == ("bl", "#0x3a6fec"), "different square/reduction/comparison code")
    require(docs["remainder"]["callback_compare_results_checked"] == 13
            and all(entries[k]["sha256"] == docs["wide-remainder"]["linked_symbols"][k][2]
                    for k in ("BN_div", "bn_div_fixed_top", "bn_div_words",
                              "bn_mul_words", "bn_sub_words", "bn_add_words", "bn_correct_top")),
            "different native remainder helpers")
    equation = docs["equation"]
    statuses = {k: equation["callback"][k] for k in ("equality", "inequality", "infinity")}
    require(statuses == {"equality": 1, "inequality": 0, "infinity": -1}
            and "LINKED_CALLBACK_P384_WITNESS" in equation["hol"]["closed"],
            "different callback or mathematical verifier")
    client = docs["verdict"]
    for length in ("49", "97"):
        rows = client["cases_by_point_length"][length]
        require((rows["one"]["end"], rows["other_nonnegative"]["end"], rows["negative"]["end"],
                 rows["negative_allocation_failure"]["end"]) ==
                ("0x3831b0", "0x383440", "0x383440", "0x570c04"), "different outer ES384 status handling")
    return dict(point_mul_call="0x3cbc84", affine_call="0x3cbca0", ordinary_square_call="0x3d36a8",
                square_return="0x3d36ac", square_entry=entries["BN_mod_sqr"]["pc"],
                aliased_division_transfer="0x3a80f4", division_entry=entries["BN_div"]["pc"],
                order_reduction_call="0x3cbcb8", comparison_call="0x3cbcc8", callback_status=statuses,
                signature_test=client["signature_test"], success="0x3831b0", reject="0x383440",
                negative_status_box_allocation_failure="0x570c04", coordinate_theorem="P384_PROJECTIVE_X",
                group_verdict_theorem="LINKED_CALLBACK_P384_WITNESS")
