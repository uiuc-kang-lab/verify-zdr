"""Qualify the initial state pair of each original exterior attachment."""

FORMAT = "fv-zdr/padded-v2-root-qualification-selection/v1"
STATEMENT = "fv-zdr/padded-v2-original-exterior-roots/v1"
ROOT_FIELDS = ("attachment_sha256", "node", "left_state_sha256", "right_state_sha256",
               "history_sha256", "public_history_sha256", "authority_sha256")


def load(descriptor, context, pricing, read_signed):
    pins = ("statement_sha256", "signature_sha256", "observer_key_sha256")
    pricing.fields(descriptor, ("format", *pins), "exterior root qualification selection")
    if descriptor["format"] != FORMAT:
        raise ValueError("unexpected exterior root qualification selection")
    roles = {f"exterior_root.{field}": descriptor[field] for field in pins}
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    statement = read_signed(descriptor)
    pricing.fields(statement, ("format", "context", "branches"), "signed exterior root qualification")
    if statement["format"] != STATEMENT or pricing.canonical(statement["context"]) != pricing.canonical(context):
        raise ValueError("signed exterior roots belong to a different experiment scope")
    branches = statement["branches"]
    if type(branches) is not dict:
        raise ValueError("expected qualified roots by exact compact branch digest")
    for pin, entry in branches.items():
        pricing.hash_pin(pin, "qualified exterior branch")
        pricing.fields(entry, ("attachment_law_sha256", "roots"), "qualified exterior branch roots")
        pricing.hash_pin(entry["attachment_law_sha256"], "original root attachment law")
        if type(entry["roots"]) is not list:
            raise ValueError("expected qualified exterior roots in original order")
    return branches, roles


def authorization(assignment, attachment_law, count):
    if assignment is None:
        return [None] * count
    if assignment["attachment_law_sha256"] != attachment_law or len(assignment["roots"]) != count:
        raise ValueError("qualified roots change the original ordered attachment law")
    return assignment["roots"]


def original(entry, root, node, roles, pricing):
    if entry is None:
        return False
    pricing.fields(entry, ROOT_FIELDS, "qualified exterior root")
    if node is None:
        raise ValueError("qualified exterior root has no original initial state pair")
    expected = {field: root[field] for field in ("attachment_sha256", "node")}
    expected.update({field: node[field] for field in ROOT_FIELDS[2:-1]})
    if any(type(entry[key]) is not type(value) or entry[key] != value for key, value in expected.items()):
        raise ValueError("qualified exterior root changes the original attachment, pair or history")
    pin = entry["authority_sha256"]
    pricing.hash_pin(pin, "original exterior root authority")
    roles[f"exterior_root.authority.{pin}"] = pin
    return True
