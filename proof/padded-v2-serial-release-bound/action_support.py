"""Load the signed legal-action registry for authorized public histories."""

FORMAT = "fv-zdr/padded-v2-legal-action-support-selection/v1"
STATEMENT = "fv-zdr/padded-v2-legal-action-support/v1"


def load(descriptor, expected_context, pricing, read_signed):
    """Authenticate the registry in its selected scope.

    The observer's qualification supplies completeness for the original
    legal-action relation. The loader checks the exact signed registry.
    """
    pins = ("statement_sha256", "signature_sha256", "observer_key_sha256")
    pricing.fields(descriptor, ("format", *pins), "legal-action support selection")
    if descriptor["format"] != FORMAT:
        raise ValueError("unexpected legal-action support selection")
    roles = {f"legal_action_support.{field}": descriptor[field] for field in pins}
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    body = read_signed(descriptor)
    pricing.fields(body, ("format", "context", "actions"), "signed legal-action support")
    if body["format"] != STATEMENT or pricing.canonical(body["context"]) != pricing.canonical(expected_context):
        raise ValueError("signed legal-action support belongs to a different original scope")
    if type(body["actions"]) is not dict:
        raise ValueError("expected legal-action sets by authorized public history")
    actions = {}
    for view, entries in body["actions"].items():
        pricing.hash_pin(view, "authorized public history")
        if type(entries) is not list:
            raise ValueError("expected a list of legal actions for every signed public history")
        allowed = set()
        for action in entries:
            pricing.hash_pin(action, "allowed action")
            if action in allowed:
                raise ValueError("repeated allowed action in one signed public history")
            allowed.add(action)
            roles[f"allowed_action.{action}"] = action
        actions[view] = frozenset(allowed)
    return actions, roles
