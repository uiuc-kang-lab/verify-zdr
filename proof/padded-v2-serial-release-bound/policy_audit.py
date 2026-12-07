"""Load the independently selected public-view replay of the original host."""
FORMAT = "fv-zdr/padded-v2-original-host-policy-replay/v1"
LAWFUL_SELECTED_POLICY = "fv-zdr/padded-v2-lawful-selected-policy/v1"
LAWFUL_SCOPE = ("host_policy_sha256", "host_law_sha256", "all_action_support_sha256", "terminal_test_sha256")


def validate(document, law_pin, support, pricing):
    pricing.fields(document, ("format", "host_law_sha256", "policy_sha256", "terminal_test_sha256",
                              "initial_public_history_sha256", "public_replies", "choices"),
                   "original host policy replay")
    if document["format"] != FORMAT or document["host_law_sha256"] != law_pin:
        raise ValueError("host policy replay belongs to a different original tape law")
    roles = {key: document[key] for key in ("policy_sha256", "terminal_test_sha256",
                                           "initial_public_history_sha256")}
    projections, tapes = document["public_replies"], document["choices"]
    if type(projections) is not dict or type(tapes) is not dict or tapes.keys() != set(support):
        raise ValueError("host policy replay must cover the selected original tape support")
    for complete, visible in projections.items():
        pricing.hash_pin(complete, "original complete reply")
        roles[f"original_reply.{complete}"] = complete
        pricing.hash_pin(visible, "authorized public reply")
        roles[f"public_reply.{visible}"] = visible
    for choices in tapes.values():
        if type(choices) is not dict:
            raise ValueError("expected original action choices by public view")
        for view, action in choices.items():
            pricing.hash_pin(view, "original public history")
            if action is not None:
                pricing.hash_pin(action, "original host action")
                roles[f"selected_action.{action}"] = action
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    return roles


def verify_lawful_witness(document, policy, actions, expected_context, pricing):
    """Validate the selected stop-default map against the signed action registry."""
    pricing.fields(expected_context, LAWFUL_SCOPE, "lawful selected-policy scope")
    pricing.fields(document, ("format", "context", "default", "policy_correspondence_sha256"),
                   "lawful selected-policy witness")
    if (document["format"] != LAWFUL_SELECTED_POLICY
            or pricing.canonical(document["context"]) != pricing.canonical(expected_context)
            or any(policy[name] != expected_context[name] for name in ("host_law_sha256", "terminal_test_sha256"))):
        raise ValueError("lawful selected-policy witness belongs to a different original scope")
    if document["default"] != "stop":
        raise ValueError("lawful selected-policy witness requires a Stop default")
    authority = document["policy_correspondence_sha256"]
    pricing.hash_pin(authority, "original stop-default policy correspondence")
    # validate() has already checked the replay covers all original positive tapes.
    for choices in policy["choices"].values():
        for view, action in choices.items():
            if action is not None and action not in actions.get(view, ()):
                raise ValueError("selected policy choice is outside the signed legal action set")
    return authority
