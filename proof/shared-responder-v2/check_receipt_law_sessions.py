"""Replay the issued receive rule on registered Snow channels and stop at each receipt-write boundary."""
import argparse
import json
from pathlib import Path
import tempfile

import check_registered_receipt_sessions as previous
import check_registered_receipt_law as formal

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE / 'registered-receipt-sessions.json'
PREVIOUS_SHA = '36e7ede3658635b1cd17021797c8a8688514b9d9d670e7b1986bfe80894306f4'
PROOF = HERE / 'registered-receipt-law-evidence.json'
PROOF_SHA = '0fd8a44164bfb6d99d7b449e6cb1129df091328540ae0784ae4421ca147e6a74'
SUPPORT = HERE / 'receipt_law_sessions.rs.in'
STOPS = (0, 2, 4, 11, 18, 25, 32, 36)
sha = previous.sha
once = previous.once


def exercise(cargo):
    game = cargo / 'old_traffic.rs'
    if sha(game) != '4c50964cb67d88e793ea9bdf4e8d47a5157dd378914b7568586ef71e5478323b':
        raise ValueError('different ordinary Snow game')
    original = 'let out = if opened.is_some() { Out::Receipt(digest(&ciphertext)) } else { Out::Silent };'
    game.write_text(once(game.read_text(), original, '''let out = authenticated_receipt_route::issued_receipt_term::after_open::<crate::Check>(
                    opened.is_some(), &ciphertext);
                if let Out::Receipt(bytes) = &out {
                    crate::RECEIVED.with(|trace| trace.borrow_mut().push((call.context,call.session,ciphertext,*bytes)));
                }'''))
    main = cargo / 'main.rs'
    code = main.read_text()
    begin, end = code.index('#[derive(Default)]\nstruct ReadyHost'), code.index('struct SameAnswer;')
    code = code[:begin] + SUPPORT.read_text() + '\n' + code[end:]
    code = once(code, 'fn exercise(d: &Deployment, model: &PublicModel<\'_, HashModel>) {',
                'fn exercise(d: &Deployment, model: &PublicModel<\'_, HashModel>, stop: Option<usize>) {')
    clear = '        LEGACY_FLIGHTS.with(|f| f.borrow_mut().clear());'
    code = once(code, clear, '        RECEIVED.with(|log| log.borrow_mut().clear());\n' + clear)
    for slot in range(2):
        call = f'if slot == {slot} {{ owner.record_installation(&mut ledger); }}'
        checked = 'checked_port(owner.observe_game_receipt::<Check,_,_,_,_,_>(&mut ledger).check, slot, context, &old_response);'
        code = once(code, call, f'if slot == {slot} {{ {checked} }}')
    for name in ('wire_host','old_host'):
        code = once(code, f'let mut {name} = ReadyHost::default();', f'let mut {name} = ShortHost::default();')
    code = once(code, '            for size in [4, 32] {', '''            let digest = sha2::Sha256::digest(&old_response[4..]);
            let canonical = [32u32.to_be_bytes().as_slice(), digest.as_slice()].concat();
            for (offered, count) in [(4,2), (2,2), (32,7), (25,7), (18,7), (11,7), (4,4), (0,0)] {
                if slot==0 && stop==Some(receipt.len()) {
                    let result = owner.step(token, &mut cuts, &mut app, &mut wire_host,
                        &mut ledger, &mut old_host, private).unwrap();
                    assert!(!result.client && result.record.is_none());
                    assert!(wire_host.flushes.is_empty() && old_host.flushes.is_empty());
                    return;
                }
                if offered == 0 { break; }''')
    code = once(code, 'let bytes = accepted(row.v2, socket, size);', 'let bytes = transferred(row.v2, socket, offered, count);')
    code = once(code, 'accepted(row.old, socket, size)', 'transferred(row.old, socket, offered, count)')
    code = once(code, '                receipt.extend(bytes);', '''                receipt.extend(bytes);
                assert_eq!(receipt, canonical[..receipt.len()]);
                assert_eq!(wire_host.writes, old_host.writes);''')
    for name in ('wire_host','old_host'):
        code = once(code, name+'.check_receipt(socket);', 'assert_eq!('+name+'.flushes, vec![socket]);')
    code = once(code, '        assert_eq!(audit.borrow().received, returned_records);',
                '        assert!(stop.is_none());\n        assert_eq!(audit.borrow().received, returned_records);')
    code = once(code, '    exercise(&d, &model);', '    for prefix in ' + json.dumps(STOPS) + ''' {
        exercise(&d, &model, Some(prefix));
    }
    exercise(&d, &model, None);''')
    main.write_text(code)


def replay(work, weights):
    if sha(PROOF) != PROOF_SHA:
        raise ValueError('different qualified receipt rule')
    if sha(PREVIOUS) != PREVIOUS_SHA:
        raise ValueError('different registered native verification')
    before = json.loads(PREVIOUS.read_bytes())
    cargo, prior_nodes, *_ = previous.build(work)
    main = cargo / 'main.rs'
    if sha(main) != before['source_sha256']['main.rs'] or sha(cargo/'legacy.rs') != before['source_sha256']['legacy.rs']:
        raise ValueError('different registered fixture sources')
    updated = work / 'game'
    updated.mkdir()
    _, nodes, counts, changed, _, files = formal.stage(updated)
    proof = json.loads(PROOF.read_bytes())
    trees = {name: previous.verified.prior.source_tree(nodes[name][0].parent) for name in changed}
    if (trees != proof['new_trees_sha256'] or counts != proof['verified']
            or proof['source_sha256'] != formal.source_hashes(files)
            or proof['dependency_closure'] != previous.verified.prior.previous.joint.inputs(nodes)):
        raise ValueError('different receipt rule verification graph')
    for name, (library, dependencies) in nodes.items():
        manifest = cargo / name / 'Cargo.toml'
        if name == 'tokenizer_std_specs' or not manifest.is_file():
            continue
        old, old_deps = prior_nodes[name]
        if dependencies != old_deps:
            raise ValueError('different ordinary dependencies for ' + name)
        manifest.write_text(once(manifest.read_text(), 'path=' + json.dumps(str(old)), 'path=' + json.dumps(str(library))))
    exercise(cargo)
    packages = previous.base.execute(cargo, weights)
    if packages != before['registry_packages']:
        raise ValueError('different ordinary package count')
    return {'registered_clients': 2, 'original_finish_order': before['original_finish_order'],
            'stopped_before_flush_at_bytes': list(STOPS), 'completed_both_and_delivered': True,
            'native_predecessor_sha256': PREVIOUS_SHA, 'proof_receipt_sha256': sha(PROOF),
            'registry_packages': packages, 'verified_sources_sha256': trees,
            'source_sha256': {p.name: sha(p) for p in (Path(__file__), SUPPORT, main,
                                                       cargo/'legacy.rs', cargo/'old_traffic.rs')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', type=Path, default=previous.base.matched.ROOT / '.tools/qwen3/weights.bf16')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
