"""Append the reified term proof to the qualified anonymous-responder-link graph."""
import check_issued_terms as checks
import reify


CRATE = 'issued_responder_terms'
DEPS = checks.IMPORTS
INPUTS = tuple(checks.HERE / name for name in (*checks.LOCALS, 'qualified-exports.json'))


def attach(work, entries, source_root):
    if CRATE in entries or any(dep not in entries for dep in DEPS):
        raise ValueError('expected the qualified anonymous responder link and its dependencies')
    game = checks.load_game(source_root)
    folder = work / CRATE
    folder.mkdir()
    path = folder / (CRATE + '.rs')
    path.write_text(checks.article(reify.generate(game)))
    entries[CRATE] = (path, DEPS)
