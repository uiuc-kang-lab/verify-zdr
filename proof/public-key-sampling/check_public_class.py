"""Replay the public cofactor-class theorem and its connection to the Noise game."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

from check_rfc7748_quotient import HERE, ROOT, integration
import stock_bytecode


ARTICLES = [HERE / name for name in ('rfc7748_quotient.ml', 'rfc7748_honest_shared.ml',
                                     'rfc7748_public_class.ml', 'rfc7748_public_honest.ml',
                                     'rfc7748_public_twist.ml')]
EXPORTS = '''NOISE_PUBLIC_DOUBLE NOISE_PUBLIC_INITIAL_PAIR NOISE_PUBLIC_LADDER_EIGHT NOISE_PUBLIC_PROJECT_PAIR
NOISE_PUBLIC_THREE_DOUBLINGS NOISE_PUBLIC_CLASS_BOUND NOISE_PUBLIC_LIFT NOISE_PUBLIC_CLASS_ACTION
NOISE_PUBLIC_CLASS_EQUALITY NOISE_PUBLIC_EXTENSION_INJECTIVE NOISE_PUBLIC_NUMERICAL_COMPOSE
NOISE_PUBLIC_CLAMP_FACTOR NOISE_PUBLIC_RFC_FACTOR NOISE_PUBLIC_CLASS_DH NOISE_PUBLIC_TABLE_MEMBERSHIP
NOISE_PUBLIC_BASE_DECODE NOISE_PUBLIC_BASE_CLASS NOISE_PUBLIC_BASE_RECOVERY NOISE_PUBLIC_HONEST_CLASSES
NOISE_PUBLIC_HONEST_NONZERO NOISE_PUBLIC_NONZERO_FIBRE NOISE_PUBLIC_HONEST_FIBRE NOISE_MONT_DOUBLE_SIDE
NOISE_MONT_SQUARE_TRANS NOISE_MONT_EIGHT_SIDE NOISE_MONT_SQUARE_CANCEL NOISE_MONT_TWIST_EIGHT
NOISE_MONT_AFFINE_SIDE NOISE_MONT_FINITE_TWIST_SEPARATION'''.split()


def game_inputs():
    key = '.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl'
    lock = ROOT/'proof/noise/tools.lock.json'
    game = ROOT/'proof/noise/NK-contexts.cv'
    library = ROOT/key
    measured = hashlib.sha256(library.read_bytes()).hexdigest()
    if measured != json.loads(lock.read_bytes())['reference_hashes'][key]:
        raise ValueError('different Curve25519 game library')
    reference = library.read_text()
    for term in ('pow_k(X) = red(X)^k', 'red(X) = (X \\modop 2^{255})\\modop p', 'subG also contains elements of the twist'):
        if term not in reference:
            raise ValueError('could not bind the stated public projection')
    previous = ROOT/'proof/noise-packets/length-dummy-evidence.json'
    packet = json.loads(previous.read_bytes())['packet']
    if (measured != packet['library_sha256'] or hashlib.sha256(game.read_bytes()).hexdigest() !=
            packet['input_sha256']['proof/noise/NK-contexts.cv']):
        raise ValueError('different library or context from the replicated traffic game')
    context = game.read_text()
    if context.count('pow8(E_i_pub_rcvd) = pow8(E_i_pub_sent[j,context])') != 1:
        raise ValueError('different responder eligibility condition')
    names = [name for article in ARTICLES[-3:] for name in re.findall(r'^let (NOISE_\w+) =', article.read_text(), re.M)]
    if names != EXPORTS:
        raise ValueError('different public cofactor articles')
    return [lock, game, library, previous]


def footer():
    return ('List.iter (fun th -> if frees(concl th) <> [] then failwith "free theorem variable") ['
            + '; '.join(EXPORTS) + '];;\n' + integration.native.proof_footer(EXPORTS))


def driver():
    return ''.join(f'loadt {json.dumps(str(article))};;\n' for article in ARTICLES) + footer()


def cold(tools, output, timeout):
    if tools.is_relative_to(output) or output.is_relative_to(tools):
        raise ValueError('choose separate tools and output directories')
    native = integration.native
    output.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='public-class-',dir=output))
    inputs = [*ARTICLES, *game_inputs(), Path(__file__), Path(stock_bytecode.__file__),
              Path(integration.__file__), Path(native.__file__), ROOT/'proof/crypto-reuse/curves/lock.json']
    files = {str(p):native.sha(p) for p in inputs}
    result = stock_bytecode.replay(native, tools, work, False, timeout, files, ARTICLES, EXPORTS)
    (work/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(work/'receipt.json')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--driver',action='store_true',help='print the standalone HOL Light proof driver')
    parser.add_argument('--tools',type=Path,help='dedicated, previously provisioned pinned HOL Light and s2n tools directory')
    parser.add_argument('--output',type=Path,help='parent directory for the fresh cold replay')
    parser.add_argument('--timeout-seconds',type=int,default=14400)
    args = parser.parse_args()
    if args.driver:
        game_inputs()
        print(driver())
    elif args.tools and args.output and args.timeout_seconds > 0:
        cold(args.tools.resolve(),args.output.resolve(),args.timeout_seconds)
    else:
        parser.error('provide --driver or both --tools and --output with a positive timeout')
