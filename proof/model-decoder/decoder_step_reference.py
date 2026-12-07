"""Finite BF16 checkpoint reference from public token IDs and immutable weights."""

import numpy as np
from attention_vectors import exp_reference
from check_heads import source_table
from check_norm_call import LAYER_SIZE, MODEL_BYTES, VOCAB, WEIGHTS, WIDTH
from layer_entry_vectors import rotate
from matvec_vectors import checkpoint_matrix
from norm_call_vectors import expanded, reference


def floats(data):
    return np.frombuffer(data, dtype="<f4")


def plus(left, right):
    return np.add(floats(left), floats(right)).tobytes()


def attention(query, history):
    q = floats(query).reshape(16, 128)
    # Each term is rounded before it is added in source channel order.
    # Row h reads KV head h/2. Starting from +0 also preserves the signed-zero case.
    scores = []
    for key, _ in history:
        k = floats(key).reshape(8, 128).repeat(2, axis=0)
        products = np.multiply(q, k)
        acc = np.zeros(16, dtype="<f4")
        for j in range(128):
            acc = np.add(acc, products[:, j])
        scores.append(np.divide(acc, np.sqrt(np.float32(128))))
    best = np.maximum.reduce(scores)
    exps = [
        np.array([exp_reference(x) for x in np.subtract(s, best)], dtype="<f4")
        for s in scores
    ]
    den = np.zeros(16, dtype="<f4")
    for numerator in exps:
        den = np.add(den, numerator)
    result = np.zeros((16, 128), dtype="<f4")
    for numerator, (_, value) in zip(exps, history, strict=True):
        w = np.divide(numerator, den).reshape(16, 1)
        v = floats(value).reshape(8, 128).repeat(2, axis=0)
        result = np.add(result, np.multiply(w, v))
    return result.tobytes()


def norm(model, offset, x):
    model.seek(offset)
    return reference(x, model.read(2048))


def decode(model, tokens):
    table = np.frombuffer(source_table(), dtype="<f4").reshape(2048, 128)
    records = [[] for _ in range(28)]
    cache = bytearray()
    for pos, token in enumerate(tokens):
        if not 0 <= token < VOCAB or pos >= len(table):
            raise ValueError("illegal token or context")
        model.seek(2 * WIDTH * token)
        x = expanded(model.read(2 * WIDTH))
        for layer in range(28):
            base = WEIGHTS + layer * LAYER_SIZE

            def matrix(offset, rows, data, base=base):
                return checkpoint_matrix(model, base + 2 * offset, rows, data)

            nx = norm(model, base, x)
            q = rotate(model, base + 2 * 6292480, matrix(1024, 2048, nx), table[pos])
            k = rotate(model, base + 2 * 6292608, matrix(2098176, 1024, nx), table[pos])
            v = matrix(3146752, 1024, nx)
            records[layer].append((k, v))
            cache.extend(k + v)
            residual = plus(x, matrix(4195328, 1024, attention(q, records[layer])))
            nx = norm(model, base + 2 * 6292736, residual)
            gate = floats(matrix(6293760, 3072, nx))
            up = floats(matrix(9439488, 3072, nx))
            den = np.add(
                np.array([exp_reference(-v) for v in gate], dtype="<f4"), np.float32(1)
            )
            gated = np.multiply(np.divide(gate, den), up).tobytes()
            x = plus(residual, matrix(12585216, 1024, gated))
        logits = checkpoint_matrix(model, 0, VOCAB, norm(model, MODEL_BYTES - 2048, x))
        if not np.isfinite(floats(logits)).all():
            raise ValueError("nonfinite checkpoint logits require raw canonicalization")
        yield bytes(cache), logits
