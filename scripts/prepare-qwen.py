#!/usr/bin/env python3
"""Download a pinned checkpoint and export row-major FP32 weights for Rust."""
import hashlib
import json
import os
from pathlib import Path
os.environ.setdefault('HF_HUB_DISABLE_XET', '1')
from huggingface_hub import HfApi, snapshot_download
from safetensors import safe_open

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / '.tools/qwen3'
DEST.mkdir(parents=True, exist_ok=True)
LOCK = ROOT / 'models/qwen3-0.6b.json'
if LOCK.exists():
    revision = json.loads(LOCK.read_text())['revision']
else:
    revision = HfApi().model_info('Qwen/Qwen3-0.6B').sha
snapshot = Path(snapshot_download('Qwen/Qwen3-0.6B', revision=revision,
    cache_dir=str(DEST / 'hf'), allow_patterns=['*.json', '*.safetensors', '*.txt', '*.jinja', 'LICENSE']))
config = json.loads((snapshot / 'config.json').read_text())
for key, value in {'hidden_size': 1024, 'intermediate_size': 3072, 'head_dim': 128,
        'num_attention_heads': 16, 'num_key_value_heads': 8, 'num_hidden_layers': 28,
        'vocab_size': 151936, 'tie_word_embeddings': True, 'attention_bias': False,
        'rope_theta': 1000000, 'rms_norm_eps': 1e-6}.items():
    assert config[key] == value, (key, config[key])
files = {p.name: hashlib.file_digest(p.open('rb'), 'sha256').hexdigest()
         for p in sorted(snapshot.iterdir()) if p.is_file()}
if LOCK.exists():
    assert files == json.loads(LOCK.read_text())['files'], 'checkpoint hash mismatch'
else:
    LOCK.parent.mkdir(exist_ok=True)
    LOCK.write_text(json.dumps({'model': 'Qwen/Qwen3-0.6B', 'revision': revision, 'files': files}, indent=2) + '\n')
shapes = [('model.embed_tokens.weight', (151936, 1024))]
for layer in range(28):
    prefix = f'model.layers.{layer}.'
    shapes += [(prefix + name, shape) for name, shape in [
        ('input_layernorm.weight', (1024,)),
        ('self_attn.q_proj.weight', (2048, 1024)),
        ('self_attn.k_proj.weight', (1024, 1024)),
        ('self_attn.v_proj.weight', (1024, 1024)),
        ('self_attn.o_proj.weight', (1024, 2048)),
        ('self_attn.q_norm.weight', (128,)),
        ('self_attn.k_norm.weight', (128,)),
        ('post_attention_layernorm.weight', (1024,)),
        ('mlp.gate_proj.weight', (3072, 1024)),
        ('mlp.up_proj.weight', (3072, 1024)),
        ('mlp.down_proj.weight', (1024, 3072))]]
shapes += [('model.norm.weight', (1024,))]
with safe_open(snapshot / 'model.safetensors', framework='pt', device='cpu') as tensors:
    expected = {name for name, _ in shapes}
    assert set(tensors.keys()) in (expected, expected | {'lm_head.weight'})
    if 'lm_head.weight' in tensors.keys():
        import torch
        assert torch.equal(tensors.get_tensor('lm_head.weight'),
                           tensors.get_tensor('model.embed_tokens.weight')), 'untied output weights'
    with (DEST / 'weights.tmp').open('wb') as out:
        for name, shape in shapes:
            tensor = tensors.get_tensor(name)
            assert tuple(tensor.shape) == shape, (name, tensor.shape)
            tensor.float().numpy().astype('<f4', copy=False).tofile(out)
assert (DEST / 'weights.tmp').stat().st_size == 2384199680
(DEST / 'weights.tmp').replace(DEST / 'weights.f32')
(DEST / 'snapshot.txt').write_text(str(snapshot.resolve()))
print(f'Prepared {revision}', flush=True)
