# Unsigned inputs for the padded ARM64 candidate

The input inspection found the candidate client and service, packed Qwen weights, and all ten tokenizer tables on this machine. Both executables matched the unsigned padded build receipt and passed the static ARM64 ELF check. The actual original development client, service and model were also hashed against their independently pinned archive. The model and tokenizer match that archive. The padded executables have their own identities. [Inspection evidence](padded-inputs-evidence.json) · [Candidate build](../../proof/padded-arm64/evidence.json) · [Development archive](../../assurance/evidence/reference-release-profiles.json)

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| Padded client | 5,144,704 | `e7cbdda0e9e49b1ea69fc3870120a805c5a7724cf0a953dd77f206f9fef10882` |
| Padded service | 10,451,688 | `0fb8a980070920b3721d8c250c9006bc05104b7bde60f9d448219c04808d536e` |
| Packed BF16 model | 1,192,099,840 | `a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9` |
| Ordered tokenizer tables | 10 files | `04fb07f784015e0dda4ccac84c598de685506066b2e8b1f5e625753ff68aa84a` |

The checker reconstructs the two staged protocol bodies using the build’s installer. In this run it also checked the retained staged file itself. At the documented caps of 16,392 and 61,440 bytes, the padded configuration digest is `eb99358663ba7e8e57740a918ed808a601b0ae115533b118ce34e8b8ab151eb7`. The staged protocol source hash is `75f74b6380ab413dc68639b72925f7206c0652c3a4b9e081a1342d9fe57416f2`. [Profile-binding check](../../proof/padded-profile-binding/README.md)

The 315-byte `deployment.json` has SHA-256 `bf3f126ed47c4b8b4b079837f7a7412be3633614b52feda96abeb821701fded0`. The offer commits to a different encoding containing the executable, model, tokenizer and configuration digests. That deployment identity is `11a77f7ac38af449b90635e0c011fa8e43b554d4f2d8b4f4d9d9cfe977ec13e6`. The inspection checked the five image-input files in a temporary directory using hard links to the candidate service and model. It checked the Dockerfile and model license against the checkout and compared the manifest bytes. EIF measurement and packaging are separate steps.

From the repository root, run the following command with a new output directory. It hashes inputs in place and writes only `deployment.json` and `input-inspection.json`. Include `--staged-protocol PATH`, `--development-inputs PATH`, or `--image PATH` to check those existing files too. The image path is the directory containing `service`, `model.bf16`, `deployment.json`, `MODEL-LICENSE`, and `Dockerfile`.

```bash
python3 -B tee/release/inspect_padded_inputs.py \
  --client target/padded-arm64/nitro-client \
  --service target/padded-arm64/nitro-service \
  --model .tools/qwen3/weights.bf16 \
  --output /tmp/padded-unsigned-inputs
```

For this run the original client, original service, a different model, and the unstaged protocol each failed when substituted for their candidate counterparts. Unit tests cover altered image components, output reuse, and refusal by the signed packager when given the unsigned inspection alone. [Tests](test_inspect_padded_inputs.py)

Signing and launch require a separate operator decision on the exact client, image, measurements, trust policy, signing and observer keys, and authorized host. The unsigned inspection supplies input identities only. It generates no signature, PCR values or operator authorization. [Signed package gate](../nitro/deploy/package.py)
