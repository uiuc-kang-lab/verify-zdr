# Authenticated response return on the client worker

For the enrolled direct framed client, successful `read_and_deliver` returns at `0xa72a5d`. The worker reaches qualification at `0xa73121` after **6,153 caller and response-constructor instructions**, plus the bodies of five deallocations and one socket close. The checker makes the 26-byte response backing and seven preserved stack padding bytes symbolic. It ranges over all 20 valid status/length pairs (complete with 10–26 bytes, or one of three other statuses with ten bytes). The constructor tests private fields, but every valid authenticated pair takes the same sequence of branches and addresses. The resulting response retains its allocation, validated status, logical length and exact body. [Enrolled native replay](check_worker_response_return.py)

The linked cleanup has one concrete source of variable instruction count. In the ordinary secondary-arena layout below, freeing the 50-byte response wire buffer compares its bytes 8–15 with glibc's thread-cache key. Those bytes are ciphertext already present on the public service connection. Equality adds 14 instructions with an empty destination bin. The 30-, 1,065- and 1,061-byte private workspaces reach deallocation cleared. The 1,085-byte request wire allocation exceeds the cache size classes in this layout. No authenticated response plaintext is freed before qualification.

| User-mode interval | Key miss | Key match |
|---|---:|---:|
| Caller and constructor | 6,153 | 6,153 |
| Free receive scratch | 74 | 74 |
| Free response wire | 74 | 88 |
| Free request wire | 173 | 173 |
| Free send scratch | 200 | 200 |
| Free request record | 200 | 200 |
| Close socket, including user syscall instruction | 61 | 61 |
| **Through qualifier entry boundary** | **6,935** | **6,949** |

The whole-interval replay executes the five frees on the same allocator state, including the updates left for subsequent frees. Its public model uses six adjacent live chunks in allocation order, a secondary arena, an empty unsorted bin and empty applicable thread-cache bins, one uncontended lock, a nonzero allocator key and a successful uncancelled close in a multi-threaded process. Both key comparison classes permit arbitrary private plaintext. The counts depend on the supplied allocator and kernel-return classes. The two signed captures did not record their heap state, the ciphertext word or the allocator key. [Complete runtime replay](check_worker_response_runtime.py)

```sh
python3 check_worker_response_return.py "$V3_BOOTSTRAP_CLIENT"
python3 check_worker_response_runtime.py "$V3_BOOTSTRAP_CLIENT" --rows-out /tmp/response-rows.json
```

The first checker rejects changes to the returned status and the worker's saved result word. The second emits ordered instruction addresses and all accessed address/size pairs for each key class. Kernel work and asynchronous interventions remain outside these user-mode counts.

A continuous replay from the same delivery return takes another **253 instructions** through eligibility, the warm uncontended clock read and successful slot publication, for **7,188** or **7,202** instructions in total. It places no new values in the response or its padding at the qualifier boundary. For arbitrary validated status, used length, authenticated body and admission bit it proves that the slot contains the unchanged response and that its readiness byte equals the independently evaluated record predicate, admission, and strict-before-deadline condition. The clock class has a stable vDSO sequence, no retry and the modeled public timestamp. [Worker publication join](check_worker_response_publish.py)

```sh
python3 check_worker_response_publish.py "$V3_BOOTSTRAP_CLIENT" "$V3_WORKER_BZIMAGE"
```

The live coordinator fixture runs the post-return instructions on the worker's existing stack with its original closure, TLS identity and allocator cookie. Starting at the successful authenticated-delivery ABI, the two allocator classes execute 6,935 and 6,949 instructions, respectively. Both continue through the same 253 worker publication instructions, 392 coordinator instructions and 204 dispatcher instructions. The 392 include 123 before publication and 269 afterwards. The checker exercises timely admission, timely refusal, late completion and an invalid response tag. The delivery ABI, ordinary allocator arena, cache contents and ciphertext class are supplied at the start of this interval. Reproduce with `check_worker_response_join.py CLIENT BZIMAGE` in the enrolled native-proof environment.

The physical prefix theorem accepts per-run task identities, user-mode counts and ordered worker PCs. Repeated PCs resolve through their visit ordinals. Reaching the last post-delivery PC yields the full 6,935 or 6,949 for that worker. For a completed replay of this publication and notification order, the combined charge is 7,784 or 7,798, plus separately accounted interleaved work. An earlier stop charges only the observed prefixes. The theorem requires the stated causal order and the enrolled public allocator class. A capture can use it where those inputs are available.
