# Native client first-flight writes

The selected client begins at `0x383528` with its saved 48-byte Noise first flight at `SP+0x30`. It writes the four-byte header `00 00 00 30` to `SP+0xb80`. Two loops submit the header and then the saved packet on the same borrowed TCP stream. The earlier client proof connects the packet in that slot to the original handshake writer. [Previous client evidence](client-second-evidence.json)

For an arbitrary completed prefix of either extent, the machine proof follows the client, Rust, and musl instructions to Linux `sendto(fd, base + prefix, extent − prefix, MSG_NOSIGNAL, NULL, 0)`. The file descriptor comes from the same stream on both paths. The checks cover the direct and cancellation-checked syscall instructions for ordinary non-cancelled execution. On a negative return the original code sets thread-local errno, initializes Rust's OS error callbacks if needed, and invokes the linked error classifier. The 122-byte immutable lookup table and its default branch cover every Linux errno from 1 through 4095. [Native proof](first_flight_client.py)

| Kernel return | Client continuation |
| --- | --- |
| Positive count up to the remaining extent | Advances by that count. A short write submits the remaining suffix. The last header byte leads to payload setup and the last payload byte to reply-read setup at `0x3835b4`. |
| `-EINTR` | Retries at the same loop head with the same cursor. |
| Zero or any other Linux errno | Keeps the cursor, records client I/O error tags 3 and 2 and enters common cleanup at `0x3838f8`. |

The induction applies to arbitrarily interleaved short writes and interruptions. A sequence consisting entirely of interruptions may continue indefinitely. The kernel contract supplies consumption of the returned byte count on the connected stream, with unchanged userspace input and stable thread state. A faithfully delivered stream prefix is an additional premise when relating submission to another process's observations.

The check covers 32 native paths, 4,982 obligations and nine semantic mutations, including changed packet storage, syscall number, flags, retry status, error class and cursor advance. Both Z3 and Bitwuzla discharge the obligations. [Replay evidence](first_flight_client_evidence.json)

With the repository's Triton 1.0.0rc4 dependencies installed, run from the repository root.

```sh
python3 proof/model-decoder/check_first_flight_client.py SELECTED_CLIENT_ELF
```
