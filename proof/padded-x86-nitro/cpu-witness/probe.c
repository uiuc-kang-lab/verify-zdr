#define _GNU_SOURCE
#include <cpuid.h>
#include <fcntl.h>
#include <linux/vm_sockets.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <unistd.h>

/* Four little-endian feature words per eligible guest CPU, indexed by CPU ID.
   A fresh connection supplies only the 32-byte nonce. */
struct row { uint32_t cpu, ecx1, edx1, ebx7, xcr0; };
struct nsm_buffer { uint64_t address, length; };
struct nsm_message { struct nsm_buffer request, response; };

int main(void) {
    struct sockaddr_vm endpoint = {.svm_family = AF_VSOCK, .svm_cid = VMADDR_CID_ANY, .svm_port = 5108};
    int listener = socket(AF_VSOCK, SOCK_STREAM, 0);
    if (listener < 0 || bind(listener, (void *)&endpoint, sizeof(endpoint)) || listen(listener, 1)) return 1;
    int peer = accept(listener, NULL, NULL);
    unsigned char nonce[32];
    if (peer < 0 || recv(peer, nonce, sizeof(nonce), MSG_WAITALL) != sizeof(nonce)) return 2;

    cpu_set_t available;
    if (sched_getaffinity(0, sizeof(available), &available)) return 3;
    struct row rows[2];
    size_t count = 0;
    for (int cpu = 0; cpu < CPU_SETSIZE; cpu++) {
        if (!CPU_ISSET(cpu, &available)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        if (count == 2 || sched_setaffinity(0, sizeof(one), &one) || sched_getcpu() != cpu) return 4;
        unsigned int a, b, c, d, xcr = 0;
        if (__get_cpuid_max(0, NULL) < 7) return 5;
        __cpuid_count(1, 0, a, b, c, d);
        struct row row = {.cpu = cpu, .ecx1 = c, .edx1 = d};
        if ((c & (3u << 26)) == (3u << 26))
            __asm__ volatile ("xgetbv" : "=a"(xcr), "=d"(d) : "c"(0));
        __cpuid_count(7, 0, a, b, c, d);
        row.ebx7 = b;
        row.xcr0 = xcr;
        rows[count++] = row;
    }
    if (count != 2 || sched_setaffinity(0, sizeof(available), &available)) return 6;

    /* CBOR {Attestation: {user_data: bytes(40), nonce: bytes(32), public_key: null}} */
    _Static_assert(sizeof(rows) == 40, "unexpected guest word layout");
    const char prefix[] = "\xa1\x6b" "Attestation" "\xa3\x69" "user_data" "\x58\x28";
    const char middle[] = "\x65" "nonce" "\x58\x20";
    const char suffix[] = "\x6a" "public_key" "\xf6";
    unsigned char request[256], response[12288];
    size_t n = 0;
#define APPEND(src, len) do { memcpy(request+n, src, len); n += len; } while (0)
    APPEND(prefix, sizeof(prefix)-1);
    APPEND(rows, sizeof(rows));
    APPEND(middle, sizeof(middle)-1);
    APPEND(nonce, sizeof(nonce));
    APPEND(suffix, sizeof(suffix)-1);
    struct nsm_message msg = {{(uintptr_t)request, n}, {(uintptr_t)response, sizeof(response)}};
    int fd = open("/dev/nsm", O_RDWR);
    if (fd < 0 || ioctl(fd, _IOWR(0x0a, 0, struct nsm_message), &msg) || msg.response.length > sizeof(response)) return 7;
    for (size_t sent = 0; sent < msg.response.length;) {
        ssize_t size = write(peer, response+sent, msg.response.length-sent);
        if (size <= 0) return 8;
        sent += size;
    }
    close(peer);
    return 0;
}
