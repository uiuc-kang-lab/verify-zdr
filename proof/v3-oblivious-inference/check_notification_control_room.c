// Replay native Linux x86-64 recvmsg control layout, including alignment gaps.
#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

enum { CAPACITY = 80 };
_Static_assert(sizeof(struct cmsghdr) == 16 && sizeof(struct ucred) == 12, "native ABI");

static size_t record(unsigned char *expected, size_t room, int type,
                     const void *payload, size_t length)
{
    if (room < CMSG_LEN(0))
        return 0;
    size_t copied = room < CMSG_LEN(length) ? room - CMSG_LEN(0) : length;
    struct cmsghdr header = { .cmsg_len = CMSG_LEN(copied), .cmsg_level = SOL_SOCKET,
                              .cmsg_type = type };
    memcpy(expected, &header, sizeof(header));
    memcpy(expected + sizeof(header), payload, copied);
    return room < CMSG_SPACE(length) ? room : CMSG_SPACE(length);
}

static void check_pair(bool stamped)
{
    int fd[2], on = 1;
    assert(socketpair(AF_UNIX, SOCK_DGRAM, 0, fd) == 0);
    assert(setsockopt(fd[1], SOL_SOCKET, SO_PASSCRED, &on, sizeof(on)) == 0);
    if (stamped)
        assert(setsockopt(fd[1], SOL_SOCKET, SO_TIMESTAMPNS_NEW, &on, sizeof(on)) == 0);
    struct ucred ids = { .pid = getpid(), .uid = getuid(), .gid = getgid() };

    for (size_t room = 0; room <= CAPACITY; room++) {
        unsigned char bit = room % 2, value = 0, stamp[16];
        struct iovec iov = { .iov_base = &value, .iov_len = 1 };
        _Alignas(struct cmsghdr) unsigned char control[CAPACITY];
        struct msghdr msg = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = control,
                              .msg_controllen = sizeof(control) };
        assert(send(fd[0], &bit, 1, 0) == 1);
        if (stamped) {
            assert(recvmsg(fd[1], &msg, MSG_PEEK) == 1);
            struct cmsghdr *first = CMSG_FIRSTHDR(&msg);
            assert(first && first->cmsg_type == SO_TIMESTAMPNS_NEW &&
                   first->cmsg_len == CMSG_LEN(sizeof(stamp)));
            memcpy(stamp, CMSG_DATA(first), sizeof(stamp));
        }
        for (int peek = 1; peek >= 0; peek--) {
            unsigned char expected[CAPACITY];
            for (size_t i = 0; i < CAPACITY; i++)
                expected[i] = control[i] = (unsigned char)(i + room + 93 * peek);
            size_t used = stamped ? record(expected, room, SO_TIMESTAMPNS_NEW, stamp, sizeof(stamp)) : 0;
            used += record(expected + used, room - used, SCM_CREDENTIALS, &ids, sizeof(ids));
            msg.msg_controllen = room;
            assert(recvmsg(fd[1], &msg, peek ? MSG_PEEK : 0) == 1 && value == bit);
            assert(msg.msg_controllen == used);
            assert(msg.msg_flags == (room < (stamped ? 60u : 28u) ? MSG_CTRUNC : 0));
            assert(memcmp(control, expected, CAPACITY) == 0);
        }
    }
    close(fd[0]);
    close(fd[1]);
}

int main(void)
{
    check_pair(false);
    check_pair(true);
}
