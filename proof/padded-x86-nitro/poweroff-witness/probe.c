#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/capability.h>
#include <linux/vm_sockets.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/klog.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/vfs.h>
#include <unistd.h>

struct buffer { uint64_t address, length; };
struct message { struct buffer request, response; };
struct observation {
    char format[8];
    int32_t log_capacity, log_bytes, linux_banners, banners, sleep_states, missing_rsdp, interpreter_disabled;
    int32_t sysfs_type, acpi_tables, cap_sys_boot, parent_pid;
};
static char logs[(4 << 20) + 1];

static void scan_log(struct observation *out) {
    int capacity = klogctl(10, NULL, 0);
    out->log_capacity = capacity;
    if (capacity <= 0) {
        out->log_bytes = capacity < 0 ? -errno : -EOVERFLOW;
        return;
    }
    if ((size_t)capacity >= sizeof(logs)) capacity = sizeof(logs)-1;
    int bytes = klogctl(3, logs, capacity);
    if (bytes <= 0 || bytes > capacity) {
        out->log_bytes = bytes < 0 ? -errno : -ENODATA;
        return;
    }
    logs[bytes] = 0;
    out->log_bytes = bytes;
    char *saved = NULL;
    for (char *line = strtok_r(logs, "\n", &saved); line; line = strtok_r(NULL, "\n", &saved)) {
        if (strstr(line, "Linux version ")) ++out->linux_banners;
        if (strstr(line, "A valid RSDP was not found")) ++out->missing_rsdp;
        if (strstr(line, "ACPI: Interpreter disabled.")) ++out->interpreter_disabled;
        const char prefix[] = "ACPI: PM: (supports";
        char *pos = strstr(line, prefix);
        if (!pos) continue;
        ++out->banners;
        pos += sizeof(prefix) - 1;
        while (pos[0] == ' ' && pos[1] == 'S' && pos[2] >= '0' && pos[2] <= '5') {
            out->sleep_states |= 1 << (pos[2] - '0');
            pos += 3;
        }
        if (strcmp(pos, ")")) out->sleep_states = -EINVAL;
    }
}

static void collect(struct observation *out) {
    scan_log(out);
    struct statfs fs;
    if (!statfs("/sys", &fs) && fs.f_type != 0x62656572)
        mount("sysfs", "/sys", "sysfs", MS_RDONLY | MS_NOSUID | MS_NODEV | MS_NOEXEC, NULL);
    out->sysfs_type = statfs("/sys", &fs) ? -errno : fs.f_type;
    struct stat tables;
    if (!stat("/sys/firmware/acpi/tables", &tables)) out->acpi_tables = S_ISDIR(tables.st_mode);
    else out->acpi_tables = -errno;
    struct __user_cap_header_struct header = { _LINUX_CAPABILITY_VERSION_3, 0 };
    struct __user_cap_data_struct caps[2];
    out->cap_sys_boot = syscall(SYS_capget, &header, caps) ? -errno : (int)((caps[0].effective >> CAP_SYS_BOOT) & 1);
    out->parent_pid = getppid();
}

int main(void) {
    struct sockaddr_vm addr = {.svm_family=AF_VSOCK, .svm_cid=VMADDR_CID_ANY, .svm_port=5108};
    int listener = socket(AF_VSOCK, SOCK_STREAM, 0);
    if (listener < 0 || bind(listener,(void *)&addr,sizeof(addr)) || listen(listener,1)) return 1;
    int peer = accept(listener,NULL,NULL);
    unsigned char nonce[32];
    if (peer < 0 || recv(peer,nonce,sizeof(nonce),MSG_WAITALL) != sizeof(nonce)) return 2;
    struct observation data = {.format="PWRBOOT1"};
    collect(&data);
    _Static_assert(sizeof(data)==52, "CBOR byte string size");
    const char prefix[] = "\xa1\x6b" "Attestation" "\xa3\x69" "user_data" "\x58\x34";
    const char middle[] = "\x65" "nonce" "\x58\x20";
    const char suffix[] = "\x6a" "public_key" "\xf6";
    unsigned char request[sizeof(prefix)+sizeof(middle)+sizeof(suffix)-3+sizeof(data)+sizeof(nonce)];
    size_t used = 0;
#define APPEND(ptr, size) do { memcpy(request+used, ptr, size); used += size; } while (0)
    APPEND(prefix, sizeof(prefix)-1);
    APPEND(&data, sizeof(data));
    APPEND(middle, sizeof(middle)-1);
    APPEND(nonce, sizeof(nonce));
    APPEND(suffix, sizeof(suffix)-1);
    unsigned char response[12288];
    struct message msg = {{(uintptr_t)request,used},{(uintptr_t)response,sizeof(response)}};
    int fd = open("/dev/nsm",O_RDWR);
    if (fd < 0 || ioctl(fd,_IOWR(0x0a,0,struct message),&msg) || msg.response.length > sizeof(response)) return 4;
    for (size_t sent=0; sent<msg.response.length;) {
        ssize_t n=write(peer,response+sent,msg.response.length-sent);
        if (n <= 0) return 5;
        sent += n;
    }
    return 0;
}
