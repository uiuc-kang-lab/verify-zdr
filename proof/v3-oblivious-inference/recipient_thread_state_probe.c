/* Host replay against the enrolled x86-64 loader and libc. */
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/single_threaded.h>
#include <sys/wait.h>
#include <unistd.h>

static int observe(const char *label, int expected_single, unsigned expected_bits) {
    unsigned bits;
    __asm__ volatile ("movl %%fs:0x308,%0" : "=r"(bits));
    printf("%s %d %u\n", label, __libc_single_threaded, bits);
    fflush(stdout);
    return __libc_single_threaded == expected_single && bits == expected_bits;
}

static void *worker(void *unused) {
    (void)unused;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "recipient-child") == 0)
        return !observe("fresh_exec", 1, 0);
    if (argc != 1 || !observe("sender_start", 1, 0))
        return 1;
    pthread_t thread;
    if (pthread_create(&thread, NULL, worker, NULL) || !observe("created", 0, 0))
        return 2;
    if (pthread_join(thread, NULL) || !observe("joined", 0, 0))
        return 3;
    /* Even deliberately setting the parent's disable bit cannot carry it
       across exec into the newly initialized child. */
    int old_state;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &old_state) ||
            old_state != PTHREAD_CANCEL_ENABLE || !observe("disabled", 0, 1))
        return 4;
    pid_t child = fork();
    if (child < 0)
        return 5;
    if (child == 0) {
        execl(argv[0], argv[0], "recipient-child", (char *)NULL);
        _exit(127);
    }
    int status;
    return !(waitpid(child, &status, 0) == child && WIFEXITED(status) &&
             WEXITSTATUS(status) == 0);
}
