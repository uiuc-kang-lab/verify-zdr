#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <unistd.h>

/* The child touches no application state. pthread_join returns its Linux TID. */
static void *marker(void *unused) {
    (void)unused;
    return (void *)(intptr_t)gettid();
}

int public_marker(void) {
    pthread_t child;
    void *result;
    int error = pthread_create(&child, NULL, marker, NULL);
    if (error != 0)
        return -error;
    error = pthread_join(child, &result);
    if (error != 0)
        return -error;
    return (int)(intptr_t)result;
}
