/* Call the original allocator and import routine on public numbers of every physical width. */
typedef unsigned long word;
extern void *BN_bin2bn(const unsigned char *, int, void *);
extern void BN_free(void *);
extern long write(int, const void *, word);

struct number {
    word *d;
    int top, capacity, sign, flags;
};

static int exercise(int leading, int borrowed) {
    unsigned char bytes[48];
    for (int i = 0; i < 48; i++) bytes[i] = i < leading ? 0 : (unsigned char)(7*i+1);
    struct number scratch = {0};
    int words = (48-leading+7)/8;
    struct number *result = BN_bin2bn(bytes,48,borrowed ? &scratch : 0);
    if (!result || (borrowed && result != &scratch) || result->top != words ||
        result->capacity != words || result->sign || result->flags != !borrowed ||
        (!!result->d) != (words > 0)) return 0;
    for (int i = 0; i < words; i++) {
        word expected = 0;
        for (int j = 0; j < 8; j++) expected |= (word)bytes[47-8*i-j] << (8*j);
        if (result->d[i] != expected) return 0;
    }
    BN_free(result);
    return 1;
}

int run_case(void) {
    unsigned char submitted = 0;
    for (int leading = 0; leading <= 48; leading++) {
        for (int borrowed = 0; borrowed <= 1; borrowed++) {
            if (!exercise(leading,borrowed)) return 2;
            submitted++;
        }
    }
    return write(1,&submitted,1) == 1 ? 0 : 3;
}
