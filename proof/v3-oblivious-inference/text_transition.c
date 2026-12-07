// The generated statements implement the pinned native transition. Only the
// six scratch bytes and the twelve-byte private decoder state are addressable.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void bounds(uint64_t addr, unsigned size) {
    if (!((addr >= 8 && addr <= 14 - size) ||
          (addr >= 32 && addr <= 44 - size))) abort();
}

static uint64_t load(const uint8_t *mem, uint64_t addr, unsigned size) {
    bounds(addr,size);
    uint64_t value=0;
    for (unsigned i=0;i<size;i++) value|=(uint64_t)mem[addr+i]<<(8*i);
    return value;
}

static void store(uint8_t *mem, uint64_t addr, unsigned size, uint64_t value) {
    bounds(addr,size);
    for (unsigned i=0;i<size;i++) mem[addr+i]=(uint8_t)(value>>(8*i));
}

static unsigned native(uint8_t mem[44], unsigned byte) {
    const uint64_t rsp=8, r15=32;
    uint64_t rax=load(mem,r15,8), rsi=byte, rbp,r9,r11;
    uint64_t a=0,b=0,sign=0;
    unsigned flags_valid=0;
    goto L5c14f0;
/* EMITTED BYTE STEP */
L5c14ce:
    if (rax!=load(mem,r15,8)) abort();
    return 0;
L5c15b5:
    if (r9!=load(mem,r15,8)) abort();
    if (rax>6) abort();
    return (unsigned)rax;
L5c1690:
    if (load(mem,r15,8)!=0 || rax>6) abort();
    return (unsigned)rax;
L5c17de:
    abort();
}

static unsigned width(unsigned byte) {
    if (byte<128) return 1;
    if (byte>=0xc2 && byte<=0xdf) return 2;
    if (byte>=0xe0 && byte<=0xef) return 3;
    if (byte>=0xf0 && byte<=0xf4) return 4;
    return 0;
}

static int continuation(unsigned lead,unsigned count,unsigned byte) {
    return byte>=0x80 && byte<=0xbf && (count!=1 ||
           ((lead!=0xe0 || byte>=0xa0) && (lead!=0xed || byte<=0x9f) &&
            (lead!=0xf0 || byte>=0x90) && (lead!=0xf4 || byte<=0x8f)));
}

static unsigned reference(uint8_t pending[4],unsigned *len,unsigned byte,uint8_t emit[6]) {
    const uint8_t replacement[]={0xef,0xbf,0xbd};
    unsigned n=0;
    if (*len && continuation(pending[0],*len,byte)) {
        pending[(*len)++]=(uint8_t)byte;
        if (*len!=width(pending[0])) return 0;
        n=*len;
        memcpy(emit,pending,n);
        memset(pending,0,4);
        *len=0;
        return n;
    }
    if (*len) {
        memcpy(emit,replacement,3);
        n=3;
        memset(pending,0,4);
        *len=0;
    }
    switch (width(byte)) {
        case 0: memcpy(emit+n,replacement,3); return n+3;
        case 1: emit[n]=(uint8_t)byte; return n+1;
        default: pending[0]=(uint8_t)byte; *len=1; return n;
    }
}

static unsigned states,cases;
static void visit(const uint8_t prefix[4],unsigned len) {
    states++;
    // The only piece over the simple token budget consists of 16 em dashes.
    // Check one copy from every incoming state, including the empty state.
    uint8_t dash_state[44]={0};
    store(dash_state,32,8,len);
    memcpy(dash_state+40,prefix,4);
    unsigned dash_bytes=native(dash_state,0xe2);
    dash_bytes+=native(dash_state,0x80);
    dash_bytes+=native(dash_state,0x94);
    if (load(dash_state,32,8)!=0 || dash_bytes!=3+(len ? 3u : 0u)) abort();
    for (unsigned byte=0;byte<256;byte++) {
        uint8_t mem[44]={0}, pending[4], emit[6]={0};
        memset(mem+8,0x77,6);
        store(mem,32,8,len);
        memcpy(mem+40,prefix,4);
        memcpy(pending,prefix,4);
        unsigned next=len;
        unsigned expected=reference(pending,&next,byte,emit);
        unsigned n=native(mem,byte);
        if (n!=expected || memcmp(mem+8,emit,6) ||
            load(mem,32,8)!=next || memcmp(mem+40,pending,4)) {
            fprintf(stderr,"mismatch at prefix %02x %02x %02x, len %u, byte %02x\n",
                    prefix[0],prefix[1],prefix[2],len,byte);
            exit(1);
        }
        if (n+3*next>3*(len+1)) abort();
        if (n+(next ? 3u : 0u)>(len ? 3u : 0u)+(byte<128 ? 1u : 3u)) abort();
        cases++;
        // Enumerate each valid incomplete UTF-8 prefix exactly once.
        if ((!len && width(byte)>1) ||
            (len && continuation(prefix[0],len,byte) && len+1<width(prefix[0]))) {
            uint8_t child[4];
            memcpy(child,prefix,4);
            child[len]=(uint8_t)byte;
            visit(child,len+1);
        }
    }
}

int main(void) {
    const uint8_t empty[4]={0};
    visit(empty,0);
    if (states!=17652 || cases!=4518912) abort();
    printf("%u valid pending states, %u byte transitions agree\n",states,cases);
    return 0;
}
