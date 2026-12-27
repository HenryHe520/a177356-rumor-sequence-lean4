/* Enumerate F_s(y) = F_s(x) modulo 2^h, low bit first, x supplied.
   Unsigned arithmetic may lose a high carry, but after i bits only
   the low h-i bits of the current quotient are needed. */
#ifndef BITS
#define BITS 128
#endif
typedef unsigned _BitInt(BITS) U;
typedef unsigned long long W;
typedef struct { U c,y; int j; } Frame;
static U load_int(const W *p) {
    U v=0;
    for (int j=0;j<BITS/64;j++) v|=(U)p[j]<<(64*j);
    return v;
}
__declspec(dllexport)
int histories(const W *ps,const W *px,int h,int cap,W *out) {
    if (h<1||h>BITS) return -1;
    U s=load_int(ps),x=load_int(px);
    Frame a[BITS+2];
    int top=1, n=0;
    a[0]=(Frame){0,0,0};
    while (top) {
        Frame f=a[--top];
        U c=f.c,y=f.y;
        int j=f.j;
        for (;j<h;j++) {
            U z=s-(U)j, bit=(U)1<<j;
            if (x&bit) c-=z;
            if (z&1) {
                if (c&1) { c+=z; y|=bit; }
            } else {
                if (c&1) break;
                a[top++]=(Frame){(c+z)>>1, y|bit,j+1};
            }
            c>>=1;
        }
        if (j==h) {
            if (n==cap) return 0;
            n++;
            for (int k=0;k<BITS/64;k++) *out++=(W)(y>>(64*k));
        }
    }
    return n;
}
