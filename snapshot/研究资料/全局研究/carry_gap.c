/* C_n has one bit for each 0 <= r < n; the first set is C_1={0}. */
typedef unsigned int word;
typedef unsigned long long pair;

static inline word pack(pair v) {
    v &= 0x5555555555555555ULL;
    v = (v | (v>>1)) & 0x3333333333333333ULL;
    v = (v | (v>>2)) & 0x0f0f0f0f0f0f0f0fULL;
    v = (v | (v>>4)) & 0x00ff00ff00ff00ffULL;
    v = (v | (v>>8)) & 0x0000ffff0000ffffULL;
    v = (v | (v>>16)) & 0xffffffffULL;
    return (word)v;
}
void carry_gap(word H, word *a,word *b,word *parity) {
    a[0]=1;
    for(word n=1;n<=H;n++) {
        word off=(n+2)>>1, j=off>>5, shift=off&31;
        word blocks=(n+63)>>6;
        for(word i=0;i<2*blocks+3;i++)b[i]=0;
        word hasodd=0;
        for(word i=0;i<blocks;i++){
            pair v=a[2*i] | ((pair)a[2*i+1]<<32);
            word even=pack(v),odd=pack(v>>1);
            hasodd |= odd;
            word upper=(n&1)?even:odd;
            b[i]|=even;
            pair val=(pair)upper<<shift;
            b[i+j]|=(word)val;
            b[i+j+1]|=(word)(val>>32);
        }
        parity[n]=(hasodd>0);
        word *tmp=a;a=b;b=tmp;
    }
}
