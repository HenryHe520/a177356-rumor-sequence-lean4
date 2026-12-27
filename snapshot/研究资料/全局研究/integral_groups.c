/* All disjoint nonempty masks with integral weight, all starting residues. */
typedef unsigned U;
typedef unsigned char B;
typedef unsigned long long L;
__declspec(dllexport) int add_ends(int H,int h,U *head,U *prev,B *height,
             B *mx,U *hist,U *out,L *pairs) {
    if(h<1||h>H||H>29)return 1;
    const U n=1u<<h, low=n-1, bit=1u<<(H-h);
    U W=0,best=0,bestT=0,bestX=0;
    L tests=0,matches=0;
    for(U t=n/2;t<n;++t){
        head[t]=head[t-n/2];
        mx[t]=mx[t-n/2];
    }
    for(U x=1;x<n;x+=2) {
        if(x>1) {
            /* x and x-2 differ in bits 1..q, q=v2(x-1).
               q*2^q - sum_{1<=i<q} i*2^i = 2^(q+1)-2. */
            U a=x-1;
            W+=2*(a&-a)-2;
        }
        U v=x;
        for(int j=0;j<4;++j)v*=2-x*v;
        U t=(W*v-h)&low;
        U id=x*bit;
        U value=1;
        U A=head[t];
        while(A&bit) A=prev[A];
        while(A) {
            ++tests;
            if(!(A&~id)) {
                ++matches;
                if(value<=height[A])value=height[A]+1;
            }
            A=prev[A];
        }
        prev[id]=head[t];
        height[id]=(B)value;
        head[t]=id;
        if(mx[t]<value)mx[t]=(B)value;
        if(value>best){
            best=value;
            bestX=x;
            bestT=t;
        }
    }
    for(U t=0;t<n;++t) ++hist[mx[t]];
    out[0]=best;out[1]=bestT;out[2]=bestX;
    pairs[0]=tests;pairs[1]=matches;
    return 0;
}
