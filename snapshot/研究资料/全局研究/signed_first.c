/* Support of the ordered-pair count. No enumeration of ordered pairs. */
#include <stdint.h>
typedef int64_t I;
typedef uint64_t U;

/* x = s/2 - i, y is the residual; one step tests two bits. */
static int remain(I x,I y,int n){
    if(!n) return 0;
    I a = (-(2*x-1)*y)&3;
    if(a==2) return n;
    if(n==1) return 0;
    if(a==3) a=-1;
    I z = (y+(2*x-1)*a)/4;
    I t=x-1;
    int best = remain(t,z,n-1);
    if(!best) return 0;
    int plus = remain(t,z+t,n-1);
    if(!plus) return 0;
    int minus = remain(t,z-t,n-1);
    if(plus<best) best=plus;
    return minus<best?minus:best;
}
__declspec(dllexport) int earliest(I x,int n){
    int k=remain(x,x,n);
    return k?2*(n-k+1)+1:0;
}
__declspec(dllexport) void stats(int n,U *counts,U *indices,U maxlist){
    U periods=1ull<<(2*n);
    for(U x=0;x<periods;x++){
        int left=remain(x,x,n);
        if(!left){ counts[0]++; continue; }
        int j=n-left+1;
        if(counts[j]<maxlist && x<(1ull<<(2*j)))
            indices[j*maxlist+counts[j]]=2*x;
        counts[j]++;
    }
}
