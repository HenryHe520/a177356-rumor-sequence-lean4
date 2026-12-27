/* Independent coverage check. Sorted sets are merged after the wrap.
   No visited array, no duplicated trajectories. Return 0 for an unresolved band. */
typedef unsigned long long U;
__declspec(dllexport) U extinction(U s, U bound, U *v, U *buf) {
    U n=s;
    for (U i=0;i<s;++i) v[i]=i+1;
    for (U m=s+1;m<=bound;++m) {
        if (n==1) {
            U x=v[0];
            for (;m<=bound;++m) {
                x=(x+x)%m;
                if (x==0) return m;
            }
            return 0;
        }
        U lo=0, hi=n;
        while (lo<hi) {
            U mid=lo+(hi-lo)/2;
            if (v[mid]<(m+1)/2) lo=mid+1;
            else hi=mid;
        }
        U i=0,j=lo,k=0;
        while (i<lo || j<n) {
            U a=i<lo ? v[i]*2 : m;
            U b=j<n ? v[j]*2-m : m;
            if (a<=b) ++i;
            if (b<=a) ++j;
            U x=a<b ? a:b;
            if (x>0) buf[k++]=x;
        }
        if (!k) return m;
        n=k;
        U *swap=v; v=buf; buf=swap;
    }
    return 0;
}
