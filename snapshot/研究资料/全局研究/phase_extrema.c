/* Fix the sign of the first difference. Accumulate g_h(s)*2^(h-3),
   h odd and >1. Only the first h-1 digits are needed. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned int U;
typedef unsigned long long W;
static void extend(U j,U max,U D,U V,W wt,W *a){
    U pow=1u<<j;
    if(!(j&1)){
        /* s0=V/D, using the odd inverse through bit j. */
        U inv=D;
        inv*=2-D*inv;
        inv*=2-D*inv;
        inv*=2-D*inv;
        inv*=2-D*inv;
        U q=V*inv & (2*pow-1);
        a[pow+(q>>1)]+=wt;
    }
    if(j==max) return;
    extend(j+1,max,D,V,wt+wt,a);
    extend(j+1,max,D+pow,V+j*pow,wt,a);
    extend(j+1,max,D-pow,V-j*pow,wt,a);
}
API void all_g(U max,W *a){
    extend(1,max-1,1,0,1,a);
}
