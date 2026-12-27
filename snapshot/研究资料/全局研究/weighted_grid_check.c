/* Direct greedy subtraction on a fixed binary grid using 7 limbs.
   This file has no input-bit or running modulus recurrence. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned long long U;

static void subtract_if_possible(U *a,const U *b){
    int j=6;
    while(j>=0 && a[j]==b[j]) --j;
    if(j>=0 && a[j]<b[j]) return;
    U borrow=0;
    for(int i=0;i<7;i++){
        U x=a[i],y=b[i];
        a[i]=x-y-borrow;
        borrow=(x<y || (borrow && x==y));
    }
}
static void put(U *a, U k,int bit){
    unsigned j=bit/64, b=bit%64;
    a[j] |= k<<b;
    if(b!=0 && j<6) a[j+1] |= k>>(64-b);
}
static int isempty(const U *a) {
    U v=0;
    for(int i=0;i<7;i++) v |= a[i];
    return v==0;
}

API void verify_grid(int shift, int *hist){
    enum {depth=392};
    U weights[depth+1][7]={{0}};
    for(int i=1;i<=depth;++i)
        put(weights[i],(U)i,depth-i);
    for(int k=0;k<(1<<21);k++){
        U a[7]={0};
        put(a,(U)k,depth-20);
        if(shift) put(a,1,depth-257);
        if(isempty(a)){hist[0]++;continue;}
        int i=1;
        for(;i<=depth;i++){
            subtract_if_possible(a,weights[i]);
            if(isempty(a)) break;
        }
        hist[i]++;
    }
}
