/* Exhaust all folded starts at 2^k. Denominator 65537, additive allowance 2. */
typedef unsigned long long U;
__declspec(dllexport) U avoid(int k,int len,U *witness){
    U M=(U)1<<k,passed=0;
    for (U r=1;r<=M/2+1;r++){
        U x=r;
        int good=1;
        for (int i=0;i<2*k+len;i++){
            U m=M+i;
            if ((i<len || (i>=k && i<k+len) || i>=2*k) &&
                x*65537 <= m*9909+2*65537){good=0;break;}
            U y=2*x, z=m+3-y;
            x=y<z?y:z;
        }
        if(good){if(!passed)*witness=r;passed++;}
    }
    return passed;
}
