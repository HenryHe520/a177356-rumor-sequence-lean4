/* Find small integer certificates. Independently verify chosen parameters in Python. */
typedef unsigned int U;
__declspec(dllexport) int vanish(int p,int n, int *A, int *B, int *seen){
    const int m=(6*((p+1)%3)+2)%9, off=6*n+10;
    int r=0;
    for(int t=m-9;t<=3*p;t+=9) if(t>=-5) A[r++]=t;
    for(int k=1;k<=n;k++){
        int s=0;
        const int bottom=-5-6*k,top=3*p;
        for(int i=0;i<r;i++){
            int v=4*A[i];
            for(int a=0;a<2;a++){
                int u=v+a*(9*(2*k-1));
                for(int b=0;b<2;b++){
                    int w=u-b*9*p;
                    if(w>=bottom && w<=top && seen[w+off]!=k) {
                        B[s++]=w;
                        seen[w+off]=k;
                    }
                }
            }
        }
        if(!s)return k;
        int *tmp=A;A=B;B=tmp;r=s;
    }
    return 0;
}
