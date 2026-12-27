/* First meeting by a chosen common input. Rolling layers, sentinel 255. */
typedef unsigned char U;
__declspec(dllexport) int pair_table(int end, int limit, U *p, U *q, int *out) {
    const int s=end;
    for (int a=0; a<end; ++a) for(int b=0; b<end; ++b)
        p[a*s+b]=a==b?0:255;
    for (int n=end; n>1; --n) {
        int m=n-1, best=0,x=0,y=0;
        for(int i=0;i<m;++i) {
            int a=(2*i)%n, b=a==n-1?0:a+1;
            U *p0=p+s*a,*p1=p+s*b,*row=q+s*i;
            row[i]=0;
            int u=0;
            for(int j=0;j<i;++j) {
                int v=u==n-1?0:u+1;
                int d=(p0[u]<p1[v]?p0[u]:p1[v]);
                if(d<255) ++d;
                row[j]=q[s*j+i]=(U)d;
                if(d>best){best=d; x=j; y=i;}
                u+=2;
                if(u>=n) u-=n;
            }
        }
        if(m<=limit) {
            out[3*m]=best;out[3*m+1]=x;out[3*m+2]=y;
            if(best==255)return m;
        }
        U *t=p;p=q;q=t;
    }
    return 0;
}
__declspec(dllexport) int signed_table(int end,int limit,U *p,U *q,int *out){
    for(int i=0;i<end;i++)p[i]=i?255:0;
    for(int n=end;n>1;--n){
        int m=n-1,best=0,x=0;
        q[0]=0;
        for(int i=1;i<m;++i){
            int t=i+i;
            int d=t>=n?p[t-n]:(p[t]<p[n-t]?p[t]:p[n-t]);
            if(d<255) ++d;
            q[i]=(U)d;
            if(d>best){best=d;x=i;}
        }
        if(m<=limit){
            out[2*m]=best;out[2*m+1]=x;
            if(best==255)return m;
        }
        U *t=p;p=q;q=t;
    }
    return 0;
}
