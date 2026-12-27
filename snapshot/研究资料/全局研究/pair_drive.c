/* Forward probability distribution of a pair up to the first meeting. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
API void alive(int t, int u, int v, int bound, double *a,
               double *b, double *flux) {
    a[u*bound+v] = 1.0;
    for(int m=t+1;m<=bound;++m){
        double hit=0;
        for(int i=0;i<m;i++){
            double *p=b+i*bound;
            for(int j=0;j<m;j++) p[j]=0;
        }
        int prev=m-1;
        for(int i=0;i<prev;i++){
            const int x0=2*i>=m ? 2*i-m:2*i;
            const int x1=x0+1==m ? 0:x0+1;
            const double *p=a+i*bound;
            double *p0=b+x0*bound;
            double *p1=b+x1*bound;
            for(int j=0;j<prev;j++){
                double q=p[j]*0.5;
                int y=2*j>=m ? 2*j-m:2*j;
                int z=y+1==m ? 0:y+1;
                p0[y]+=q;
                p1[z]+=q;
            }
        }
        for(int i=0;i<m;i++){
            hit+=b[i*bound+i];
            b[i*bound+i]=0;
        }
        flux[m]=hit;
        double *tmp=a; a=b; b=tmp;
    }
}
