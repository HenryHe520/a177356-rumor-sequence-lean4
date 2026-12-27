/* Conjecture 5, column 2200. Two independent count directions.
   Input b is coprime to 360360. The forward routine works modulo 1000003.
   The backward one computes the exact mass at any specified value. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef unsigned _BitInt(192) Big;
static const int d[]={2184,5,2,9,4,11,30,7,8,3,2,5,36,13,14,3,440};

API void col(int b,unsigned *out){
    const U P=1000003;
    U init[2184][5]={0};
    for(int c=0;c<2184;c++)
        for(int i=0;i<2183;i++)init[c][((b*i+c)%2184)%5]++;
    for(int c=0;c<360360;c++){
        U a[440],z[440];
        for(int i=0;i<5;i++)a[i]=init[c%2184][i];
        for(int i=1;i<16;i++){
            int h=d[i],e=d[i+1],l=(2184+i)/h;
            for(int k=0;k<e;k++)z[k]=0;
            U sum=0;
            int u=l/e,v=l%e;
            for(int j=0;j<h;j++){
                int w=(b*j+c)%h;
                sum+=a[j];
                for(int r=0;r<v;r++)z[(w+r*h)%e]+=a[j];
            }
            for(int k=0;k<e;k++)a[k]=(sum*u+z[k])%P;
        }
        for(int j=0;j<440;j++){
            int w=(b*j+c)%440;
            out[w]=(out[w]+a[j])%P;
        }
    }
}

API void back(int b,int target,U *out){
    Big result=0;
    int inverse=1;
    while((inverse*b)%440!=1)inverse++;
    for(int c=0;c<360360;c++){
        Big f[36],g[36];
        // Number of z_2199 in a known class mod 3 giving the requested z_2200.
        int x0=((target+360360-c)*inverse)%440;
        for(int i=0;i<3;i++)f[i]=0;
        for(int x=x0;x<2199;x+=440)f[x%3]++;
        for(int i=14;i>=1;i--){
            int h=d[i],e=d[i+1],l=(2184+i)/h;
            Big base=0;
            for(int j=0;j<e;j++)base+=f[j];
            base*=l/e;
            for(int j=0;j<h;j++){
                Big w=base;
                for(int x=j;x<j+(l%e)*h;x+=h)w+=f[(b*x+c)%e];
                g[j]=w;
            }
            for(int j=0;j<h;j++)f[j]=g[j];
        }
        // All residues of 2184 are obtained except for (c-b) mod 2184.
        Big w=0;
        for(int j=0;j<5;j++)
            w+=f[(b*j+c)%5]*((2184+4-j)/5);
        int omit=(c+2184-(b%2184))%2184;
        result+=w-f[(b*omit+c)%5];
    }
    for(int i=0;i<3;i++)out[i]=(U)(result>>(64*i));
}
