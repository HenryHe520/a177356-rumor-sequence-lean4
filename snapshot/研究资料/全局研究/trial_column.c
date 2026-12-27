#include <stdint.h>
__declspec(dllexport) void col(int b,unsigned *out){
 int ds[]={2184,5,2,9,4,11,30,7,8,3,2,5,36,13,14,3,440};
 const uint64_t P=1000003;
 uint64_t init[2184][5]={0};
 for(int c=0;c<2184;c++)for(int i=0;i<2183;i++)init[c][((b*i+c)%2184)%5]++;
 for(int c=0;c<360360;c++){
  uint64_t a[440],z[440];
  for(int i=0;i<5;i++)a[i]=init[c%2184][i];
  for(int i=1;i<16;i++){
    int d=ds[i],e=ds[i+1],l=(2184+i)/d;
    for(int k=0;k<e;k++)z[k]=0;
    uint64_t sum=0;
    int u=l/e,v=l%e;
    for(int j=0;j<d;j++){
      int w=(b*j+c)%d;
      sum+=a[j];
      for(int r=0;r<v;r++)z[(w+r*d)%e]+=a[j];
    }
    for(int k=0;k<e;k++)a[k]=(sum*u+z[k])%P;
  }
  for(int j=0;j<440;j++){
     int w=(b*j+c)%440; out[w]=(out[w]+a[j])%P;
  }
 }
}
