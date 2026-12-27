/* Reuse the reverse traversal with an identically zero reference. */
#include "lift_gaps.c"
__declspec(dllexport)
int units(int h,W count,W seed,int all,W *tot) {
    if(h<2||h>254||h%2||(all&&h>38))return -1;
    for(W k=0;k<count;k++){
        U t=all?(U)k<<1:draw(&seed)<<1;
        W mass=1,live=2;
        int last=0;
        for(int j=2;j<=h;j+=2){
            W was=mass;
            live=step(t,0,j,1,1,live,&mass);
            if(!live)break;
            if(mass!=was)last=j;
            W *a=tot+16*j;
            a[0]++;
            a[1]+=mass;
            if(mass==2)a[2]++;
            if(last<=8)a[3]++;
            if(last>j/2)a[4]++;
            if(mass>a[5])a[5]=mass;
            a[6+(((W)t>>1)&7)]++;
        }
    }
    return 0;
}
