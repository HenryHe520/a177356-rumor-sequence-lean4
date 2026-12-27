/* Pairs start at the odd absolute layer j+1. The even layer j+2
   immediately precedes j+3. Stop immediately if the first bit kills. */
typedef unsigned long long U;
static U defect(U j,U r,U d){
    U a=9*r+6*(d/2), b=3*d*(j+3)+2*d;
    return a>=b?a-b:b-a;
}
static U rank_at(U j,U r,U d){
    U g=defect(j,r,d);
    return 9*(j+3)-g+(g<7?19*(7-g):0);
}
__declspec(dllexport) U scan(U input,U last,U *x){
    U j=input,r=1,prev=4,old=0,local=0;
    if(j<4 || (j&1) || last>2000000000ULL || input>=last)return 1;
    while(r && j+3<=last+1){
        U y=2*r,a=y>=j+2;
        if(a)y-=j+2;
        U t=2*y,b=t>=j+3;
        if(b)t-=j+3;
        U d=2*a+b, g=defect(j,r,d), h=rank_at(j,r,d), k=rank_at(j+2,t,d);
        if(!g || 4*g!=defect(j+2,t,d) || k>=h || 4*h<27*j+63)return 2;
        if(3*j>4*input && h<9*(input+2))return 3;
        if(prev!=4){
            if(prev!=d)x[4]++;
            if(h>=old){
                x[5]++;
                if(!x[6])x[6]=j-2;
                if(h-old>x[7])x[7]=h-old;
            }
            if(h>local && h-local>x[8])x[8]=h-local;
        }
        if(h<9*(input+2))x[9]=j;
        x[d]++;
        if(y==2 && r!=1)x[10]++;
        if(t==1)x[11]++;
        if(!y)x[12]=j+2;
        prev=d;old=h;local=k;
        r=t;j+=2;
    }
    x[13]=j;x[14]=r;
    return 0;
}
