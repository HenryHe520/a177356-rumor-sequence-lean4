/* Unfolded check, reading a block by its weighted sum and then ordinary remainders.
   All arrays use unsigned 32-bit state and weight; largest supported height < 2^31. */
typedef unsigned int U;
typedef unsigned long long V;
typedef struct {U r,w;} Pt;
#define API __declspec(dllexport)
static int hit(U *rows,U i,U count){
    if(!count)return 1;
    U p=rows[0]++;
    if(p>=65536)return -1;
    rows[2*p+1]=i;
    rows[2*p+2]=count;
    return 1;
}
/* enumerate all odd words for each target i = h-d ... h-1 */
API int targets(U h,U d,U *tab,U *rows){
    for(U j=1;j<=d;j++){
        U i=h-j,n=1u<<j,mask=n-1,c=0;
        tab[0]=0;
        for(U s=0;s<j;s++)
            for(U x=0;x<(1u<<s);x++)
                tab[x+(1u<<s)]=(tab[x]+((i+s)<<s))&mask;
        for(U x=1;x<n;x+=2)c+=tab[x]==(i&1);
        if(hit(rows,i,c)<0)return -1;
    }
    return 1;
}
API V initall(U h,U d,U *tab,Pt *pts){
    U i=h-d,n=1u<<d,mask=n-1;
    V cnt=0;
    for(U x=0;x<n;x++)tab[x]=0;
    /* sum(i+j)*2^j increments by i+2^(l+1)-2 on a carry of length l */
    U z=0;
    tab[0]=1;
    for(U x=1;x<n;x++){
        z=(z-i+2-2*(x&-x))&mask;tab[z]++;
    }
    U a=0;
    for(U r=1;r<=i-3;r++){
        U w=tab[r&mask];
        if(w){
            if(pts){pts[a].r=r;pts[a].w=w;}
            a++;cnt+=w;
        }
    }
    return (cnt<<32)|a;
}
API int advance(U s,U lo,Pt *a,Pt *b,V *S,U *rows){
    U n=S[0];
    while(n && s>lo){
        U i=s-1;
        S[3]+=n;
        U left=0,right=n;
        while(left<right){
            U c=(left+right)>>1;
            if(a[c].r*2<i)left=c+1;else right=c;
        }
        U j=left,m=0,k=0,c0=0,c1=0,c2=0;
        while(k<left || j<n){
            U low=k<left?2*a[k].r:i;
            U high=j<n?2*a[j].r-i:i;
            U r,w;
            if(low<high){r=low;w=a[k++].w;}
            else if(low>high){r=high;w=a[j++].w;}
            else {r=low;w=a[k++].w+a[j++].w;}
            if(!r)c0=w;
            else if(r==i-1)c1=w;
            else if(r==i-2)c2=w;
            else {b[m].r=r;b[m++].w=w;}
        }
        if(c0!=c2 || ((i&1)?c0:c1))return -2;
        if(hit(rows,i,c0+c1)<0)return -3;
        S[2]+=c0+c1+c2;
        s=i;n=m;Pt *p=a;a=b;b=p;
    }
    S[0]=n;S[1]=s;
    return 1;
}
