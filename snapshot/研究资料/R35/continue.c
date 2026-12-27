/* Sorted merge of the two increasing branches of z -> 2z mod m.
   Keep a representative minimum starting layer and a multiplicity per residue. */
typedef unsigned int U;
#define UINT32_MAX 4294967295u
typedef struct {U z,first,count;} S;
static void emit(S *a,U *k,S x){
    if(*k && a[*k-1].z==x.z) {
        S *r=&a[*k-1];
        r->count+=x.count;
        if(r->first>x.first)r->first=x.first;
    } else a[(*k)++]=x;
}
__declspec(dllexport) U follow(U n,U stop,S *a,S *b,void (*show)(U,U,U,U,U,U,U,U,U),void (*live)(U,U,U,U)){
    if(n<32 || n>16777216 || n%16 || stop<n || stop>2147483647u)return 2;
    if(!a||!b)return 3;
    U size=0,dead=0,last=0,saved=0,total=0,peak=0;
    for(U m=28;m<=stop;++m) {
        U k=0,i=0,j=0;
        while(j<size && 2*a[j].z<m)++j;
        U mid=j;
        int add=(m<=n && (m%16==12 || m%16==0));
        while(i<mid || j<size || add) {
            U x=i<mid?2*a[i].z:UINT32_MAX,y=j<size?2*a[j].z-m:UINT32_MAX;
            S t;
            if(add && x>=2 && y>=2){t=(S){2,m-1,1}; add=0;++total;}
            else if(x<=y){t=a[i++];t.z=x;}
            else {t=a[j++]; t.z=y;}
            if(!t.z){dead+=t.count;last=m;saved=t.first;}
            else emit(b,&k,t);
        }
        S *w=a;a=b;b=w;size=k;
        if(k>peak)peak=k;
        if(m==n || (m>=n && (!(m&(m-1)) || k==0 || m==stop))) {
            U min=UINT32_MAX,sum=0;
            for(U r=0;r<k;r++){
                if(r && a[r-1].z>=a[r].z)return 4;
                if(min>a[r].first)min=a[r].first;
                sum+=a[r].count;
            }
            if(sum+dead!=total || total!=n/8-2)return 5;
            show(m,total,dead,sum,k,k?min:0,last,saved,peak);
            if(m==stop && k<=100)for(U r=0;r<k;r++)live(m,a[r].z,a[r].first,a[r].count);
            if(!k)break;
        }
    }
    return 0;
}
