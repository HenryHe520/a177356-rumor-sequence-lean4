/* Advance exact integer differences F_i(b)-F_i(c). No outside packages. */
typedef unsigned long long U;
typedef struct { int pos; U count; } Node;
static U step(U *s) {
    U z=(*s+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
static U choose(U *s,U bound) {
    U x;
    do { x=step(s); } while (x < (-bound)%bound);
    return x%bound;
}
#define CAP 4096
/* out: p_i(F_i(b)), H_i(F_i(b)+r), len, r for i=1,2,... powers of 2.
   Exhaustive mode takes low bits as the word, oldest bit first. */
int draw(int trials,int jmax,U seed,int exhaustive,U *out) {
    Node tab[2][CAP];
    U s=seed;
    for (int trial=0;trial<trials;trial++) {
        Node *x=tab[0],*y=tab[1];
        int size=1,next=1;
        x[0]=(Node){0,1};
        U bits=trial;
        for(int i=1;i<=(1<<jmax);i++) {
            if (!exhaustive && (i&63)==1) bits=step(&s);
            int b=(int)(bits&1); bits>>=1;
            int n=0,j=0,k=0;
            /* merge the candidate children with c_i=0 and c_i=1 */
            int a=2*x[0].pos+i*b,d=a-i;
            while (j<size || k<size) {
                int pos=a<d?a:d;
                if (pos>i+1) break;
                U w=0;
                if (a==pos) {
                    w=x[j++].count;
                    a=j==size?0x3fffffff:2*x[j].pos+i*b;
                }
                if (d==pos) {
                    U old=w;
                    w+=x[k++].count;
                    if (w<old) return -2;
                    d=k==size?0x3fffffff:2*x[k].pos+i*b-i;
                }
                if (pos>=-i-1) {
                    if(n==CAP) return -1;
                    y[n++]=(Node){pos,w};
                }
            }
            Node *tmp=x; x=y; y=tmp; size=n;
            if(i==next) {
                int r=(int)choose(&s,(U)i+2);
                U equal=0,h=0;
                for (int l=0;l<size;l++) {
                    if (!x[l].pos) equal=x[l].count;
                    if (x[l].pos+r>=0 && x[l].pos+r<=i+1) {
                        U old=h;
                        h+=x[l].count;
                        if (h<old) return -3;
                    }
                }
                if (!equal || h<equal) return -4;
                *out++=equal; *out++=h; *out++=size; *out++=r;
                next*=2;
            }
        }
    }
    return 0;
}
