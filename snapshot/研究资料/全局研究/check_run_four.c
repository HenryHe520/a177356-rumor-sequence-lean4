/* Positive-representative trajectories only.  k<=47. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef struct {int k; U M,*out;int past;} State;
static int iso(U a) {return (a&7)==2||(a&7)==5;}
static void follow(State *s,U z,U bits,int length,U older,U past) {
    U *p=s->out;
    ++p[0];
    U m=s->M;
    int i;
    for (i=1;i<=12*s->k;++i) {
        U t=2*z;
        ++m;
        U b=t>m;
        z=t-m*b;
        bits=2*bits+b;
        if (length>=2 && iso(bits)) break;
        ++length;
        if (i%s->k==0) ++p[i/s->k];
    }
    if(i-1>(int)p[13]){
        p[13]=i-1;p[14]=older;p[15]=past;
    }
}
static void visit(State *s,int i,U a,U v,U score) {
    int k=s->k;
    if (i==k-1) {
        U z=2*(v+1);
        if(!s->past) {
            follow(s,z,0,0,v,0);
        } else for (int c=0;c<2;++c) {
            /* b_M=c and z_(M-1)=v+1+c*2^(k-1) */
            if (v+1+((U)c<<(k-1))>s->M-1)continue;
            U bits=2*a+c;
            if (iso(bits))continue;
            /* Check every earlier positive representative by reversal. */
            U y=v+1+((U)c<<(k-1)),u=s->M-1;
            int ok=1;
            for(int j=0;j<k-1;j++) {
                U t=y+u*((a>>j)&1);
                if ((t&1)||!t||t>2*(u-1)) {ok=0;break;}
                y=t>>1;--u;
            }
            if (ok)follow(s,z,bits,2,v,bits);
        }
        return;
    }
    for (U b=0;b<2;b++) {
        U u=a+(b<<i),t=score+(((i+1)*b)<<i);
        U w=v+((s->past?((t-1)>>i)&1:b)<<i);
        if (i>=2 && (iso(u>>(i-2))||iso(w>>(i-2))))continue;
        visit(s,i+1,u,w,t);
    }
}
API void check(int k,int past,U *out) {
    State s={k,1ULL<<k,out,past};
    visit(&s,0,0,0,0);
}
