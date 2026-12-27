/* Depth of inverse histories at layer m for all targets y = 1,...,K.
   Each root is r+y, 0 <= r < m. In the caller's range legality follows
   from the endpoint bound, so only the low depth bits are needed.
   All storage is supplied by caller. */
typedef unsigned long long Word;
typedef unsigned __int128 Wide;
typedef unsigned int uint;

static inline void add_small(Word *z,const Word *x,uint w,uint y){
    Word c=y;
    for(uint j=0;j<w;j++){
        Word v=x[j]+c;
        c=(v<x[j]);
        z[j]=v;
    }
}
static inline void step(Word *z,const Word *x,const Word *s,uint w,uint bit){
    if(!bit){
        for(uint j=0;j+1<w;j++) z[j]=(x[j]>>1)|(x[j+1]<<63);
        z[w-1]=x[w-1]>>1;
    }else{
        Word c=0,t=0;
        for(uint j=0;j<w;j++){
            Wide v=(Wide)x[j]+s[j]+c;
            c=v>>64;
            if(j) z[j-1]=(t>>1)|((Word)v<<63);
            t=(Word)v;
        }
        z[w-1]=t>>1;
    }
}

void history_depth(uint depth,uint K,uint n,const Word *levels,
                   const Word *roots,Word *stack,uint *next,uint *out){
    const uint width=(depth+63)>>6;
    for(uint y=1;y<=K;y++){
        uint best=0;
        for(uint i=0;i<n && best<depth;i++){
            add_small(stack,roots+i*width,width,y);
            uint j=0;
            next[j]=0;
            for(;;){
                const Word *s=levels+j*width;
                Word *x=stack+j*width;
                uint b=next[j];
                if(!b && (x[0]&1)) b=1;
                if(b>=2 || ((x[0]+b*s[0])&1)){
                    if(j==0) break;
                    j--;
                    continue;
                }
                next[j]=b+1;
                if(best<=j) best=j+1;
                if(best==depth) break;
                uint w=(depth-j+63)>>6;
                step(x+width,x,s,w,b);
                j++;
                next[j]=0;
            }
        }
        out[y-1]=best;
    }
}
