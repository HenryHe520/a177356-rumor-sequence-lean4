/* Finite search over starts u=11,15 mod 16, u>=16.
   Track the most completed marked edges and the greatest number of unit returns
   before a mark. Each stored history is a real trajectory. */
typedef unsigned int I;
typedef struct { I z, a, u, q, v, flag; } State;
__declspec(dllexport) I search(I n,State *buf,I *slot,I *out){
  I count=0, high=0;
  for(I m=16;m<=n;m++){
    I size=0;
    for(I i=0;i<count;i++){
      State p=buf[i];
      I x=p.z;
      p.z=(2*x)%m;
      if(!p.z)continue;
      if(p.z==1){
        p.a+=p.flag;p.flag=0;
        if(p.a>out[0]){out[0]=p.a;out[1]=p.u;out[2]=m;}
        p.q++;
      }else if(p.z==2 && x!=1 && !p.flag){
        p.flag=1;
        if(p.q>out[3]){out[3]=p.q;out[4]=p.v;out[5]=m;}
      }
      I r=2*p.z+p.flag;
      if(!slot[r]){buf[size]=p;slot[r]=++size;}
      else {
        State *b=buf+slot[r]-1;
        if(b->a<p.a){b->a=p.a;b->u=p.u;}
        if(b->q<p.q){b->q=p.q;b->v=p.v;}
      }
    }
    if((m%16==11 || m%16==15)&&!slot[2]){
      State fresh={1,0,m,0,m,0};buf[size++]=fresh;
    }
    for(I j=0;j<size;j++)slot[2*buf[j].z+buf[j].flag]=0;
    count=size;
    if(size>high)high=size;
  }
  return high;
}
