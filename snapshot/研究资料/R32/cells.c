/* Each even layer m >= 18 launches (m,2). Stop each seed at the
   next 0, 1 or 2. Merged paths have the same remaining first contact.
   The buffer stores only groups, with linked lists of original seeds. */
typedef unsigned int U;
typedef struct { U z, head, tail; } State;
__declspec(dllexport) U cells(U n, State *buf, U *slot, U *next, U *out) {
  U size=0, peak=0;
  for(U m=18;m<=n;m++) {
    U k=0;
    for(U i=0;i<size;i++) {
      State a=buf[i];
      U z=a.z*2;
      if(z>=m)z-=m;
      if(z<=2) {
        for(U j=a.head;j;j=next[j])out[j]=4*m+z;
      } else if(slot[z]) {
        State *b=buf+slot[z]-1;
        next[b->tail]=a.head;
        b->tail=a.tail;
      } else {
        a.z=z;
        buf[k]=a;
        slot[z]=++k;
      }
    }
    for(U i=0;i<k;i++)slot[buf[i].z]=0;
    if(!(m&1)) {
      State a={2,m,m};
      buf[k++]=a;
    }
    if(k>peak)peak=k;
    size=k;
  }
  return peak;
}
