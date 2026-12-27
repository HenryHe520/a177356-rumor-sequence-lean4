/* Dynamic bounds for the number of initial states sharing a future.
   Input t, length h, word x chronological (last letter at bit zero).
   cost = number of words with the same weighted residue.
*/
typedef unsigned int ui;
typedef unsigned long long ul;
void basin(ui h,ui phase,ui steps,ui *W,ui *mult,ui *idx,ul *table,ui *a,ui *b,ul *out) {
    ui Q=1u<<h,mask=Q-1,H=Q>>1;
    for(ui i=0;i<Q;i++) {
        W[i]=0;
        for(ui v=i,p=0;v;v>>=1,p++) W[i]+=p*((v&1u)<<p);
        a[i]=0;
    }
    ul ind=0,low=0;
    ui high=0;
    for(ui c=0;c<steps;c++) {
        ui n=phase+c;
        for(ui i=0;i<Q;i++) mult[i]=0;
        for(ui i=0;i<Q;i++) {
            idx[i]=(n*i-W[i])&mask;
            mult[idx[i]]++;
        }
        ui least=Q;
        for(ui i=0;i<H;i++){
            ui v=a[i]<a[H+i]?a[i]:a[H+i];
            ui ix=2*i;
            ui r=mult[idx[ix]];
            ui s=mult[idx[ix+1]];
            if(r<least)least=r;
            if(s<least)least=s;
            b[ix]=v+(ui)table[r];b[ix+1]=v+(ui)table[s];
        }
        ind+=table[least];
        low+=least;
        if(least>high)high=least;
        ui *tmp=a;a=b;b=tmp;
    }
    ui best=a[0];
    for(ui i=1;i<Q;i++)if(a[i]<best)best=a[i];
    out[0]=best;
    out[1]=ind;
    out[2]=low;
    out[3]=high;
}

/* Numerical pressures for choosing targets; these are not certificates. */
void pressure(ui h,ui phase,ui steps,ui *W,ui *mult,ui *idx,ui d,double *tabs,double *a,double *b,double *out) {
    ui Q=1u<<h,mask=Q-1,H=Q>>1;
    for(ui i=0;i<Q;i++) {
        W[i]=0;
        for(ui v=i,p=0;v;v>>=1,p++) W[i]+=p*((v&1u)<<p);
    }
    for(ui i=0;i<d*Q;i++)a[i]=1./Q;
    for(ui c=0;c<steps;c++) {
        ui n=phase+c;
        for(ui i=0;i<Q;i++) mult[i]=0;
        for(ui i=0;i<Q;i++) {
            idx[i]=(n*i-W[i])&mask;
            mult[idx[i]]++;
        }
        ui least=Q;
        for(ui i=0;i<Q;i++) {
            idx[i]=mult[idx[i]];
            if(idx[i]<least)least=idx[i];
        }
        for(ui j=0;j<d;j++) {
            double *e=tabs+j*(Q+1),*x=a+j*Q,*y=b+j*Q;
            double sum=0.;
            for(ui i=0;i<H;i++){
                double v=x[i]+x[H+i];
                double s=v*e[idx[2*i]-least];
                double t=v*e[idx[2*i+1]-least];
                y[2*i]=s;y[2*i+1]=t;
                sum+=s+t;
            }
            out[c*d+j]=sum;
            double r=1./sum;
            for(ui i=0;i<Q;i++)y[i]*=r;
        }
        double *tmp=a;a=b;b=tmp;
    }
}
