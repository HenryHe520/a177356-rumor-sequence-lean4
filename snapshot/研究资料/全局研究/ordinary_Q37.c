/* Absorbing ordinary residues, independent indices in each lane.
   Start at layer 2*n with full even residue z. At the odd step subtract
   2*n+1 if necessary, then reduce twice that answer at 2*n+2. */
typedef long long I;
typedef I V __attribute__((ext_vector_type(4)));
__declspec(dllexport)
void compare_even(I pairs,I *index,I *res){
    V n[6],r[6];
    for(int j=0;j<24;j++){
        n[j/4][j%4]=index[j]; r[j/4][j%4]=res[j];
    }
    for(I k=0;k<pairs;k++){
        #pragma clang loop unroll(full)
        for(int a=0;a<6;a++){
            V m=n[a]+1, u=r[a]+r[a];
            u-=m&(u>=m);
            m+=1;
            V w=u+u;
            w-=m&(w>=m);
            r[a]=w;
            n[a]=m;
        }
    }
    for(int j=0;j<24;j++){
        index[j]=n[j/4][j%4];res[j]=r[j/4][j%4];
    }
}
