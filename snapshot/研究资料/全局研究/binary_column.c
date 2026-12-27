/* One exact residue of the character sum at column 160018752 for b=2.
   All operations after splitting the common residue are integral, modulo P.
   Caller checks P<=251, zeta^29=1 and zeta!=1. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
enum { L=160018722, NR=1062600, NA=277200, NK=1260, NT=138600 };
static const int d[]={5814,29,4,75,14,11,552,13,10,9,4,7,6,5,16,3,22,17,
                      1260,19,26,3,8,5,6,7,4,99,50,23,1392};
static inline int h(int i){return d[i] >> (1-(d[i]&1));}
static inline int length(int i){return (L+i)/d[i];}
static int P,power[29];
static int geo(int a,int step,int count){
    int w=0;
    for(int k=0;k<count%29;k++)w+=power[(a+k*step)%29];
    return w%P; // step is nonzero mod 29
}
/* y=T_i(c)x with rows indexed by z_i mod h_(i+1) and columns by z_(i-1) mod h_i. */
static void mv(int i,int c,const int *x,int *y){
    int a=h(i),e=h(i+1),w=c%d[i],r=length(i)%e,s=0,inc=d[i]%e;
    for(int j=0;j<e;j++)y[j]=0;
    for(int j=0;j<a;j++){
        int u=x[j],pos=w%e;
        s+=u;
        for(int k=0;k<r;k++){
            y[pos]+=u;
            pos+=inc;
            if(pos>=e)pos-=e;
        }
        w+=2;
        if(w>=d[i])w-=d[i];
    }
    int base=s%P*((length(i)/e)%P);
    for(int j=0;j<e;j++)y[j]=(y[j]+base)%P;
}
static void chain(int start,int stop,int c,const int *x,int *y){
    int a[630],b[630];
    for(int i=0;i<h(start);i++)a[i]=x[i];
    for(int j=start;j<=stop;j++){
        mv(j,c,a,b);
        for(int i=0;i<h(j+1);i++)a[i]=b[i];
    }
    for(int i=0;i<h(stop+1);i++)y[i]=a[i];
}
static int A[18][17][19]; // only c mod d0
static int G[NK][13][17]; // T19*T18*T17, already summed against A
static unsigned char tail[NT][23][3];
static int U7[13][5][13], U20[26][3][13],R29[23][23];
static void init(void){
    for(int c=0;c<d[0];c++){
        // Missing input x=-1 mod L. Project z_0 against zeta^(-2 z_0).
        int base=(2*length(0)%P)*geo(27*(c%2),54,L/2);
        int omit=(c+d[0]-2)%d[0];
        int lost=geo(27*omit,27*d[0],length(0));
        A[c%18][c%17][c%19]=(base+P-lost)%P;
    }
    for(int c=0;c<23;c++)for(int j=0;j<23;j++)
        R29[c][j]=geo(2*((2*j+c)%23),46,length(29));
    for(int c=0;c<26;c++)for(int j=0;j<13;j++){
        int x[13]={0},y[5];
        x[j]=1;
        mv(20,c,x,y);
        for(int r=0;r<3;r++)U20[c][r][j]=y[r];
        if(c<13){
            mv(7,c,x,y);
            for(int r=0;r<5;r++)U7[c][r][j]=y[r];
        }
    }
}
static void middle(void){
    for(int c=0;c<NK;c++){
        int basis[17][19];
        for(int j=0;j<17;j++){
            int x[17]={0},y[630];
            x[j]=1;
            mv(17,0,x,y);
            mv(18,c,y,basis[j]);
        }
        for(int a=0;a<13;a++)for(int j=0;j<17;j++)G[c][a][j]=0;
        for(int w=0;w<19;w++){
            int mat[17][13];
            for(int j=0;j<17;j++)mv(19,w,basis[j],mat[j]);
            // Replace c17 by 2*k so that T17 uses column j+k.
            for(int k=0;k<17;k++){
                int weight=A[c%18][(2*k)%17][w];
                for(int j=0;j<17;j++)for(int a=0;a<13;a++)
                    G[c][a][j]+=weight*mat[(j+k)%17][a];
            }
        }
        for(int a=0;a<13;a++)for(int j=0;j<17;j++)G[c][a][j]%=P;
    }
}
static void build_interfaces(unsigned char *left){
    int start[2]={geo(0,2,(L+2)/2),geo(1,2,(L+1)/2)};
    for(int c=0;c<NR;c++){
        int y[13];
        chain(2,6,c,start,y);
        for(int j=0;j<13;j++)left[13*c+j]=(unsigned char)y[j];
    }
    for(int c=0;c<NT;c++)for(int j=0;j<3;j++){
        int x[3]={0},y[23];x[j]=1;
        chain(21,28,c,x,y);
        for(int i=0;i<23;i++)tail[c][i][j]=(unsigned char)y[i];
    }
}
static void bridge(int c,int out[3][13]){
    int mat[13][5];
    for(int j=0;j<5;j++){
        int x[5]={0},y[17];x[j]=1;
        chain(8,16,c,x,y);
        for(int a=0;a<13;a++){
            int v=0;
            for(int k=0;k<17;k++)v+=G[c%NK][a][k]*y[k];
            mat[a][j]=v%P;
        }
    }
    for(int i=0;i<3;i++)for(int j=0;j<13;j++)out[i][j]=0;
    for(int u=c%2;u<26;u+=2){
        for(int i=0;i<3;i++){
            int row[5];
            for(int j=0;j<5;j++){
                int v=0;
                for(int a=0;a<13;a++)v+=U20[u][i][a]*mat[a][j];
                row[j]=v%P;
            }
            for(int j=0;j<13;j++)for(int k=0;k<5;k++)
                out[i][j]+=row[k]*U7[u%13][k][j];
        }
    }
    for(int i=0;i<3;i++)for(int j=0;j<13;j++)out[i][j]%=P;
}
API int character(int prime,int root,unsigned char *left,int *check){
    if(prime<3 || prime>251 || root<=1 || root>=prime)return -1;
    P=prime;
    power[0]=1;
    for(int i=1;i<29;i++)power[i]=power[i-1]*root%P;
    if(power[28]*root%P!=1)return -2;
    init();middle();build_interfaces(left);
    int total=0;
    for(int c=0;c<NA;c++){
        int mat[3][13];
        bridge(c,mat);
        int part=0;
        for(int t=c;t<NA*23;t+=NA){
            const unsigned char *x=left+13*(t%NR);
            int q=t%23;
            for(int i=0;i<3;i++){
                int u=0,v=0;
                for(int j=0;j<13;j++)u+=mat[i][j]*x[j];
                for(int j=0;j<23;j++)v+=R29[q][j]*tail[c%NT][j][i];
                part+=(u%P)*(v%P);
            }
        }
        total=(total+part)%P;
        if((c+1)%(NA/10)==0)check[(c+1)/(NA/10)-1]=total;
    }
    return total*(length(30)%P)%P;
}
