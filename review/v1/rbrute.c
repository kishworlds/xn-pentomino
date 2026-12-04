/* Referee's independent brute force for polyomino addition.
   usage: rbrute P1 P2 flip(1/0) nmax
   Enumerates free polyominoes S by growth + canonical dedupe (own code), and for each S tests
   every placement of P1 edge-adjacent to S, every placement of P2 inside T=S+P1, whether T\P2 is a copy of S.
   noflip: S and its mirror both tried as S1; P1,P2 rotations only; T\P2 must be a rotation of S1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 20
typedef struct { signed char x[MAXN+6], y[MAXN+6]; int n; } Poly;
static const char *NAMES="IPULYNVWTFZX";
static const char *SH[12]={ /* rows separated by / */
 "#####","##/##/#.","##/#./##","#./#./#./##","#./##/#./#.",".#/##/#./#.","#../#../###","#../##./.##","###/.#./.#.",".##/##./.#.","##./.#./.##",".#./###/.#."};
static Poly parse(char c){ const char*p=strchr(NAMES,c); if(!p){fprintf(stderr,"bad piece\n");exit(1);} const char*s=SH[p-NAMES]; Poly q; q.n=0; int x=0,y=0; for(;*s;s++){ if(*s=='/'){y++;x=0;continue;} if(*s=='#'){q.x[q.n]=x;q.y[q.n]=y;q.n++;} x++; } return q; }
static void tr(const Poly*a,int t,Poly*b){ b->n=a->n; for(int i=0;i<a->n;i++){ int x=a->x[i],y=a->y[i],u,v; switch(t){case 0:u=x;v=y;break;case 1:u=-y;v=x;break;case 2:u=-x;v=-y;break;case 3:u=y;v=-x;break;case 4:u=-x;v=y;break;case 5:u=-y;v=-x;break;case 6:u=x;v=-y;break;default:u=y;v=x;} b->x[i]=u;b->y[i]=v; } }
static int cmpi(const void*a,const void*b){ return *(const int*)a-*(const int*)b; }
/* key: sorted codes y*32+x after normalising min to 0 */
static void key(const Poly*a,int*k){ int mx=127,my=127; for(int i=0;i<a->n;i++){ if(a->x[i]<mx)mx=a->x[i]; if(a->y[i]<my)my=a->y[i]; } for(int i=0;i<a->n;i++) k[i]=(a->y[i]-my)*32+(a->x[i]-mx); qsort(k,a->n,sizeof(int),cmpi); }
static int kcmp(const int*a,const int*b,int n){ for(int i=0;i<n;i++){ if(a[i]!=b[i]) return a[i]<b[i]?-1:1; } return 0; }
static void canon(const Poly*a,int ntr,int*best){ int k[MAXN+6]; Poly b; for(int t=0;t<ntr;t++){ tr(a,t,&b); key(&b,k); if(t==0||kcmp(k,best,a->n)<0) memcpy(best,k,sizeof(int)*a->n); } }
/* hash set of canonical keys */
typedef struct { int *keys; size_t cap,cnt; int n; } Set;
static unsigned long long hsh(const int*k,int n){ unsigned long long h=1469598103934665603ULL; for(int i=0;i<n;i++){ h^=(unsigned)k[i]; h*=1099511628211ULL; } return h; }
static void sinit(Set*s,int n,size_t cap){ s->n=n;s->cap=cap;s->cnt=0;s->keys=malloc(sizeof(int)*n*cap); for(size_t i=0;i<cap;i++) s->keys[i*n]=-1; }
static int sadd(Set*s,const int*k){ if(s->cnt*2>=s->cap){ Set t; sinit(&t,s->n,s->cap*2); for(size_t i=0;i<s->cap;i++) if(s->keys[i*s->n]>=0) sadd(&t,s->keys+i*s->n); free(s->keys); *s=t; }
  size_t i=hsh(k,s->n)%s->cap; while(s->keys[i*s->n]>=0){ if(kcmp(s->keys+i*s->n,k,s->n)==0) return 0; i=(i+1)%s->cap; } memcpy(s->keys+i*s->n,k,sizeof(int)*s->n); s->cnt++; return 1; }
#define G 96
#define OFF 40
static unsigned char grid[G][G]; /* 1=S1, 2=P1 */
static Poly P1o[8],P2o[8]; static int n1o,n2o;
static int dedupe(Poly*o,const Poly*p,int ntr){ int ks[8][8],c=0; for(int t=0;t<ntr;t++){ Poly b; tr(p,t,&b); int k[8]; key(&b,k); int dup=0; for(int j=0;j<c;j++) if(kcmp(ks[j],k,p->n)==0) dup=1; if(!dup){ memcpy(ks[c],k,sizeof(int)*p->n); o[c]=b; c++; } } return c; }
static long long tests=0;
/* test S1 (fixed cells); ntr = transforms allowed for congruence (8 flip, 4 noflip) */
static int test(const Poly*S,int ntr,int verbose){
  int n=S->n; int cS[MAXN+6]; canon(S,ntr,cS);
  int minx=127,maxx=-127,miny=127,maxy=-127; for(int i=0;i<n;i++){ if(S->x[i]<minx)minx=S->x[i]; if(S->x[i]>maxx)maxx=S->x[i]; if(S->y[i]<miny)miny=S->y[i]; if(S->y[i]>maxy)maxy=S->y[i]; }
  int w=maxx-minx,h=maxy-miny;
  for(int i=0;i<n;i++) grid[S->y[i]+OFF][S->x[i]+OFF]=1;
  int found=0;
  for(int o=0;o<n1o&&!found;o++){ const Poly*P=&P1o[o];
    /* placements: P cell j sits at a neighbour of S cell i */
    static int seen[4096][2]; int ns=0;
    for(int i=0;i<n&&!found;i++) for(int d=0;d<4&&!found;d++){ int ax=S->x[i]+(d==0)-(d==1), ay=S->y[i]+(d==2)-(d==3); if(grid[ay+OFF][ax+OFF]) continue;
      for(int j=0;j<P->n&&!found;j++){ int tx=ax-P->x[j],ty=ay-P->y[j]; int ok=1; for(int q=0;q<P->n;q++) if(grid[P->y[q]+ty+OFF][P->x[q]+tx+OFF]){ok=0;break;} if(!ok) continue;
        int dup=0; for(int q=0;q<ns;q++) if(seen[q][0]==tx&&seen[q][1]==ty){dup=1;break;} if(dup) continue; if(ns<4096){seen[ns][0]=tx;seen[ns][1]=ty;ns++;}
        Poly T; T.n=0; for(int q=0;q<n;q++){T.x[T.n]=S->x[q];T.y[T.n]=S->y[q];T.n++;} for(int q=0;q<P->n;q++){ T.x[T.n]=P->x[q]+tx; T.y[T.n]=P->y[q]+ty; T.n++; grid[P->y[q]+ty+OFF][P->x[q]+tx+OFF]=2; }
        /* P2 placements inside T: anchor P2 cell 0 at each T cell */
        for(int o2=0;o2<n2o&&!found;o2++){ const Poly*Q=&P2o[o2]; for(int c=0;c<T.n&&!found;c++){ int sx=T.x[c]-Q->x[0],sy=T.y[c]-Q->y[0]; int ok2=1; for(int q=1;q<Q->n;q++) if(!grid[Q->y[q]+sy+OFF][Q->x[q]+sx+OFF]){ok2=0;break;} if(!ok2) continue;
            tests++;
            Poly R; R.n=0; int a0=127,a1=-127,b0=127,b1=-127;
            for(int q=0;q<T.n;q++){ int in=0; for(int r=0;r<Q->n;r++) if(Q->x[r]+sx==T.x[q]&&Q->y[r]+sy==T.y[q]){in=1;break;} if(in) continue; R.x[R.n]=T.x[q];R.y[R.n]=T.y[q];R.n++; if(T.x[q]<a0)a0=T.x[q]; if(T.x[q]>a1)a1=T.x[q]; if(T.y[q]<b0)b0=T.y[q]; if(T.y[q]>b1)b1=T.y[q]; }
            int rw=a1-a0,rh=b1-b0; if(!((rw==w&&rh==h)||(rw==h&&rh==w))) continue;
            int cR[MAXN+6]; canon(&R,ntr,cR); if(kcmp(cR,cS,n)==0){ found=1; if(verbose){ printf("  SOLUTION n=%d S1:",n); for(int q=0;q<n;q++) printf(" (%d,%d)",S->x[q],S->y[q]); printf(" | P1:"); for(int q=0;q<P->n;q++) printf(" (%d,%d)",P->x[q]+tx,P->y[q]+ty); printf(" | P2:"); for(int q=0;q<Q->n;q++) printf(" (%d,%d)",Q->x[q]+sx,Q->y[q]+sy); printf("\n"); } }
        } }
        for(int q=0;q<P->n;q++) grid[P->y[q]+ty+OFF][P->x[q]+tx+OFF]=0;
      } }
  }
  for(int i=0;i<n;i++) grid[S->y[i]+OFF][S->x[i]+OFF]=0;
  return found;
}
int main(int argc,char**argv){ if(argc<5){fprintf(stderr,"usage\n");return 1;} Poly p1=parse(argv[1][0]),p2=parse(argv[2][0]); int flip=atoi(argv[3]),nmax=atoi(argv[4]); int ntr=flip?8:4;
  n1o=dedupe(P1o,&p1,ntr); n2o=dedupe(P2o,&p2,ntr);
  printf("pair %s-%s flip=%d  P1 orientations=%d P2 orientations=%d\n",argv[1],argv[2],flip,n1o,n2o);
  Set cur; sinit(&cur,1,16); int k0[1]={0}; sadd(&cur,k0);
  for(int n=1;n<=nmax;n++){
    long long nfound=0; int shown=0;
    for(size_t i=0;i<cur.cap;i++){ int*k=cur.keys+i*n; if(k[0]<0) continue; Poly S; S.n=n; for(int q=0;q<n;q++){S.x[q]=k[q]%32;S.y[q]=k[q]/32;}
      int f=test(&S,ntr,shown<1); if(!f&&!flip){ Poly M; tr(&S,4,&M); f=test(&M,ntr,shown<1); } if(f){nfound++;shown++;} }
    printf("n=%d free=%zu found=%lld (placements tested so far %lld)\n",n,cur.cnt,nfound,tests); fflush(stdout);
    if(n==nmax) break;
    Set nx; sinit(&nx,n+1,cur.cnt*4+16);
    for(size_t i=0;i<cur.cap;i++){ int*k=cur.keys+i*n; if(k[0]<0) continue; Poly S; S.n=n; for(int q=0;q<n;q++){S.x[q]=k[q]%32+1;S.y[q]=k[q]/32+1;}
      for(int q=0;q<n;q++) for(int d=0;d<4;d++){ int ax=S.x[q]+(d==0)-(d==1), ay=S.y[q]+(d==2)-(d==3); int occ=0; for(int r=0;r<n;r++) if(S.x[r]==ax&&S.y[r]==ay){occ=1;break;} if(occ) continue; Poly N=S; N.x[n]=ax;N.y[n]=ay;N.n=n+1; int c[MAXN+6]; canon(&N,8,c); sadd(&nx,c); } }
    free(cur.keys); cur=nx;
  }
  return 0; }
