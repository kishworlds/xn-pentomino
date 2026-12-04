// Brute force: for free polyomino S of size n, does P1+S and P2+S tile a common shape T?
// usage: brute P1rows P2rows nmax [noflip]   rows like ".#.|###|.#."
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXC 40
typedef struct {int x,y;} P;
static int flips=1;
static P p1[8][8], p2[8][8]; static int n1, n2, no1, no2; // orientations
static int T[8][2][2] = {{{1,0},{0,1}},{{0,-1},{1,0}},{{-1,0},{0,-1}},{{0,1},{-1,0}},
                         {{-1,0},{0,1}},{{1,0},{0,-1}},{{0,1},{1,0}},{{0,-1},{-1,0}}};
static int ntr(void){return flips?8:4;}
static int cmpi(const void*a,const void*b){return (*(int*)a)-(*(int*)b);}
// canonical key: sorted encoded cells (x+y*128 after normalization) ; returns length n, writes key
static void canon(P*c,int n,int*key){
  int best[MAXC]; int have=0; int tmp[MAXC];
  for(int t=0;t<ntr();t++){
    int mx=1<<30,my=1<<30; P q[MAXC];
    for(int i=0;i<n;i++){q[i].x=T[t][0][0]*c[i].x+T[t][0][1]*c[i].y; q[i].y=T[t][1][0]*c[i].x+T[t][1][1]*c[i].y; if(q[i].x<mx)mx=q[i].x; if(q[i].y<my)my=q[i].y;}
    for(int i=0;i<n;i++) tmp[i]=(q[i].y-my)*128+(q[i].x-mx);
    qsort(tmp,n,sizeof(int),cmpi);
    if(!have||memcmp(tmp,best,n*sizeof(int))<0){memcpy(best,tmp,n*sizeof(int));have=1;}
  }
  memcpy(key,best,n*sizeof(int));
}
static int parse(const char*s,P*out){int n=0,x=0,y=0;for(;*s;s++){if(*s=='|'){y++;x=0;continue;} if(*s=='#'){out[n].x=x;out[n].y=y;n++;} x++;} return n;}
static int orients(P*base,int n,P o[8][8]){ // distinct orientations, normalized
  int cnt=0; int keys[8][8];
  for(int t=0;t<ntr();t++){
    P q[8]; int mx=1<<30,my=1<<30;
    for(int i=0;i<n;i++){q[i].x=T[t][0][0]*base[i].x+T[t][0][1]*base[i].y; q[i].y=T[t][1][0]*base[i].x+T[t][1][1]*base[i].y; if(q[i].x<mx)mx=q[i].x; if(q[i].y<my)my=q[i].y;}
    int k[8]; for(int i=0;i<n;i++){q[i].x-=mx;q[i].y-=my;k[i]=q[i].y*128+q[i].x;}
    qsort(k,n,sizeof(int),cmpi);
    int dup=0; for(int j=0;j<cnt;j++) if(!memcmp(keys[j],k,n*sizeof(int))) dup=1;
    if(!dup){memcpy(keys[cnt],k,n*sizeof(int)); for(int i=0;i<n;i++){o[cnt][i].x=k[i]%128;o[cnt][i].y=k[i]/128;} cnt++;}
  }
  return cnt;
}
// grid for S
#define G 80
#define OFF 30
static unsigned char grid[G][G];
static P S[MAXC]; static int ns;
static long long nfree=0, nfound=0; static int target;
static int keysA[4096][MAXC]; static int nA;
static void report(P*Ss,int n,P*pp,int np){
  printf("FOUND n=%d S:",n); for(int i=0;i<n;i++)printf(" (%d,%d)",Ss[i].x,Ss[i].y); printf("\n"); fflush(stdout);
}
static int samekey(int*a,int*b,int n){return !memcmp(a,b,n*sizeof(int));}
static void test_S(void){
  // S cells in grid (with OFF). bounding box
  int minx=1<<30,maxx=-1,miny=1<<30,maxy=-1;
  for(int i=0;i<ns;i++){if(S[i].x<minx)minx=S[i].x;if(S[i].x>maxx)maxx=S[i].x;if(S[i].y<miny)miny=S[i].y;if(S[i].y>maxy)maxy=S[i].y;}
  int tot=ns+n1; P c[MAXC]; int key[MAXC];
  nA=0;
  for(int o=0;o<no1;o++) for(int dx=minx-4;dx<=maxx+1;dx++) for(int dy=miny-4;dy<=maxy+1;dy++){
    int ok=1,adj=0;
    for(int i=0;i<n1&&ok;i++){int x=p1[o][i].x+dx,y=p1[o][i].y+dy; if(grid[x][y])ok=0; else if(grid[x+1][y]||grid[x-1][y]||grid[x][y+1]||grid[x][y-1])adj=1;}
    if(!ok||!adj)continue;
    for(int i=0;i<ns;i++)c[i]=S[i]; for(int i=0;i<n1;i++){c[ns+i].x=p1[o][i].x+dx;c[ns+i].y=p1[o][i].y+dy;}
    canon(c,tot,key);
    int dup=0; for(int j=0;j<nA;j++) if(samekey(keysA[j],key,tot)){dup=1;break;}
    if(!dup){memcpy(keysA[nA++],key,tot*sizeof(int));}
  }
  for(int o=0;o<no2;o++) for(int dx=minx-4;dx<=maxx+1;dx++) for(int dy=miny-4;dy<=maxy+1;dy++){
    int ok=1,adj=0;
    for(int i=0;i<n2&&ok;i++){int x=p2[o][i].x+dx,y=p2[o][i].y+dy; if(grid[x][y])ok=0; else if(grid[x+1][y]||grid[x-1][y]||grid[x][y+1]||grid[x][y-1])adj=1;}
    if(!ok||!adj)continue;
    for(int i=0;i<ns;i++)c[i]=S[i]; for(int i=0;i<n2;i++){c[ns+i].x=p2[o][i].x+dx;c[ns+i].y=p2[o][i].y+dy;}
    canon(c,tot,key);
    for(int j=0;j<nA;j++) if(samekey(keysA[j],key,tot)){ nfound++; if(nfound<=3) report(S,ns,0,0); return;}
  }
}
// Redelmeier fixed polyomino enumeration; keep free-canonical ones
static int is_canonical(void){
  int k1[MAXC],k2[MAXC]; int mx=1<<30,my=1<<30;
  for(int i=0;i<ns;i++){if(S[i].x<mx)mx=S[i].x;if(S[i].y<my)my=S[i].y;}
  for(int i=0;i<ns;i++)k1[i]=(S[i].y-my)*128+(S[i].x-mx);
  qsort(k1,ns,sizeof(int),cmpi);
  canon(S,ns,k2);
  return samekey(k1,k2,ns);
}
static unsigned char seen[G][G];
static P untried[G*G]; 
static void rec(P*unt,int nu){
  // classic Redelmeier
  P local[256]; 
  while(nu>0){
    P c=unt[--nu];
    S[ns++]=c; grid[c.x][c.y]=1;
    if(ns==target){ if(is_canonical()){nfree++; test_S();} }
    else {
      int nn=0; for(int i=0;i<nu;i++) local[nn++]=unt[i];
      P nb[4]={{c.x+1,c.y},{c.x-1,c.y},{c.x,c.y+1},{c.x,c.y-1}}; P added[4]; int na=0;
      for(int k=0;k<4;k++){P q=nb[k];
        // valid: y>OFF or (y==OFF and x>=OFF)
        if(q.y<OFF || (q.y==OFF && q.x<OFF)) continue;
        if(seen[q.x][q.y]) continue;
        seen[q.x][q.y]=1; added[na++]=q; local[nn++]=q;}
      rec(local,nn);
      for(int k=0;k<na;k++) seen[added[k].x][added[k].y]=0;
    }
    grid[c.x][c.y]=0; ns--;
  }
}
int main(int argc,char**argv){
  P b1[8],b2[8]; n1=parse(argv[1],b1); n2=parse(argv[2],b2); int nmax=atoi(argv[3]); int nmin = argc>4? atoi(argv[4]):1;
  if(argc>5 && !strcmp(argv[5],"noflip")) flips=0;
  no1=orients(b1,n1,p1); no2=orients(b2,n2,p2);
  // P1 orientations: only need 1 if we fix... (T up to congruence: S fixed orientation, P1 any orientation) keep all
  for(target=nmin;target<=nmax;target++){
    nfree=0;nfound=0; memset(grid,0,sizeof grid); memset(seen,0,sizeof seen); ns=0;
    P start={OFF,OFF}; seen[OFF][OFF]=1; P unt[1]={start};
    rec(unt,1);
    printf("n=%d free=%lld found=%lld\n",target,nfree,nfound); fflush(stdout);
    if(nfound) break;
  }
  return 0;
}
