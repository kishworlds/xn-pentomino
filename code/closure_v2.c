// Independent check (different method from framework.py):
// For every lattice isometry g(p)=Ap+b (|b|_inf<=BB) and every placement of P2 (8 orientations, translation |t|_inf<=TT),
// with P1 fixed, compute the forced minimal T by closure:  c in T\P2 => g(c) in T ; c in T\P1 => g^-1(c) in T.
// Check consistency (g(T\P2) = T\P1 exactly). Report every consistent minimal T, whether g has finite order,
// and whether S1=T\P1 is edge-connected.
// usage: closure_v2 P1rows P2rows BB TT [noflip]
//
// v2 (2026-12-04, after review_v1.md item 1): v1 counted every closure that left the box ("blowups") as "no solution"
// without proof.  v2 never does that.  A closure is now one of
//   inconsistent       : a forced cell lands in P1 (resp. its preimage in P2)  -> no T for this (g, P2)
//   certified infinite : g has infinite order and some cell c of the closure has  c not in P2 and l(c) > max l(P2)
//                        (then c, g c, g^2 c, ... are all forced into T and never meet P2), or  c not in P1 and
//                        l(c) < min l(P1) (same backwards).  Here l(p) = <u,p>, u = b + A b (translation part of g^2),
//                        and l(g p) = l(p) + <u,b> with <u,b> > 0 for every translation and glide reflection
//                        (checked at run time).  -> T would be infinite, no solution
//   consistent         : a finite T with g(T\P2) = T\P1 (reported with connectivity of S = T\P1)
//   UNDECIDED          : the closure left the box without either certificate.  Counted, printed, exit code 2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct {int x,y;} P;
static int M[8][2][2] = {{{1,0},{0,1}},{{0,-1},{1,0}},{{-1,0},{0,-1}},{{0,1},{-1,0}},
                         {{-1,0},{0,1}},{{1,0},{0,-1}},{{0,1},{1,0}},{{0,-1},{-1,0}}};
static int inv[8]; // index of inverse matrix
#define W 401
#define C0 200
static int mark[W][W]; static int stamp=0; // T membership by stamp
static int inP1[W][W], inP2[W][W]; static int st1=0, st2=0;
static int parse(const char*s,P*o){int n=0,x=0,y=0;for(;*s;s++){if(*s=='|'){y++;x=0;continue;} if(*s=='#'){o[n].x=x;o[n].y=-y;n++;} x++;} return n;}
static P ap(int a,P p){P q={M[a][0][0]*p.x+M[a][0][1]*p.y, M[a][1][0]*p.x+M[a][1][1]*p.y}; return q;}
int main(int argc,char**argv){
  P p1[8],p2b[8]; int n1=parse(argv[1],p1), n2=parse(argv[2],p2b); int BB=atoi(argv[3]), TT=atoi(argv[4]);
  int CAP=2*(BB+TT)+10; if(CAP>C0-2)CAP=C0-2; int nm = (argc>5 && !strcmp(argv[5],"noflip")) ? 4 : 8;
  for(int a=0;a<8;a++) for(int c=0;c<8;c++){ // A*Ac = I
    int ok=1; for(int i=0;i<2;i++)for(int j=0;j<2;j++){int s=0;for(int k=0;k<2;k++)s+=M[a][i][k]*M[c][k][j]; if(s!=(i==j))ok=0;} if(ok)inv[a]=c;}
  static P T[20000]; long long consistent=0, consistent_fin=0, connected_cnt=0, undecided=0, cert_inf=0, inconsistent=0, total=0;
  for(int i=0;i<n1;i++) inP1[p1[i].x+C0][p1[i].y+C0]=1;
  for(int a=0;a<nm;a++) for(int bx=-BB;bx<=BB;bx++) for(int by=-BB;by<=BB;by++){
    // order of g
    int fin=0; {P q={0,0}; int A=0; // compose
      int Mx[2][2]={{1,0},{0,1}}; P t={0,0};
      for(int n=1;n<=4;n++){ int N2[2][2]; for(int i=0;i<2;i++)for(int j=0;j<2;j++){N2[i][j]=0;for(int k=0;k<2;k++)N2[i][j]+=M[a][i][k]*Mx[k][j];}
        memcpy(Mx,N2,sizeof Mx); P tt=ap(a,t); t.x=tt.x+bx; t.y=tt.y+by;
        if(Mx[0][0]==1&&Mx[1][1]==1&&Mx[0][1]==0&&Mx[1][0]==0&&t.x==0&&t.y==0){fin=n;break;} } (void)q;(void)A; }
    if(fin==1) continue;
    int ai=inv[a];
    // monotone functional for infinite order: l(p) = <u,p>, u = b + A b, delta = <u,b>
    P Ab=ap(a,(P){bx,by}); long ux=bx+Ab.x, uy=by+Ab.y; long delta=ux*bx+uy*by;
    if(!fin && delta<=0){fprintf(stderr,"BUG: infinite order with delta<=0 a=%d b=(%d,%d)\n",a,bx,by); return 3;}
    if(fin && (ux!=0||uy!=0) && a>=4){fprintf(stderr,"BUG: finite-order reflection with u!=0\n"); return 3;}
    long minl1=1L<<40; for(int i=0;i<n1;i++){long l=ux*p1[i].x+uy*p1[i].y; if(l<minl1)minl1=l;}
    for(int o=0;o<nm;o++) for(int tx=-TT;tx<=TT;tx++) for(int ty=-TT;ty<=TT;ty++){
      P p2[8]; for(int i=0;i<n2;i++){P q=ap(o,p2b[i]); p2[i].x=q.x+tx; p2[i].y=q.y+ty;}
      // P2 marks
      st2++; for(int i=0;i<n2;i++) inP2[p2[i].x+C0][p2[i].y+C0]=st2;
      long maxl2=-(1L<<40); for(int i=0;i<n2;i++){long l=ux*p2[i].x+uy*p2[i].y; if(l>maxl2)maxl2=l;}
      total++;
      stamp++; int nt=0;
      for(int i=0;i<n1;i++){ if(mark[p1[i].x+C0][p1[i].y+C0]!=stamp){mark[p1[i].x+C0][p1[i].y+C0]=stamp; T[nt++]=p1[i];} }
      for(int i=0;i<n2;i++){ if(mark[p2[i].x+C0][p2[i].y+C0]!=stamp){mark[p2[i].x+C0][p2[i].y+C0]=stamp; T[nt++]=p2[i];} }
      int bad=0;
      for(int h=0; h<nt && !bad; h++){
        P c=T[h];
        int isP1 = inP1[c.x+C0][c.y+C0]==1, isP2 = inP2[c.x+C0][c.y+C0]==st2;
        if(!fin){ long l=ux*c.x+uy*c.y;
          if(!isP2 && l>maxl2){bad=3;break;}   // forward escape: infinitely many forced cells
          if(!isP1 && l<minl1){bad=3;break;} } // backward escape
        if(!isP2){ P q=ap(a,c); q.x+=bx; q.y+=by;
          if(abs(q.x)>CAP||abs(q.y)>CAP||nt>=19000){bad=2;break;}
          if(inP1[q.x+C0][q.y+C0]==1){bad=1;break;}           // g(c) must avoid P1
          if(mark[q.x+C0][q.y+C0]!=stamp){mark[q.x+C0][q.y+C0]=stamp; T[nt++]=q;} }
        if(!isP1){ P q={c.x-bx,c.y-by}; q=ap(ai,q);
          if(abs(q.x)>CAP||abs(q.y)>CAP||nt>=19000){bad=2;break;}
          if(inP2[q.x+C0][q.y+C0]==st2){bad=1;break;}         // g^-1(c) must avoid P2
          if(mark[q.x+C0][q.y+C0]!=stamp){mark[q.x+C0][q.y+C0]=stamp; T[nt++]=q;} }
      }
      if(bad==2){undecided++; printf("UNDECIDED A=%d b=(%d,%d) order=%d P2orient=%d t=(%d,%d)\n",a,bx,by,fin,o,tx,ty); continue;}
      if(bad==3){cert_inf++; continue;}
      if(bad){inconsistent++; continue;}
      // also P1 and P2 cells: c in P1∩... consistency: |T\P2| == |T\P1| holds automatically if map is bijective; check counts
      int c1=0,c2=0; for(int h=0;h<nt;h++){ if(inP1[T[h].x+C0][T[h].y+C0]!=1)c1++; if(inP2[T[h].x+C0][T[h].y+C0]!=st2)c2++; }
      if(c1!=c2){fprintf(stderr,"BUG: closed but |T\\P1| != |T\\P2|\n"); return 3;}
      consistent++; if(fin) consistent_fin++;
      // connectivity of S1 = T\P1 (by BFS using stamp2 marks)
      static int vis[W][W]; static int vs=0; vs++;
      P q0; int found=0, cnt=0; static P st[20000]; int sp=0;
      for(int h=0;h<nt;h++) if(inP1[T[h].x+C0][T[h].y+C0]!=1){q0=T[h];found=1;break;}
      if(found){ st[sp++]=q0; vis[q0.x+C0][q0.y+C0]=vs; cnt=1;
        while(sp){P c=st[--sp]; P nb[4]={{c.x+1,c.y},{c.x-1,c.y},{c.x,c.y+1},{c.x,c.y-1}};
          for(int k=0;k<4;k++){P d=nb[k]; if(mark[d.x+C0][d.y+C0]==stamp && inP1[d.x+C0][d.y+C0]!=1 && vis[d.x+C0][d.y+C0]!=vs){vis[d.x+C0][d.y+C0]=vs; st[sp++]=d; cnt++;}}}
      }
      int conn = found && cnt==c1;
      if(conn) connected_cnt++;
      printf("CONSISTENT A=%d b=(%d,%d) order=%d P2orient=%d t=(%d,%d) |T|=%d |S|=%d S_connected=%d T:", a,bx,by,fin,o,tx,ty,nt,c1,conn);
      for(int h=0;h<nt;h++) printf(" (%d,%d)",T[h].x,T[h].y); printf("\n");
    }
  }
  printf("SUMMARY cases=%lld inconsistent=%lld certified_infinite=%lld consistent=%lld finite_order_consistent=%lld connected=%lld UNDECIDED=%lld\n",
         total,inconsistent,cert_inf,consistent,consistent_fin,connected_cnt,undecided);
  if(total!=inconsistent+cert_inf+consistent+undecided){fprintf(stderr,"BUG: counts do not add up\n"); return 3;}
  if(undecided){printf("VERDICT UNDECIDED (some closures left the box without a certificate)\n"); return 2;}
  printf("VERDICT all cases decided\n");
  return 0;
}
