"""Referee's independent chain search (does not import the worker's code).
For every lattice isometry g(p)=A p+b with |b|_inf<=B and every placement P2' of P2 that touches the
forward g-orbit of some... (see below), decide:
  candidate : there is a bijection x->cell of P2' with g^{k_x}(x)=cell, 0<=k_x<=Kmax   (no chain validity)
  valid     : chains x,g x,..,g^{k_x} x  end at the first P2' hit, never re-enter P1 after step 0, pairwise disjoint
For infinite-order g a valid configuration forces T = union of chains (no finite orbits), so S1=T\\P1 is forced.
usage: rchain.py P1 P2 flip|noflip [B] [Kmax]
"""
import sys, math, itertools
SH = {'I':["#####"],'P':["##","##","#."],'U':["##","#.","##"],'L':["#.","#.","#.","##"],'Y':["#.","##","#.","#."],
      'N':[".#","##","#.","#."],'V':["#..","#..","###"],'W':["#..","##.",".##"],'T':["###",".#.",".#."],
      'F':[".##","##.",".#."],'Z':["##.",".#.",".##"],'X':[".#.","###",".#."]}
def cells(name): return [(x,y) for y,r in enumerate(SH[name]) for x,c in enumerate(r) if c=='#']
# the 8 linear parts, written as functions (rot = det +1)
LIN = [(( 1,0),(0, 1)),((0,-1),( 1,0)),((-1,0),(0,-1)),((0, 1),(-1,0)),   # rotations
       (( 1,0),(0,-1)),((-1,0),(0, 1)),((0, 1),( 1,0)),((0,-1),(-1,0))]   # reflections: horiz axis, vert axis, diag, antidiag
def lin(A,p): return (A[0][0]*p[0]+A[0][1]*p[1], A[1][0]*p[0]+A[1][1]*p[1])
def det(A): return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def G(A,b,p):
    q=lin(A,p); return (q[0]+b[0],q[1]+b[1])
def order(A,b):
    # test g^n = id on three non-collinear points
    pts=[(0,0),(1,0),(0,1)]; cur=pts[:]
    for n in range(1,5):
        cur=[G(A,b,p) for p in cur]
        if cur==pts: return n
    return None
def gtype(A,b):
    o=order(A,b)
    if det(A)==1: return 'identity' if o==1 else ('translation' if o is None else 'rot%d'%(360//o))
    return 'reflection' if o==2 else 'glide'
def orientations(c,flip):
    out=[]
    for A in (LIN if flip else LIN[:4]):
        q=[lin(A,p) for p in c]; mx=min(p[0] for p in q); my=min(p[1] for p in q)
        q=tuple(sorted((p[0]-mx,p[1]-my) for p in q))
        if q not in out: out.append(q)
    return out
def connected(S):
    S=set(S)
    if not S: return False
    st=[next(iter(S))]; seen={st[0]}
    while st:
        x,y=st.pop()
        for q in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if q in S and q not in seen: seen.add(q); st.append(q)
    return len(seen)==len(S)
def run(n1,n2,flip,B=14,Kmax=16,verbose=True):
    P1=cells(n1)
    # centre P1's bounding box as near the origin as the lattice allows (different placement from the worker's)
    cx=(min(p[0] for p in P1)+max(p[0] for p in P1))//2; cy=(min(p[1] for p in P1)+max(p[1] for p in P1))//2
    P1=[(p[0]-cx,p[1]-cy) for p in P1]; P1s=set(P1)
    OR=orientations(cells(n2),flip)
    P2=cells(n2)
    D=max(math.dist(p,q) for p in P2 for q in P2)
    ox=(min(p[0] for p in P1)+max(p[0] for p in P1))/2; oy=(min(p[1] for p in P1)+max(p[1] for p in P1))/2
    rho=max(math.dist(p,(ox,oy)) for p in P1); L=D+2*rho
    print(f"pair {n1}-{n2} flip={flip} B={B} Kmax={Kmax}  D={D:.3f} rho={rho:.3f} L={L:.3f} o=({ox},{oy}) P2 orientations={len(OR)}")
    stat={}
    cand_g={}; fams={}; valid=[]; uncovered=[]
    for A in (LIN if flip else LIN[:4]):
        for bx in range(-B,B+1):
            for by in range(-B,B+1):
                b=(bx,by); ty=gtype(A,b)
                if ty=='identity': continue
                stat.setdefault(ty,[0,0,0,0]); stat[ty][0]+=1
                o=order(A,b); K=Kmax if o is None else o-1
                orb=[]; pos=[]
                for x in P1:
                    s=[x]
                    for _ in range(K):
                        nx=G(A,b,s[-1])
                        if nx==x: break          # short orbit (fixed point / 2-cycle of a rotation)
                        s.append(nx)
                    orb.append(s); pos.append({p:k for k,p in enumerate(s)})
                    assert len(pos[-1])==len(s)
                # every placement of P2 that contains some orbit point of P1[0]
                seenpl=set(); gc=0
                for Q in OR:
                    for q in Q:
                        for p in orb[0]:
                            t=(p[0]-q[0],p[1]-q[1])
                            pl=frozenset((c[0]+t[0],c[1]+t[1]) for c in Q)
                            if pl in seenpl: continue
                            seenpl.add(pl)
                            # options per P1 cell
                            opts=[[(pos[i][c],c) for c in pl if c in pos[i]] for i in range(len(P1))]
                            if any(not o_ for o_ in opts): continue
                            for ch in itertools.product(*opts):
                                if len(set(c for _,c in ch))!=len(P1): continue
                                kv=tuple(k for k,_ in ch)
                                gc+=1; stat[ty][1]+=1
                                m=min(kv); pat=tuple(k-m for k in kv)
                                fams.setdefault(ty,set()).add((A,b,pat,m%2 if ty=='glide' else 0, max(pat)))
                                # validity
                                ok=True; C=set()
                                for i,k in enumerate(kv):
                                    seq=orb[i][:k+1]
                                    if any(c in pl for c in seq[:-1]): ok=False;break     # must stop at first P2 hit
                                    if any(c in P1s for c in seq[1:]): ok=False;break     # never re-enter P1
                                    if C & set(seq): ok=False;break
                                    C|=set(seq)
                                if not ok: continue
                                stat[ty][2]+=1
                                S1=C-P1s; S2=C-set(pl)
                                assert set(G(A,b,p) for p in S2)==S1 and len(C)==len(S1)+len(P1)
                                con=connected(S1) if S1 else False
                                if o is None and con: stat[ty][3]+=1
                                valid.append((ty,A,b,kv,sorted(pl),sorted(S1),con))
                if gc:
                    cand_g.setdefault(ty,set()).add((A,b))
                    if o is None:
                        # completeness of Kmax: shared-orbit bound (Lemma 3) -> max k <= (m-1)+spreadbound
                        best=None
                        for i,x in enumerate(P1):
                            p=x
                            for m in range(1,400):
                                p=G(A,b,p)
                                if p in P1s:
                                    best=m-1 if best is None else min(best,m-1); break
                        if best is None: uncovered.append((ty,A,b,'no two P1 cells share an orbit'))
                        elif best+math.floor(2*L)>Kmax: uncovered.append((ty,A,b,'Kmax too small: need %d'%(best+math.floor(2*L))))
    print("type: [#g, raw candidates(k<=Kmax), valid chain configs, valid&connected(infinite order only)]")
    for k in sorted(stat): print("  ",k,stat[k])
    for ty in sorted(cand_g):
        fs=fams.get(ty,set())
        sp=math.floor(2*L) if ty=='glide' else math.floor(L)
        nf=len(set((A,b,pat,par) for (A,b,pat,par,mx) in fs if mx<=sp)) if ty in('glide','translation') else len(fs)
        print(f"  {ty}: g with candidates={len(cand_g[ty])}, normalised families (spread<={sp})={nf}")
        if verbose and len(cand_g[ty])<=40:
            for A,b in sorted(cand_g[ty]): print("     A=",A,"b=",b)
    print("valid chain configurations:",len(valid))
    Ts=set()
    for v in valid:
        ty,A,b,kv,pl,S1,con=v
        T=frozenset(set(S1)|P1s); Ts.add(T)
        if verbose and len(valid)<=40: print("   ",ty,"A=",A,"b=",b,"k=",kv,"P2=",pl,"S1=",S1,"connected=",con)
    print("distinct T:",len(Ts), " sizes:",sorted(set(len(T) for T in Ts)))
    print("uncovered (need extra argument):",uncovered)
    return stat,valid,uncovered
if __name__=='__main__':
    a=sys.argv
    run(a[1],a[2],a[3]=='flip',int(a[4]) if len(a)>4 else 14,int(a[5]) if len(a)>5 else 16)
