# Prototype of the Lean finite core (same definitions, same loops), to count work and see what passes.
import itertools, sys
X = [(0,0),(1,0),(-1,0),(0,1),(0,-1)]
NB = [(0,0),(0,1),(0,2),(1,2),(1,3)]
def lin(a,p):
    x,y=p
    return [(x,y),(-y,x),(-x,-y),(y,-x),(-x,y),(x,-y),(y,x),(-y,-x)][a]
def g(a,b,p):
    q=lin(a,p); return (q[0]+b[0],q[1]+b[1])
def close(p,q): return abs(p[0]-q[0])<=3 and abs(p[1]-q[1])<=3
def near(p,q):
    dx=abs(p[0]-q[0]); dy=abs(p[1]-q[1]); return dx<=3 and dy<=3 and (dx<=1 or dy<=1) and (dx,dy)!=(0,0)
def w_of(a,b):
    q=lin(a,b); return (b[0]+q[0], b[1]+q[1])
def ebound(a,b):
    if a==0: return 0 if b==(0,0) else 10
    if a in (1,3): return 3
    if a==2: return 1
    return 1 if w_of(a,b)==(0,0) else 10
def is_glide(a,b): return a>=4 and w_of(a,b)!=(0,0)
B=8
DN=set()
for o in range(8):
  for n in NB:
    for n2 in NB:
      if n!=n2:
        d=lin(o,(n[0]-n2[0],n[1]-n2[1])); DN.add(d)
print('DN size',len(DN),sorted(DN))
ops={'close':0,'test':0,'testcmp':0,'vec':0}
def testN(R):
    for q in R:
        for o in range(8):
            ok=True
            for n in NB:
                c=lin(o,n); c=(c[0]+q[0],c[1]+q[1])
                hit=False
                for r in R:
                    ops['testcmp']+=1
                    if r==c: hit=True;break
                if not hit: ok=False;break
            if ok: return True
    return False
def orbit(a,b,p,E):
    L=[p]
    for _ in range(E): L.append(g(a,b,L[-1]))
    return L
def adj(p,q): return abs(p[0]-q[0])+abs(p[1]-q[1])==1
def glide_cert(a,b,e):
    # shared orbit witness: i, i2, s with g^s x_i = x_i2, 1<=s<=SMAX
    SMAX=12
    wit=None
    for i in range(5):
        o=orbit(a,b,X[i],SMAX)
        for s in range(1,SMAX+1):
            if o[s] in X:
                if wit is None or s-1-e[i] < wit[2]-1-e[wit[0]]: wit=(i,X.index(o[s]),s)
                break
    if wit is None: return None
    i,i2,s=wit
    res=[]
    for m in range(0, s-1-e[i]+1):
        k=[m+ei for ei in e]
        orbs=[orbit(a,b,X[j],k[j]) for j in range(5)]
        H=[orbs[j][k[j]] for j in range(5)]
        viol=any((t<k[j] and orbs[j][t] in H) or (1<=t and orbs[j][t] in X) for j in range(5) for t in range(k[j]+1))
        if viol: res.append(('viol',m)); continue
        S=[orbs[j][t] for j in range(5) for t in range(1,k[j]+1)]
        iso=None
        for c in S:
            if not any(adj(c,q) for q in S) and any(d!=c for d in S): iso=c;break
        if iso is None: return ('FAIL',wit,m,k,S)
        res.append(('iso',m,iso,len(set(S))))
    return wit,res
cands=[]; nvec=0; ntest=0; PER={}; PB={}
for a in range(8):
  for bx in range(-B,B+1):
    for by in range(-B,B+1):
      b=(bx,by); E=ebound(a,b)
      orbs=[orbit(a,b,X[j],E) for j in range(5)]
      for i0 in range(5):
        cl=[[e for e in range(E+1) if (ops.__setitem__('close',ops['close']+1) or close(orbs[j][e],X[i0]))] for j in range(5)]
        cl[i0]=[0]
        # DFS with pairwise closeness
        def dfs(j,e,R):
            global nvec
            if j==5:
                nvec+=1
                if not all(any(adj(R[i],R[j]) for j in range(5)) for i in range(5)): return
                ops['test']+=1; PER[a]=PER.get(a,0)+1; PB[(a,b)]=PB.get((a,b),0)+1
                if testN(R): cands.append((a,b,i0,tuple(e)))
                return
            for ej in cl[j]:
                p=orbs[j][ej]
                ops['close']+=len(R)
                if all(((p[0]-r[0]),(p[1]-r[1])) in DN for r in R):
                    dfs(j+1,e+[ej],R+[p])
        dfs(0,[],[])
print('vectors tested',nvec,'ops',ops)
print('test-positive',len(cands)); print(PER); print(sorted(PB.items(),key=lambda x:-x[1])[:15])
bad=[c for c in cands if not is_glide(c[0],c[1])]
print('non-glide test-positive',len(bad), bad[:5])
gl={}
for c in cands:
    a,b,i0,e=c
    r=glide_cert(a,b,e)
    if r is None or r[0]=='FAIL': print('NO CERT',c,r); continue
    gl.setdefault((a,b),[]).append((e,r))
print('glides with candidates',len(gl))
nv=sum(1 for v in gl.values() for e,r in v for x in r[1] if x[0]=='iso')
print('chain-valid configs (iso cert)',nv)
for k,v in gl.items():
    for e,r in v:
        for x in r[1]:
            if x[0]=='iso': print(k,e,r[0],x)
