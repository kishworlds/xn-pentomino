r"""
Polyomino addition: find S with P1+S and P2+S tiling the same T.
Framework: T\P2 --g--> T\P1 (g lattice isometry). Chains from P1 cells to P2 cells + finite g-orbits.
Cells are integer points (cell centers). g(p) = A p + b.
r"""
import itertools, sys
from collections import deque

MATS = [((1,0),(0,1)), ((0,-1),(1,0)), ((-1,0),(0,-1)), ((0,1),(-1,0)),   # rotations 0,90,180,270
        ((-1,0),(0,1)), ((1,0),(0,-1)), ((0,1),(1,0)), ((0,-1),(-1,0))]   # reflections
ROT = [True]*4 + [False]*4

def ap(A, p): return (A[0][0]*p[0]+A[0][1]*p[1], A[1][0]*p[0]+A[1][1]*p[1])
def g_apply(A, b, p):
    q = ap(A, p); return (q[0]+b[0], q[1]+b[1])
def matmul(A, B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))

def norm(cells):
    mx = min(c[0] for c in cells); my = min(c[1] for c in cells)
    return tuple(sorted((c[0]-mx, c[1]-my) for c in cells))
def canon(cells, flips=True):
    ms = MATS if flips else MATS[:4]
    return min(norm([ap(A, c) for c in cells]) for A in ms)

def parse(rows):
    return [(x, -y) for y, r in enumerate(rows) for x, ch in enumerate(r) if ch == '#']

PENT = {
 'I': ['#####'], 'P': ['##','##','#.'], 'U': ['##','#.','##'], 'L': ['#.','#.','#.','##'],
 'Y': ['#.','##','#.','#.'], 'S': ['.#','##','#.','#.'], 'V': ['#..','#..','###'],
 'W': ['#..','##.','.##'], 'T': ['###','.#.','.#.'], 'R': ['.##','##.','.#.'],
 'Z': ['##.','.#.','.##'], 'X': ['.#.','###','.#.'],
}

def g_order(A, b):
    """order of g (None = infinite)"""
    for n in (1,2,3,4):
        # g^n = identity?
        M = ((1,0),(0,1)); bb = (0,0)
        for _ in range(n):
            bb = g_apply(A, b, bb) if False else None
        pass
    # compute directly
    M = ((1,0),(0,1)); t = (0,0)
    for n in range(1, 5):
        # g^n(p) = A^n p + t_n ; t_n = A t_{n-1} + b
        M = matmul(A, M); t = g_apply(A, b, t)
        if M == ((1,0),(0,1)) and t == (0,0): return n
    return None

def neighbors(p):
    x, y = p
    return ((x+1,y),(x-1,y),(x,y+1),(x,y-1))

def connected(cells):
    cells = set(cells)
    if not cells: return False
    s = next(iter(cells)); seen = {s}; dq = deque([s])
    while dq:
        p = dq.popleft()
        for q in neighbors(p):
            if q in cells and q not in seen: seen.add(q); dq.append(q)
    return len(seen) == len(cells)

def candidates(P1, P2c, A, b, kmax, flips=True):
    """All k-vectors (k_x for x in P1) such that {g^{k_x}(x)} is a copy of P2 (canonical P2c).
    DFS with pruning on spread. Returns list of (kvec, P2set)."""
    P1 = list(P1)
    orbits = []
    for x in P1:
        seq = [x]
        for _ in range(kmax):
            seq.append(g_apply(A, b, seq[-1]))
        orbits.append(seq)
    # max spread of P2 in inf norm
    sp = max(max(abs(p[0]-q[0]), abs(p[1]-q[1])) for p in P2c for q in P2c)
    out = []
    def dfs(i, ks, pts):
        if i == len(P1):
            if len(set(pts)) == len(pts) and canon(pts, flips) == P2c:
                out.append((tuple(ks), tuple(pts)))
            return
        for k in range(kmax+1):
            q = orbits[i][k]
            if all(max(abs(q[0]-p[0]), abs(q[1]-p[1])) <= sp for p in pts) and q not in pts:
                dfs(i+1, ks+[k], pts+[q])
    dfs(0, [], [])
    return out

def check_chains(P1, A, b, kvec, P2):
    P1s = set(P1); P2s = set(P2)
    C = set(); chains = []
    for x, k in zip(P1, kvec):
        seq = [x]
        for _ in range(k): seq.append(g_apply(A, b, seq[-1]))
        if (k == 0) != (x in P2s): return None
        if len(set(seq)) != len(seq): return None
        if seq[-1] not in P2s: return None
        if k > 0 and seq[-1] in P1s: return None
        for c in seq[1:-1]:
            if c in P1s or c in P2s: return None
        if C & set(seq): return None
        C |= set(seq); chains.append(seq)
    return C, chains

def finite_completion(P1, P2, A, b, C, order, maxsub=16):
    """For finite-order g: find g-closed union of components of W=Z^2\\orbitclosure(C) making K=C\\P1 plus it connected.
    Returns (ok, info)."""
    P1s = set(P1)
    K = C - P1s
    if not K: return False, 'K empty'
    Ch = set()
    for c in C:
        p = c
        for _ in range(order):
            Ch.add(p); p = g_apply(A, b, p)
    xs = [p[0] for p in Ch]; ys = [p[1] for p in Ch]
    m = 3
    x0, x1, y0, y1 = min(xs)-m, max(xs)+m, min(ys)-m, max(ys)+m
    inbox = lambda p: x0 <= p[0] <= x1 and y0 <= p[1] <= y1
    comp = {}
    comps = []
    # OUT component: flood from box boundary
    def flood(s, cid):
        dq = deque([s]); comp[s] = cid; cells = [s]
        while dq:
            p = dq.popleft()
            for q in neighbors(p):
                if inbox(q) and q not in Ch and q not in comp:
                    comp[q] = cid; dq.append(q); cells.append(q)
        return cells
    border = [(x, y) for x in range(x0, x1+1) for y in (y0, y1)] + [(x, y) for y in range(y0, y1+1) for x in (x0, x1)]
    out_cells = []
    for s in border:
        if s not in comp: out_cells += flood(s, 0)
    comps.append(out_cells)
    for x in range(x0, x1+1):
        for y in range(y0, y1+1):
            p = (x, y)
            if p not in Ch and p not in comp:
                comps.append(flood(p, len(comps)))
    n = len(comps)
    # g action on components (bounded comps map to bounded comps; OUT to OUT)
    perm = []
    for cid, cells in enumerate(comps):
        if cid == 0: perm.append(0); continue
        q = g_apply(A, b, cells[0])
        perm.append(comp.get(q, 0))
    # orbits of components
    seen = set(); corbs = []
    for i in range(n):
        if i in seen: continue
        o = []; j = i
        while j not in o: o.append(j); j = perm[j]
        seen |= set(o); corbs.append(o)
    # adjacency: K cell -> comps
    Kl = list(K)
    adjc = {k: set() for k in Kl}
    for k in Kl:
        for q in neighbors(k):
            if q not in Ch:
                adjc[k].add(comp.get(q, 0) if inbox(q) else 0)
    # only orbits touching K matter (others would be isolated)
    useful = [o for o in corbs if any(c in adjc[k] for k in Kl for c in o)]
    if len(useful) > maxsub: return None, 'too many'
    for r in range(len(useful)+1):
        for sub in itertools.combinations(useful, r):
            S = set(c for o in sub for c in o)
            # graph on K + S
            nodes = [('k', k) for k in Kl] + [('c', c) for c in S]
            start = nodes[0]; seenN = {start}; dq = deque([start])
            while dq:
                t, v = dq.popleft()
                if t == 'k':
                    nb = [('k', q) for q in neighbors(v) if q in K] + [('c', c) for c in adjc[v] if c in S]
                else:
                    nb = [('k', k) for k in Kl if v in adjc[k]]
                for w in nb:
                    if w not in seenN: seenN.add(w); dq.append(w)
            if len(seenN) == len(nodes):
                return True, (sub, comps, Ch)
    return False, 'no connecting set'

def explicit_solution(P1, P2, A, b, C, order, sub, comps, R=None):
    """Build explicit T and verify directly."""
    O = set()
    for o in sub:
        for cid in o:
            if cid == 0: continue
            O |= set(comps[cid])
    if any(0 in o for o in sub):
        # OUT: take cells of comps[0] (box with margin) -- make it g-invariant by intersecting with its orbit images
        out = set(comps[0])
        inv = set(p for p in out if all(g_apply(A, b, p) in out or True for _ in [0]))
        # g-invariant subset: points whose whole orbit lies in out
        def orb(p):
            r = [p]
            for _ in range(order-1): r.append(g_apply(A, b, r[-1]))
            return r
        inv = set(p for p in out if all(q in out for q in orb(p)))
        O |= inv
    T = set(C) | O
    S1 = T - set(P1); S2 = T - set(P2)
    ok = (set(g_apply(A, b, p) for p in S2) == S1) and connected(S1) and len(T) == len(S1)+len(P1) and set(P1) <= T and set(P2) <= T
    return ok, T, S1

def solve_pair(n1, n2, B=12, kmax_inf=14, flips=True, verbose=False, stop_first=True):
    P1 = parse(PENT[n1]); P2c = canon(parse(PENT[n2]), flips)
    res = {'cands': 0, 'chains_ok': 0, 'found': [], 'inf_cands': []}
    mats = MATS if flips else MATS[:4]
    for A in mats:
        for bx in range(-B, B+1):
            for by in range(-B, B+1):
                b = (bx, by)
                order = g_order(A, b)
                if order == 1: continue
                kmax = (order-1) if order else kmax_inf
                for kvec, P2 in candidates(P1, P2c, A, b, kmax, flips):
                    res['cands'] += 1
                    if order is None: res['inf_cands'].append((A, b, kvec))
                    cc = check_chains(P1, A, b, kvec, P2)
                    if cc is None: continue
                    res['chains_ok'] += 1
                    C, chains = cc
                    if order is None:
                        K = C - set(P1)
                        if connected(K):
                            T = C
                            S1 = K; S2 = T - set(P2)
                            assert set(g_apply(A, b, p) for p in S2) == S1
                            res['found'].append(('inf', A, b, kvec, len(S1), sorted(T)))
                            if stop_first: return res
                    else:
                        ok, info = finite_completion(P1, P2, A, b, C, order)
                        if ok:
                            sub, comps, Ch = info
                            ok2, T, S1 = explicit_solution(P1, P2, A, b, C, order, sub, comps)
                            assert ok2, ('explicit verification failed', n1, n2, A, b, kvec)
                            res['found'].append(('fin', A, b, kvec, len(S1), sorted(T)))
                            if stop_first: return res
    return res

if __name__ == '__main__':
    pass
