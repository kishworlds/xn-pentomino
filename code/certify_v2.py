r"""
Impossibility certificate for polyomino addition of a pair (P1,P2).
Implements the case analysis of attack_v1.md with explicit bounds:
  D2 = Euclidean diameter of P2 (cell centres), o = centre of P1's bounding box, rho = max |x-o|_2 over P1,
  L = D2 + 2*rho.
  finite-order g:  |g(o)-o| <= sqrt2*L, k_x <= ord-1
  translation:     |v| <= L, k_min = 0 (normalised), spread <= L
  glide, mixed parity of k: |g(o)-o| <= sqrt2*L, k_min in {0,1} (normalised mod 2), spread <= 2L
  glide, same parity: reduces to "a slide of P1 is congruent to P2" = translation candidates (must be empty)
Then for each infinite-order family the shared-orbit bound on k_min, chain validity, connectivity.

v2 (2026-12-04, after review_v1.md):
  * the same-parity glide case is only covered when there are NO translation candidates; this is now checked:
    the run reports complete=False (and __main__ exits with code 2) if flips and tr_cand > 0, or if an open family exists.
  * finite_completion returning None ('too many' subsets) raises instead of being skipped silently.
  * finite-order candidates are also counted as distinct placements (A, b, set P2) -> 'fin_cand_distinct'
    and as distinct bijections (A, b, x -> g^{k_x}(x)) -> 'fin_cand_bij'
    (v1 counted k-vectors; a cell fixed by g gets k = 0..ord-1, so W-T noflip gave 128 = 32 x 4).
  * prints the search box R and the k ranges; chain-valid configs also report king-connectivity of S.
"""
import sys, math
from framework import *

def certify(n1, n2, flips=True, verbose=True):
    P1 = parse(PENT[n1]); P2 = parse(PENT[n2]); P2c = canon(P2, flips)
    D2 = max(math.dist(p, q) for p in P2 for q in P2)
    xs = [p[0] for p in P1]; ys = [p[1] for p in P1]
    o = ((min(xs)+max(xs))/2, (min(ys)+max(ys))/2)
    rho = max(math.dist(p, o) for p in P1)
    L = D2 + 2*rho
    Bb = math.sqrt(2)*L
    log = []
    def say(*a):
        s = ' '.join(str(x) for x in a); log.append(s)
        if verbose: print(s, flush=True)
    say(f'pair {n1}-{n2} flips={flips}: D2={D2:.3f} o={o} rho={rho:.3f} L={L:.3f} |g(o)-o|<= {Bb:.3f}')
    mats = MATS if flips else MATS[:4]
    stats = {'fin_g':0,'fin_cand':0,'fin_chain':0,'fin_sol':0,
             'tr_g':0,'tr_cand':0,'gl_g':0,'gl_cand':0,'inf_family':0,'inf_cfg':0,'inf_chain':0,'inf_sol':0,'open_family':0,
             'fin_cand_distinct':0, 'fin_cand_bij':0}
    fin_distinct = set(); fin_bij = set()
    R = int(math.ceil(Bb + 2*max(abs(o[0]), abs(o[1])))) + 1
    say(f'  search box |b|_inf <= {R}; finite order: k in [0, ord-1]; translation: spread <= {int(math.floor(L+1e-9))}, k_min = 0;'
        f' glide (mixed parity): spread <= {int(math.floor(2*L+1e-9))}, k_min in {{0,1}} then shared-orbit bound')
    solutions = []
    for A in mats:
        Ao = ap(A, o)
        for bx in range(-R, R+1):
            for by in range(-R, R+1):
                b = (bx, by)
                go = (Ao[0]+bx, Ao[1]+by)  # g(o)
                beta = (go[0]-o[0], go[1]-o[1])
                order = g_order(A, b)
                if order == 1: continue
                isrot = A in MATS[:4]
                if order is not None:
                    if math.hypot(*beta) > Bb + 1e-9: continue
                    stats['fin_g'] += 1
                    for kvec, P2s in candidates(P1, P2c, A, b, order-1, flips):
                        stats['fin_cand'] += 1
                        key = (A, b, frozenset(P2s))
                        if key not in fin_distinct:
                            fin_distinct.add(key); stats['fin_cand_distinct'] += 1
                        keyb = (A, b, tuple(P2s))   # the bijection x -> g^{k_x}(x)
                        if keyb not in fin_bij:
                            fin_bij.add(keyb); stats['fin_cand_bij'] += 1
                        cc = check_chains(P1, A, b, kvec, P2s)
                        if cc is None: continue
                        stats['fin_chain'] += 1
                        ok, info = finite_completion(P1, P2s, A, b, cc[0], order)
                        if ok is None:
                            raise RuntimeError(f'finite_completion gave up ({info}) at A={A} b={b} k={kvec}')
                        if ok:
                            stats['fin_sol'] += 1; solutions.append(('fin', A, b, kvec))
                    continue
                # infinite order
                if isrot:  # translation
                    if math.hypot(*beta) > L + 1e-9: continue
                    stats['tr_g'] += 1
                    spread = int(math.floor(L + 1e-9))
                    kmins = [0]
                else:
                    if math.hypot(*beta) > Bb + 1e-9: continue
                    stats['gl_g'] += 1
                    spread = int(math.floor(2*L + 1e-9))
                    kmins = [0, 1]
                # normalised candidates: DFS with k in [0, spread+1], keep those with min k in kmins
                fams = set()
                for kvec, P2s in candidates(P1, P2c, A, b, spread+1, flips):
                    m = min(kvec)
                    if m not in kmins: continue
                    if isrot: pat = tuple(k-m for k in kvec); par = 0
                    else: pat = tuple(k-m for k in kvec); par = m
                    if max(pat) > spread: continue
                    fams.add((pat, par))
                for pat, par in fams:
                    if isrot: stats['tr_cand'] += 1
                    else: stats['gl_cand'] += 1
                    stats['inf_family'] += 1
                    # shared orbits: x' = g^m(x), m>=1
                    bound = None
                    for i, x in enumerate(P1):
                        p = x
                        for m in range(1, 200):
                            p = g_apply(A, b, p)
                            if p in P1:
                                # k_x <= m-1 -> kmin <= m-1-pat[i]
                                bnd = m - 1 - pat[i]
                                bound = bnd if bound is None else min(bound, bnd)
                                break
                    if bound is None:
                        stats['open_family'] += 1
                        say('OPEN family (no shared orbit):', MATS.index(A), b, pat, par)
                        continue
                    step = 1 if isrot else 2
                    kmin = par
                    while kmin <= bound:
                        kvec = tuple(k+kmin for k in pat)
                        stats['inf_cfg'] += 1
                        # recompute P2 for this kvec
                        P2s = []
                        for x, k in zip(P1, kvec):
                            p = x
                            for _ in range(k): p = g_apply(A, b, p)
                            P2s.append(p)
                        assert canon(P2s, flips) == P2c
                        cc = check_chains(P1, A, b, kvec, P2s)
                        if cc is not None:
                            stats['inf_chain'] += 1
                            K = cc[0] - set(P1)
                            say('  chain-valid infinite-order config:', MATS.index(A), b, kvec, '|K|=', len(K), 'connected=', connected(K),
                                'king_connected=', king_connected(K))
                            if connected(K):
                                stats['inf_sol'] += 1; solutions.append(('inf', A, b, kvec))
                        kmin += step
    # v2: completeness of the case analysis.
    #  - open families (no shared orbit) are not bounded by Lemma 3;
    #  - same-parity glides are covered only through 'no translation candidate' (Lemma 2, last case).
    complete = stats['open_family'] == 0 and (not flips or stats['tr_cand'] == 0)
    stats['complete'] = complete
    say('stats', stats)
    say('solutions', len(solutions), 'open families', stats['open_family'], 'complete', complete)
    if len(solutions) == 0:
        say('VERDICT', 'IMPOSSIBLE (all cases covered)' if complete else 'UNDECIDED (case analysis incomplete)')
    else:
        say('VERDICT', 'SOLUTION FOUND')
    return stats, solutions, log

def king_connected(cells):
    cells = set(cells)
    if not cells: return False
    s = next(iter(cells)); seen = {s}; st = [s]
    while st:
        p = st.pop()
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                q = (p[0]+dx, p[1]+dy)
                if q in cells and q not in seen: seen.add(q); st.append(q)
    return len(seen) == len(cells)

if __name__ == '__main__':
    PENT['RR'] = ['##.','.##','.#.']
    flips = sys.argv[3] != 'noflip' if len(sys.argv) > 3 else True
    st, sol, _ = certify(sys.argv[1], sys.argv[2], flips)
    if len(sol) == 0 and not st['complete']:
        sys.exit(2)
