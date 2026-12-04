# Small checks for numbers that the paper states but that no earlier log prints directly.
# Run from code/:  python3 paper_checks_v1.py > paper_checks_v1.log
# (In this repository the logs are in code/ and the Lean project in lean/; the three paths below were adapted to that layout.)
# Reads only existing logs and src/1106.html, and re-runs closure_v2 (noflip) once to pin its box.
import math, re, subprocess, itertools

print('== 1. constants of Lemma 2 for X and N (centred X, o = 0)')
N = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)]
X = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
D2 = max((p[0]-q[0])**2 + (p[1]-q[1])**2 for p in N for q in N)
rho = max(math.hypot(*x) for x in X)
L = math.sqrt(D2) + 2*rho
print(f'diam(N)^2 = {D2}  diam(N) = {math.sqrt(D2):.6f}  rho = {rho}  L = 2+sqrt(10) = {L:.6f}  sqrt2*L = {math.sqrt(2)*L:.6f}  floor(L) = {math.floor(L)}  floor(2L) = {math.floor(2*L)}')

print('== 2. Plover configuration in the orientation of the figure')
M8 = [((1,0),(0,1)),((0,-1),(1,0)),((-1,0),(0,-1)),((0,1),(-1,0)),((-1,0),(0,1)),((1,0),(0,-1)),((0,1),(1,0)),((0,-1),(-1,0))]
ap = lambda A, p: (A[0][0]*p[0]+A[0][1]*p[1], A[1][0]*p[0]+A[1][1]*p[1])
def norm(c):
    mx = min(p[0] for p in c); my = min(p[1] for p in c)
    return tuple(sorted((p[0]-mx, p[1]-my) for p in c))
def canon(c): return min(norm([ap(A, p) for p in c]) for A in M8)
S = {(-1, -1), (1, -1), (1, -2)}
T = set(X) | S
Ncopy = {(0, 1), (0, 0), (0, -1), (1, -1), (1, -2)}
S2 = T - Ncopy
print('T =', sorted(T), '|T| =', len(T))
print('X and S disjoint:', not (set(X) & S), ' Ncopy subset of T:', Ncopy <= T, ' Ncopy is a copy of N:', canon(Ncopy) == canon(N))
print('S2 = T \\ Ncopy =', sorted(S2), ' S2 congruent to S:', canon(S2) == canon(S))
g = lambda p: (-p[0], p[1] - 1)   # g(p) = A p + b with A = diag(-1,1), b = (0,-1): a glide reflection
print('g(S2) == S for g(p) = (-x, y-1):', {g(p) for p in S2} == S, ' g^2 = translation by', (g(g((0, 0)))))
def conn(c, king=False):
    c = set(c); s = next(iter(c)); seen = {s}; st = [s]
    steps = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0) and (king or dx*dy == 0)]
    while st:
        p = st.pop()
        for d in steps:
            q = (p[0]+d[0], p[1]+d[1])
            if q in c and q not in seen: seen.add(q); st.append(q)
    return len(seen) == len(c)
print('S edge-connected:', conn(S), ' S king-connected:', conn(S, True))
# chains x -> g^{k_x}(x) for this g
for x in X:
    p = x; k = 0; seq = [p]
    while p not in Ncopy:
        p = g(p); k += 1; seq.append(p)
    print('  chain from', x, 'k =', k, seq)

print('== 3. the 8 consistent T of closure_XS_B12_T16_v2.log are the images of one T under the symmetries of X')
Ts = []
for line in open('closure_XS_B12_T16_v2.log'):
    if line.startswith('CONSISTENT'):
        cells = re.findall(r'\((-?\d+),(-?\d+)\)', line.split('T:')[1])
        Ts.append(frozenset((int(a)-1, int(b)+1) for a, b in cells))   # recentre: X centre (1,-1) -> (0,0)
T0 = Ts[0]
imgs = {frozenset(ap(A, p) for p in T0) for A in M8}
print('number of consistent T read:', len(Ts), ' distinct:', len(set(Ts)), ' all are images of the first under the 8 symmetries of X:', set(Ts) == imgs)
print('the figure T is among them up to a symmetry of X:', frozenset(T) in imgs)
for t in Ts:
    s = t - set(X)
    assert len(s) == 3 and not conn(s) and not conn(s, True)
print('every S = T \\ X has 3 cells and is neither edge- nor king-connected: True')

print('== 4. table entries by kind (from table_full_*_v2.log)')
for f in ('table_full_flip_v2.log', 'table_full_noflip_v2.log'):
    rows = [l.split() for l in open(f) if re.match(r'^[A-Z]+ [A-Z]+ ', l)]
    q = [r for r in rows if r[2] == '?']
    big = [r for r in rows if r[2] != '?' and int(r[2]) > 8]
    small = [r for r in rows if r[2] != '?' and int(r[2]) <= 8]
    ok = all(r[-2] == 'OK' for r in rows)
    print(f'{f}: entries {len(rows)}  "?" {len(q)} {[r[0]+"-"+r[1] for r in q]}  numeric<=8 (brute-force minimum checked) {len(small)}  numeric>8 {len(big)} {[r[0]+"-"+r[1]+"="+r[2] for r in big]}  all OK {ok}')

print('== 5. box of the non-flip closure runs (the logs do not print it): re-run I-R and X-S with |b|<=12, |t|<=16')
for p1, p2, log in (('#####', '.##|##.|.#.', 'closure_IR_noflip_v2.log'), ('.#.|###|.#.', '.#|##|#.|#.', 'closure_XS_noflip_v2.log')):
    out = subprocess.run(['./closure_v2', p1, p2, '12', '16', 'noflip'], capture_output=True, text=True).stdout
    new = [l for l in out.splitlines() if l.startswith('SUMMARY')][0]
    old = [l.strip() for l in open(log) if l.startswith('SUMMARY')][0]
    print(log, 'identical SUMMARY with BB=12 TT=16:', new == old, '|', new)
print('case count check: (4*25^2-1)*4*33^2 =', (4*25**2-1)*4*33**2, '  flip: (8*25^2-1)*8*33^2 =', (8*25**2-1)*8*33**2,
      '  flip B16 T24: (8*33^2-1)*8*49^2 =', (8*33**2-1)*8*49**2)

print('== 6. Lean source size')
out = subprocess.run('wc -l ../lean/Problem4/*.lean', shell=True, capture_output=True, text=True).stdout
print(out.strip())
print('decide +kernel occurrences:', subprocess.run("grep -c 'decide +kernel' ../lean/Problem4/*.lean | awk -F: '{s+=$2} END {print s}'", shell=True, capture_output=True, text=True).stdout.strip())
print('lines mentioning native_decide / sorry / admit / axiom (to be read by hand; comments included):')
print(subprocess.run("grep -nE 'native_decide|sorry|admit|^axiom ' ../lean/Problem4/*.lean", shell=True, capture_output=True, text=True).stdout.strip())
