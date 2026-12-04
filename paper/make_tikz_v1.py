# Writes the TikZ bodies used in paper4_v1.tex (figures 1-3) to paper/fig_tikz_v1.tex.
# Cells are integer points (cell centres); a cell c is drawn as the unit square around c.
OUT = []
def emit(s): OUT.append(s)

def poly(cells, colours, dx=0.0, dy=0.0, outline=True, grid='white'):
    """cells: list of (x,y); colours: dict cell -> tikz colour."""
    cs = set(cells)
    for (x, y) in cells:
        emit(rf'\fill[{colours[(x, y)]}] ({x+dx-0.5:.2f},{y+dy-0.5:.2f}) rectangle ++(1,1);')
    for (x, y) in cells:
        emit(rf'\draw[{grid},line width=0.6pt] ({x+dx-0.5:.2f},{y+dy-0.5:.2f}) rectangle ++(1,1);')
    if outline:
        for (x, y) in cells:
            X, Y = x+dx, y+dy
            if (x+1, y) not in cs: emit(rf'\draw[line width=1.4pt] ({X+0.5:.2f},{Y-0.5:.2f})--({X+0.5:.2f},{Y+0.5:.2f});')
            if (x-1, y) not in cs: emit(rf'\draw[line width=1.4pt] ({X-0.5:.2f},{Y-0.5:.2f})--({X-0.5:.2f},{Y+0.5:.2f});')
            if (x, y+1) not in cs: emit(rf'\draw[line width=1.4pt] ({X-0.5:.2f},{Y+0.5:.2f})--({X+0.5:.2f},{Y+0.5:.2f});')
            if (x, y-1) not in cs: emit(rf'\draw[line width=1.4pt] ({X-0.5:.2f},{Y-0.5:.2f})--({X+0.5:.2f},{Y-0.5:.2f});')

X = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
N = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)]

# ---- Figure 1: X and N with their cell centres
emit('%% FIG1')
poly(X, {c: 'xcol' for c in X})
for c in X: emit(rf'\fill ({c[0]:.2f},{c[1]:.2f}) circle (1.3pt);')
emit(r'\node at (0,-2.1) {$X$};')
emit(r'\draw[line width=0.5pt] (0,0)--(-1.45,1.45) node[anchor=south east,inner sep=1pt,font=\scriptsize] {$(0,0)$};')
off = 4.5
poly(N, {c: 'ncol' for c in N}, dx=off, dy=-1.5)
for c in N: emit(rf'\fill ({c[0]+off:.2f},{c[1]-1.5:.2f}) circle (1.3pt);')
emit(rf'\node at ({off+0.5},-2.6) {{$N$}};')
emit(rf'\draw[line width=0.5pt] ({off:.2f},-1.50)--({off-1.3:.2f},-1.50) node[anchor=east,inner sep=1pt,font=\scriptsize] {{$(0,0)$}};')

# ---- Figure 2: Plover's disconnected configuration, and its chains
emit('%% FIG2')
S = [(-1, -1), (1, -1), (1, -2)]
T = X + S
Np = [(0, 1), (0, 0), (0, -1), (1, -1), (1, -2)]
Sp = [(-1, 0), (-1, -1), (1, 0)]
col1 = {c: 'xcol' for c in X}; col1.update({c: 'scol' for c in S})
poly(T, col1)
emit(r'\node at (0,-3.1) {$X\sqcup S$};')
emit(r'\node at (2.5,-0.5) {\Large $=$};')
off = 5.0
col2 = {c: 'ncol' for c in Np}; col2.update({c: 'scol' for c in Sp})
poly(T, col2, dx=off)
emit(rf"\node at ({off},-3.1) {{$N'\sqcup S'$}};")
off3 = 10.5
col3 = {c: 'black!8' for c in T}
poly(T, col3, dx=off3, grid='black!35')
for c in T:
    tags = []
    if c in X: tags.append('x')
    if c in Np: tags.append('n')
# mark X cells by a dot, N' cells by a ring
for c in X: emit(rf'\fill[xcol!90!black] ({c[0]+off3:.2f},{c[1]:.2f}) circle (2.2pt);')
for c in Np: emit(rf'\draw[ncol!80!black,line width=1.1pt] ({c[0]+off3:.2f},{c[1]:.2f}) circle (4.2pt);')
def arrow(p, q, bend):
    emit(rf'\draw[->,>=stealth,line width=0.8pt,shorten >=4.5pt,shorten <=3pt] ({p[0]+off3:.2f},{p[1]:.2f}) to[bend {bend}=25] ({q[0]+off3:.2f},{q[1]:.2f});')
arrow((1, 0), (-1, -1), 'right')
arrow((-1, -1), (1, -2), 'right')
arrow((-1, 0), (1, -1), 'left')
emit(rf'\node at ({off3},-3.1) {{chains of $g$}};')


# ---- Figure 3: the shapes of the seven non-flip pairs (one-sided pentominoes as used by the programs)
emit('%% FIG3')
def rows(rs):
    return [(x, -y) for y, r in enumerate(rs) for x, ch in enumerate(r) if ch == '#']
SH = [('I', ['#####']), ('F', ['.##', '##.', '.#.']), ("F'", ['##.', '.##', '.#.']), ('L', ['#.', '#.', '#.', '##']),
      ("L'", ['.#', '.#', '.#', '##']), ('N', ['.#', '##', '#.', '#.']), ("N'", ['#.', '##', '.#', '.#']),
      ('W', ['#..', '##.', '.##']), ('T', ['###', '.#.', '.#.']), ('X', ['.#.', '###', '.#.'])]
x0 = 0.0
for name, rs in SH:
    cs = rows(rs)
    w = max(c[0] for c in cs) + 1
    poly(cs, {c: 'black!15' for c in cs}, dx=x0, dy=0, grid='black!50')
    emit(rf'\node at ({x0 + (w-1)/2:.2f},-4.2) {{${name}$}};')
    x0 += w + 1.0

text = '\n'.join(OUT) + '\n'
parts = text.split('%% FIG')
for part in parts[1:]:
    num, body = part.split('\n', 1)
    open(f'paper/fig{num.strip()}_tikz_v1.tex', 'w').write(body)
    print('wrote fig', num.strip(), body.count('\n'), 'lines')
