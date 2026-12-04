# Parse both pentomino tables from the page, and check every entry:
#  numeric v<=8 : brute force must give min area exactly v
#  numeric any  : framework (solve_pair) must find some S
#  '?'          : certify must give 0 solutions and 0 open families
import re, subprocess, sys, time
from framework import *
import certify_v2 as C
SH = {'I':'#####','P':'##|##|#.','U':'##|#.|##','L':'#.|#.|#.|##','Y':'#.|##|#.|#.','S':'.#|##|#.|#.',
      'V':'#..|#..|###','W':'#..|##.|.##','T':'###|.#.|.#.','R':'.##|##.|.#.','Z':'##.|.#.|.##','X':'.#.|###|.#.',
      'PP':'##|##|.#','LL':'.#|.#|.#|##','YY':'.#|##|.#|.#','SS':'#.|##|.#|.#','RR':'##.|.##|.#.','ZZ':'.##|.#.|##.'}
for k,v in SH.items(): PENT[k] = v.split('|')
html = open('../src/1106.html').read()
def table(title):
    s = html.index(title); e = html.index('</table>', s)
    t = html[s:e]
    cols = re.findall(r'<th align=center><img src="1106/(\w+?)5\.gif">', t.split('<tr align=center>')[0])
    rows = []
    for r in t.split('<tr align=center>')[1:]:
        name = re.search(r'1106/(\w+?)5\.gif', r).group(1)
        cells = [re.sub(r'<[^>]*>', '', c).strip() for c in r.split('<td>')[1:]]
        rows.append((name, cells))
    ent = []
    for name, cells in rows:
        for j, v in enumerate(cells):
            if v: ent.append((name, cols[j], v))
    return ent
mode = sys.argv[1]
ents = table('<font size=+3>Pentomino Solutions' if mode=='flip' else '<font size=+3>Non-Flip Pentomino Solutions')
flips = mode == 'flip'
print(mode, 'entries', len(ents), flush=True)
bad = 0
for a, b, v in ents:
    t = time.time()
    if v == '?':
        st, sol, log = C.certify(a, b, flips, verbose=False)
        res = f"certify: solutions={len(sol)} open={st['open_family']} tr_cand={st['tr_cand']}"
        ok = len(sol) == 0 and st['open_family'] == 0 and (not flips or st['tr_cand'] == 0)
    else:
        v = int(v)
        r = solve_pair(a, b, B=10, kmax_inf=12, flips=flips, stop_first=True)
        fw = r['found'][0][4] if r['found'] else None
        res = f'framework S size={fw}'
        ok = fw is not None
        if v <= 8:
            args = ['./brute', SH[a], SH[b], str(v)] + (['1', 'noflip'] if not flips else [])
            out = subprocess.run(args, capture_output=True, text=True).stdout
            found_n = [int(m) for m in re.findall(r'n=(\d+) free=\d+ found=[1-9]', out)]
            bn = found_n[0] if found_n else None
            res += f' brute min={bn}'
            ok = ok and bn == v
    if not ok: bad += 1
    print(a, b, v, res, 'OK' if ok else 'MISMATCH', round(time.time()-t, 1), flush=True)
print('mismatches', bad)
