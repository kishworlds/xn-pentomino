import io,contextlib,sys
sys.path.insert(0,'.')
import rchain
for a,b,f in [('I','X',True),('L','X',True),('W','T',True),('I','U',False),('X','U',True),('X','W',True),('X','V',True)]:
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        stat,valid,unc=rchain.run(a,b,f,10,14,False)
    inf=[v for v in valid if v[0] in('glide','translation') and v[6]]
    fin=[v for v in valid if v[0] not in('glide','translation')]
    print(a,b,'flip' if f else 'noflip','valid=',len(valid),'inf-order connected=',len(inf),'min|S| among them=',min([len(v[5]) for v in inf],default=None),'finite-order valid chain cfgs=',len(fin),'uncovered=',len(unc))
# W-T noflip: do the candidate rotations fix a W cell?
buf=io.StringIO()
