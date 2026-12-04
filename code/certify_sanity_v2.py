from certify_v2 import *
PENT['RR'] = ['##.','.##','.#.']
tests = [('U','X',True),('L','X',True),('W','T',True),('V','X',True),('I','R',True),('I','U',False),('U','X',False),('V','X',False),('W','X',False),('I','X',False),('Z','X',False)]
for a,b,f in tests:
    st, sol, log = certify(a,b,f,verbose=False)
    print(a,b,'flip' if f else 'noflip','solutions',len(sol),'open',st['open_family'], {k:v for k,v in st.items() if v}, flush=True)
