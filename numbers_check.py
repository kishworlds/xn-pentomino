# Looks up every number of numbers.md in the saved output it names.
# Run from the repository root:  python3 numbers_check.py   (standard library only, under a second)
import os, sys

ROOT = os.path.dirname(os.path.abspath(__file__))

# (row, file relative to the repository root, strings that must occur in that file)
ROWS = [
    ('L', 'code/paper_checks_v1.log', ['L = 2+sqrt(10) = 5.162278', 'sqrt2*L = 7.300563', 'floor(L) = 5', 'floor(2L) = 10']),
    ('T1-box', 'code/certify_open_v2.log', ['pair X-S flips=True: D2=3.162 o=(1.0, -1.0) rho=1.000 L=5.162 |g(o)-o|<= 7.301',
                                           'search box |b|_inf <= 11']),
    ('T1', 'code/certify_open_v2.log', ["{'fin_g': 583, 'fin_cand': 0, 'fin_chain': 0, 'fin_sol': 0, 'tr_g': 88, 'tr_cand': 0, "
                                        "'gl_g': 656, 'gl_cand': 576, 'inf_family': 576, 'inf_cfg': 8, 'inf_chain': 8, 'inf_sol': 0, "
                                        "'open_family': 0"]),
    ('T1-verdict', 'code/certify_open_v2.log', ['VERDICT IMPOSSIBLE (all cases covered)']),
    ('T1-configs', 'code/certify_open_v2.log', ['|K|= 3 connected= False king_connected= False']),
    ('Prop2', 'code/paper_checks_v1.log', ['number of consistent T read: 8  distinct: 8  all are images of the first under the 8 symmetries of X: True',
                                           'every S = T \\ X has 3 cells and is neither edge- nor king-connected: True']),
    ('Plover', 'code/paper_checks_v1.log', ["g(S2) == S for g(p) = (-x, y-1): True",
                                            'S edge-connected: False  S king-connected: False']),
    ('T2-B12', 'code/closure_XS_B12_T16_v2.log', ['SUMMARY cases=43551288 inconsistent=18248175 certified_infinite=25303105 consistent=8 '
                                                  'finite_order_consistent=0 connected=0 UNDECIDED=0']),
    ('T2-B16', 'code/closure_XS_B16_T24_v2.log', ['SUMMARY cases=167320888 inconsistent=68183259 certified_infinite=99137621 consistent=8 '
                                                  'finite_order_consistent=0 connected=0 UNDECIDED=0']),
    ('T2-boxes', 'code/paper_checks_v1.log', ['flip: (8*25^2-1)*8*33^2 = 43551288', 'flip B16 T24: (8*33^2-1)*8*49^2 = 167320888']),
    ('closure-controls', 'code/closure_sanity_v2.log', ['pair I-X flip:', '32 |S|=5', 'pair L-X flip:', '8 |S|=7',
                                                        'pair W-T flip:', '4 |S|=4', 'pair V-X flip:', '16 |S|=5',
                                                        'pair U-X flip:', 'consistent=80 finite_order_consistent=64 connected=0']),
    ('brute-14', 'code/brute_SX_n14_v2.log', ['n=14 free=901971 found=0', '12:39.77 total']),
    ('rbrute-15', 'review/v1/rbrute_XN_flip_n15.log', ['n=15 free=3426576 found=0']),
    ('rchain', 'review/v1/rchain_XN_flip.log', ['glide [3248, 3760, 8, 0]', 'reflection [116, 0, 0, 0]', 'rot180 [841, 0, 0, 0]',
                                                'rot90 [1682, 0, 0, 0]', 'translation [840, 0, 0, 0]',
                                                'glide: g with candidates=12, normalised families (spread<=10)=576',
                                                'valid chain configurations: 8', 'distinct T: 8']),
    ('tables-flip', 'code/table_full_flip_v2.log', ['flip entries 66', 'mismatches 0']),
    ('tables-noflip', 'code/table_full_noflip_v2.log', ['noflip entries 153', 'mismatches 0']),
    ('tables-kinds', 'code/paper_checks_v1.log', ['table_full_flip_v2.log: entries 66  "?" 1',
                                                  'numeric<=8 (brute-force minimum checked) 64',
                                                  'table_full_noflip_v2.log: entries 153  "?" 7',
                                                  'numeric<=8 (brute-force minimum checked) 143']),
    ('certify-controls', 'code/certify_sanity_v2.log', ['U X flip solutions 6 open 0', 'L X flip solutions 0 open 4',
                                                        'W T flip solutions 0 open 16', 'V X flip solutions 4 open 4',
                                                        'I R flip solutions 0 open 32', 'I U noflip solutions', 'U X noflip solutions',
                                                        'V X noflip solutions', 'W X noflip solutions', 'I X noflip solutions 0 open',
                                                        'Z X noflip solutions 0 open']),
    ('T3-IF', 'code/certify_open_v2.log', ['pair I-R flips=False', 'search box |b|_inf <= 14',
                                           "{'fin_g': 723, 'fin_cand': 0, 'fin_chain': 0, 'fin_sol': 0, 'tr_g': 120, 'tr_cand': 0"]),
    ('T3-LX', 'code/certify_open_v2.log', ['pair L-X flips=False', 'search box |b|_inf <= 12',
                                           "{'fin_g': 531, 'fin_cand': 0, 'fin_chain': 0, 'fin_sol': 0, 'tr_g': 88, 'tr_cand': 0"]),
    ('T3-XN', 'code/certify_open_v2.log', ['pair X-S flips=False']),
    ('T3-WT', 'code/certify_open_v2.log', ['pair W-T flips=False', "{'fin_g': 483, 'fin_cand': 128, 'fin_chain': 0",
                                           "'fin_cand_distinct': 8, 'fin_cand_bij': 32"]),
    ('noflip-closure', 'code/paper_checks_v1.log', ['(4*25^2-1)*4*33^2 = 10885644']),
] + [
    ('noflip-closure-' + p, 'code/closure_%s_noflip_v2.log' % p, ['SUMMARY cases=10885644', 'consistent=0', 'UNDECIDED=0'])
    for p in ('IR', 'IRR', 'LX', 'LLX', 'SX', 'SSX', 'WT', 'XS')
] + [
    ('rchain-noflip', 'review/v1/rchain_noflip.log', ['pair I-F flip=False', 'pair L-X flip=False', 'pair X-N flip=False', 'pair W-T flip=False']),
    ('rbrute-noflip', 'review/v1/rbrute_IF_noflip_n12.log', ['n=12 free=63600 found=0']),
    ('rbrute-noflip', 'review/v1/rbrute_WT_noflip_n12.log', ['n=12 free=63600 found=0']),
    ('rbrute-noflip', 'review/v1/rbrute_LX_noflip_n13.log', ['n=13 free=238591 found=0']),
    ('rbrute-noflip', 'review/v1/rbrute_NX_noflip_n13.log', ['n=13 free=238591 found=0']),
    ('lean-lines', 'code/paper_checks_v1.log', ['1410 total']),
    ('lean-axioms', 'lean/build_all_m5.log', ["'P4.no_solution' depends on axioms: [propext, Classical.choice, Quot.sound]",
                                              'Build completed successfully']),
    ('lean-kernel-time', 'lean/build_kernel_m5.log', ['real\t4m2.705s', 'Build completed successfully']),
]

bad = 0
for row, f, needles in ROWS:
    try:
        text = open(os.path.join(ROOT, f), encoding='utf-8').read()
    except OSError as e:
        print('MISSING FILE', row, f, e); bad += 1; continue
    for s in needles:
        if s not in text:
            print('NOT FOUND', row, f, repr(s)); bad += 1
print('checked', len(ROWS), 'rows')
if bad:
    print(bad, 'NUMBERS NOT FOUND'); sys.exit(1)
print('ALL NUMBERS FOUND')
