# Which program gives which number of the paper

Every number below is in a saved output in this repository. `python3 numbers_check.py` (repository root, standard
library only, runs in under a second) looks each one up in the file named in the table and prints `ALL NUMBERS FOUND`.
The row names (first column) are the row names in `numbers_check.py`.

Paths are relative to the repository root. The programs in `code/` run from `code/`; the reviewer's programs in
`review/v1/` run from `review/v1/`. Times are wall-clock times from the logs or from short re-runs. In the programs and logs the N pentomino is called `S` and the F pentomino `R`, as on Friedman's page (see the
README).

## Section 5 and Table 1: the finite certificate (reflections allowed)

| row | number in the paper | program (command) | output | time |
|---|---|---|---|---|
| L | ρ = 1, D = √10, L = 2 + √10 ≈ 5.162, ⌊L⌋ = 5, ⌊2L⌋ = 10, √2·L ≈ 7.301 | `python3 paper_checks_v1.py` (part 1) | `code/paper_checks_v1.log` | seconds |
| T1-box | search box \|b\|∞ ≤ 11, bound 7.301 for \|g(o) − o\| | `python3 certify_v2.py X S flip` | `code/certify_open_v2.log` (first block) | about 9 s |
| T1 | (i) 583 isometries, 0 candidates; (ii) 88 translations, 0 candidates; (iii) 656 glide reflections, 576 families, 8 valid chain configurations, 0 with connected S; no open family | same | same (`stats` line) | |
| T1-verdict | the case analysis is complete and finds no solution | same | `VERDICT IMPOSSIBLE (all cases covered)` | |
| T1-configs | in all 8 configurations S has 3 cells and is not edge-connected (nor king-connected) | same | the 8 `chain-valid infinite-order config` lines | |
| Prop2 | the 8 shapes T are the images of one 8-cell shape under the 8 symmetries of X; every S is neither edge- nor king-connected | `python3 paper_checks_v1.py` (part 3) | `code/paper_checks_v1.log` | |
| Plover | the configuration of Figure 2: X and S disjoint, N′ a copy of N, g(x, y) = (−x, y − 1) maps S′ onto S, S not connected | `python3 paper_checks_v1.py` (part 2) | `code/paper_checks_v1.log` | |

## Section 6: independent checks

| row | number in the paper | program (command) | output | time |
|---|---|---|---|---|
| T2-B12 | \|b\| ≤ 12, \|t\| ≤ 16: 43 551 288 cases, 18 248 175 inconsistent, 25 303 105 infinite, 8 solutions, 0 connected, 0 undecided | `./closure_v2 '.#.\|###\|.#.' '.#\|##\|#.\|#.' 12 16` | `code/closure_XS_B12_T16_v2.log` | about 5 s |
| T2-B16 | \|b\| ≤ 16, \|t\| ≤ 24: 167 320 888, 68 183 259, 99 137 621, 8, 0, 0 | same with `16 24` | `code/closure_XS_B16_T24_v2.log` | |
| T2-boxes | the case counts are (8·25² − 1)·8·33² and (8·33² − 1)·8·49² | `python3 paper_checks_v1.py` (part 5) | `code/paper_checks_v1.log` | |
| closure-controls | smallest connected S of sizes 5, 7, 4, 5 for I–X, L–X, W–T, V–X; for U–X the forced set is never connected | `./closure_v2` on these pairs with `12 16` | `code/closure_sanity_v2.log` | |
| brute-14 | no solution for n = 1, …, 14; 901 971 free polyominoes at n = 14; 12 min 40 s | `./brute '.#\|##\|#.\|#.' '.#.\|###\|.#.' 14` | `code/brute_SX_n14_v2.log` | 12 min 40 s |
| rbrute-15 | the reviewer's brute force: no solution for n ≤ 15, 3 426 576 free polyominoes at n = 15 | `./rbrute X N 1 15` (in `review/v1/`) | `review/v1/rbrute_XN_flip_n15.log` | |
| rchain | the reviewer's chain search: 6 727 isometries (3 248 + 116 + 841 + 1 682 + 840), 12 glide reflections with candidates, 576 families, 8 valid chain configurations, 0 connected | `python3 rchain.py X N flip 14 16` (in `review/v1/`) | `review/v1/rchain_XN_flip.log` | |
| tables-flip | 66 entries of the first table, 0 mismatches | `python3 table_full_v2.py flip` (needs `src/1106.html`) | `code/table_full_flip_v2.log` | about 11 s |
| tables-noflip | 153 entries of the non-flip table, 0 mismatches | `python3 table_full_v2.py noflip` | `code/table_full_noflip_v2.log` | about 15 s |
| tables-kinds | 64 and 143 numerical entries ≤ 8 (brute-force minimum checked); 1 and 7 entries "?" | `python3 paper_checks_v1.py` (part 4) | `code/paper_checks_v1.log` | |
| certify-controls | on eleven pairs with solutions `certify_v2.py` never reports "impossible" | `python3 certify_sanity_v2.py` | `code/certify_sanity_v2.log` | |

## Section 8 and Table 3: the non-flip table

| row | number in the paper | program (command) | output |
|---|---|---|---|
| T3-IF | I–F: box 14, 723 finite order, 120 translations, 0 candidates | `python3 certify_v2.py I R noflip` | `code/certify_open_v2.log` |
| T3-LX | L–X: box 12, 531, 88, 0 | `python3 certify_v2.py L X noflip` | same |
| T3-XN | X–N: box 11, 531, 88, 0 | `python3 certify_v2.py X S noflip` | same |
| T3-WT | W–T: box 11, 483, 80, 128 candidates (32 maps, 8 placements), 0 valid | `python3 certify_v2.py W T noflip` | same |
| noflip-closure | forced closure without reflections, \|b\| ≤ 12, \|t\| ≤ 16: 10 885 644 cases for each pair, no solution, nothing undecided | `./closure_v2 P1 P2 12 16 noflip` | `code/closure_*_noflip_v2.log`; the box is pinned in `code/paper_checks_v1.log` (part 5) |
| rchain-noflip | the reviewer's chain search finds no valid configuration for I–F, L–X, X–N, W–T | `python3 rchain.py P1 P2 noflip 14 16` | `review/v1/rchain_noflip.log` |
| rbrute-noflip | the reviewer's brute force: no S with at most 12 cells (I–F, W–T) and 13 cells (L–X, N–X) | `./rbrute P1 P2 0 n` | `review/v1/rbrute_*_noflip_*.log` |

## Section 7: the Lean formalization

| row | number in the paper | source | output |
|---|---|---|---|
| lean-lines | 1 410 lines in eight files | `python3 paper_checks_v1.py` (part 6) | `code/paper_checks_v1.log` |
| lean-axioms | `#print axioms P4.no_solution`: `propext`, `Classical.choice`, `Quot.sound` | `lake build` in `lean/` | `lean/build_all_m5.log` |
| lean-kernel-time | the build of the part evaluated by the kernel took 4 min 3 s | `lake build` (the build in which `Problem4.Kernel` was compiled) | `lean/build_kernel_m5.log` |

The Lean builds ran on a separate macOS machine with 48 GB of memory (called "M5" in the log names), with
`LEAN_NUM_THREADS=4`.
