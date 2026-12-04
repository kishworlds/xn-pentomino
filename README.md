# No polyomino can be added to the X and N pentominoes to give the same shape

This repository contains the programs, their outputs, the Lean 4 formalization and the paper for the following result.

> There is no polyomino S, of any size, such that one copy of the X pentomino and one copy of S tile the same shape
> as one copy of the N pentomino and one copy of S (rotations, translations and reflections are all allowed).

This settles the only entry marked "?" in the table "Pentomino Solutions" of Erich Friedman's Problem of the Month for
November 2006, [Math Magic, problem 1106](https://erich-friedman.github.io/mathmagic/1106.html): "Given two polyominoes
P1 and P2 with the same area, what is the smallest area of a polyomino S so that one copy of P1 and S can tile the same
shape as one copy of P2 and S?" The entry is in the row of the N pentomino (the picture `S5.gif` on the page) and the
column of the X pentomino.

The paper also shows, by computer only, that if S may be disconnected there is exactly one solution up to congruence
(the three-cell S shown on the page by Corey Plover, which is not even king-connected), and that the seven entries marked
"?" in the table for pentominoes that may not be turned over have no solution.

- Author: Kish.
- Hexagon record: [hexagon:2612.00418v1](https://hexagonmath.org/2612.00418v1)
- Paper: [`paper/xn-pentomino.pdf`](paper/xn-pentomino.pdf) (TeX source: [`paper/xn-pentomino.tex`](paper/xn-pentomino.tex))
- Which program gives which number of the paper: [`numbers.md`](numbers.md)

## How this was made

The argument, the programs, the Lean code and most of the paper text were produced by the AI system Claude (Anthropic),
working under the author's direction. The proofs and the computations were checked by a separate AI review pass, which
also wrote its own search programs (in [`review/v1/`](review/v1/)). No human mathematician has checked the paper so far.

## What is proved, and how

The common shape is decomposed into chains of the lattice isometry g that carries one copy of S onto the other
(Lemma 1 of the paper). The isometry and the lengths of the chains are bounded (Lemma 2), two cells of X on one orbit
bound the chains further (Lemma 3), and isometries of infinite order have no finite orbits (Lemma 4). This leaves a
finite case analysis: no case with g of finite order or a translation gives a copy of N, and the glide reflections give
exactly eight configurations, all with a three-cell S that is not connected.

**The Main Theorem is formally verified in Lean 4, with no assumptions** (see [below](#the-lean-formalization-lean)).
The classification of the disconnected solutions and the non-flip table are computer-verified only.

## Names in the programs

The programs and logs use the names of the pictures on Friedman's page: `S` is the N pentomino (`S5.gif`), `R` is the F
pentomino (`R5.gif`), and a doubled letter is the mirror image (`SS` = N′, `RR` = F′, `LL` = L′). The reviewer's
programs in `review/v1/` use the usual letters (`N`, `F`). Pieces are given to the C programs as rows, for example
`'.#.|###|.#.'` for X and `'.#|##|#.|#.'` for N.

## How to check

Requirements: Python 3 (standard library only) and a C compiler. Build the C programs first:

```sh
cd code
cc -O2 -o brute brute.c
cc -O2 -o closure_v2 closure_v2.c
cd ../review/v1 && cc -O2 -o rbrute rbrute.c
```

Quick checks (seconds unless stated):

```sh
python3 numbers_check.py                       # every number in numbers.md is in the saved output it names

cd code
python3 certify_v2.py X S flip                 # the finite certificate (Table 1): VERDICT IMPOSSIBLE (all cases covered), about 9 s
python3 certify_v2.py X S noflip               # the same without reflections; also I R, L X, W T with noflip (Table 3)
./closure_v2 '.#.|###|.#.' '.#|##|#.|#.' 12 16  # forced closure (Table 2): 8 solutions, 0 connected, 0 undecided, about 5 s
python3 certify_sanity_v2.py                   # the certificate never says "impossible" on pairs that have solutions
python3 paper_checks_v1.py                     # the small checks of numbers that no other log prints
./brute '.#|##|#.|#.' '.#.|###|.#.' 14          # brute force up to 14 cells: about 13 minutes

sh ../src/fetch_page.sh                        # download Friedman's page to src/1106.html (not included here)
python3 table_full_v2.py flip                  # every entry of the first table (about 11 s)
python3 table_full_v2.py noflip                # every entry of the non-flip table (about 15 s)

cd ../review/v1
python3 rchain.py X N flip 14 16               # the reviewer's chain search
./rbrute X N 1 15                              # the reviewer's brute force up to 15 cells
```

Each program prints what its saved log in the same folder contains (apart from times). `certify_v2.py` exits with code
2 and the verdict "undecided" if any family is left open or, with reflections, if there is a translation candidate; it
never reports "impossible" in that case. `closure_v2` counts every case that leaves its box without a certificate of
infinite growth as `UNDECIDED`.

`table_full_v2.py` reads the two tables from the saved page. The page is not included because it is not ours;
`src/fetch_page.sh` downloads it and compares it with the copy used for the paper (retrieved on 2026-12-04, SHA-256
`b976ab28add63d15880204b8018fd37abdede367f89226e2b17785cb615b5e3d`). On 2026-12-04 the live page was identical to that copy.

## The Lean formalization (`lean/`)

The directory [`lean/`](lean/) is a Lean 4 project. The toolchain is `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`),
and Mathlib is required at its tag `v4.37.0-rc1` (`lakefile.toml`), pinned in `lake-manifest.json` to the commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, which is that tag.

Build (needs [elan](https://github.com/leanprover/elan)):

```sh
cd lean
lake exe cache get     # download the compiled Mathlib for this version
lake build             # builds Problem4; prints the #print axioms lines below
```

The first build of `Problem4` takes about 5 minutes after Mathlib is in place, most of it the kernel evaluation in
`Problem4/Kernel.lean`.

**Main theorem** (`Problem4/Final.lean`, namespace `P4`):

```lean
theorem no_solution (S : Finset Cell) (hS : EdgeConnected S) (h1 h2 h3 h4 : LIso) :
    ¬ (Disjoint (Xset.image h1.app) (S.image h2.app) ∧ Disjoint (Nset.image h3.app) (S.image h4.app) ∧
       Xset.image h1.app ∪ S.image h2.app = Nset.image h3.app ∪ S.image h4.app)
```

`Cell` is `ℤ × ℤ`, `LIso` is a lattice isometry `p ↦ A p + b` (A one of the eight signed permutation matrices, b an
integer vector), `Xset` and `Nset` are the X and N pentominoes, and `EdgeConnected S` says that S is nonempty and
edge-connected. S is any finite set, so its size is not bounded. These definitions are in `Problem4/Basic.lean` and
`Problem4/Final.lean`, and they are what a reader must check: Lean guarantees the proof, not that the statement says
what the problem asks.

The proof formalizes Lemmas 1 to 4 of the paper (the bounds are derived again in the maximum norm). The finite case
analysis is a Boolean function evaluated by the kernel with `decide +kernel`, and its soundness is proved in Lean.
`plover_equation` and `plover_not_connected` check that Plover's disconnected three-cell S satisfies the tiling equation
and is not edge-connected, so the theorem is not vacuous.

**Axioms.** There is no `sorry`, no `admit`, no `native_decide` and no declared `axiom`, and the theorem has no
hypotheses beyond those displayed. Output of `#print axioms` (from `lake build`, 2026-12-04, unchanged; `lean/build_all_m5.log`):

```
'P4.no_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'P4.no_solution_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'P4.main_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'P4.coreA_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'P4.plover_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'P4.plover_not_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[`lean/STATUS.md`](lean/STATUS.md) describes each file, how the Lean proof differs in detail from the paper's text, and
what is not formalized. `lean/gen/proto*.py` are Python versions of the finite check, used to design it; they are not
part of the proof.

## Layout

```
paper/xn-pentomino.tex, .pdf   the paper (amsart; compiles on its own with tectonic; the TikZ figures
                               are included in the .tex; make_tikz_v1.py writes them as fig*_tikz_v1.tex)
lean/                          the Lean 4 formalization of the Main Theorem (Problem4/, STATUS.md, build logs)
numbers.md                     paper number -> program -> saved output
numbers_check.py               looks every number of numbers.md up in its saved output
code/
  framework.py                 lattice isometries, pentominoes, chains (used by the Python programs)
  certify_v2.py                the finite certificate of Section 5 (and Section 8 without reflections)
  certify_sanity_v2.py         the certificate on pairs that have solutions
  closure_v2.c                 forced closure, the independent check of Section 6(a)
  brute.c                      brute force over all free polyominoes S, Section 6(b)
  table_full_v2.py             every entry of both tables of Friedman's page, Section 6(d)
  paper_checks_v1.py           small checks of numbers that no other log prints
  *.log                        the saved outputs
review/v1/                     the reviewer's own programs (rchain.py, rbrute.c, rsanity.py) and their outputs
src/fetch_page.sh              downloads Friedman's page to src/1106.html
```

`code/paper_checks_v1.py` was written for a working folder in which the logs and the Lean project were in other places;
in this copy its three paths were changed to the layout above, and `code/paper_checks_v1.log` is its output in this
layout. Nothing else in the programs or outputs was changed.

## License

- Programs and Lean code: Apache License 2.0 ([`LICENSE`](LICENSE)).
- Paper (`paper/xn-pentomino.tex`, `paper/xn-pentomino.pdf`, and the figure files in `paper/`): Creative Commons
  Attribution 4.0 International (CC BY 4.0, [`paper/LICENSE`](paper/LICENSE)).

## Citation

```
Kish., No polyomino can be added to the X and N pentominoes to give the same shape, 2026.
https://github.com/kishworlds/xn-pentomino
```
