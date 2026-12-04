# Status of the Lean formalization

Subject: the Main Theorem of the paper (the X and N pentominoes, reflections allowed).

## Result

**Lean 4 checks the Main Theorem with no assumptions.** Lemmas 1 to 4 of the paper are proved inside Lean; there are no
remaining hypotheses. The finite part is evaluated by the kernel with `decide +kernel` (no `native_decide`). There is no
`sorry`, no `admit` and no declared `axiom`.

```
info: Problem4/Final.lean:142:0: 'P4.no_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Problem4/Final.lean:143:0: 'P4.no_solution_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Problem4/Final.lean:144:0: 'P4.main_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Problem4/Final.lean:145:0: 'P4.coreA_all' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Problem4/Final.lean:146:0: 'P4.plover_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Problem4/Final.lean:147:0: 'P4.plover_not_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(`lake build Problem4`, 2026-12-04 15:55, unchanged; log `build_all_m5.log`. The build in which the kernel evaluation
was compiled is `build_kernel_m5.log`, about 4 minutes.)

Versions: `lean-toolchain` is `leanprover/lean4:v4.37.0-rc1`; `lakefile.toml` requires Mathlib at the tag `v4.37.0-rc1`,
and `lake-manifest.json` pins it to the commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, which is that tag in
`leanprover-community/mathlib4`.

## The statement (`Problem4/Final.lean`)

```lean
theorem no_solution (S : Finset Cell) (hS : EdgeConnected S) (h1 h2 h3 h4 : LIso) :
    ¬ (Disjoint (Xset.image h1.app) (S.image h2.app) ∧ Disjoint (Nset.image h3.app) (S.image h4.app) ∧
       Xset.image h1.app ∪ S.image h2.app = Nset.image h3.app ∪ S.image h4.app)
```

In words: for no finite edge-connected set of cells S and no lattice isometries h1, …, h4 is the shape made of the copy
h1(X) of X and the copy h2(S) of S, without overlap, the same as the shape made of the copy h3(N) of N and the copy h4(S)
of S, without overlap. There is no bound on the size or the form of S, and none on the common shape.

Lean guarantees the proof, not that the statement says what the problem asks. These definitions must be read by a person:

- `Cell := ℤ × ℤ` (the centres of the unit squares).
- `LIso`: `p ↦ lin a p + b` with `a < 8`, where `lin` gives the rotations by 0°, 90°, 180°, 270° and the four reflections,
  and `b` is an integer vector. These are all lattice isometries.
- `Xset = {(0,0),(1,0),(-1,0),(0,1),(0,-1)}` (the X pentomino) and `Nset = {(0,0),(0,1),(0,2),(1,2),(1,3)}` (the N
  pentomino; reflections are allowed, so its orientation does not matter).
- `EdgeConnected S`: S is nonempty and any two cells of S are joined by a sequence of cells of S in which consecutive
  cells share an edge.

Non-vacuity (`plover_equation`, `plover_not_connected`): for Plover's disconnected three-cell S (one cell and a domino)
the three conditions do hold, and that S is not edge-connected. So the connectivity hypothesis is exactly what the
theorem uses.

## Files

| file | content | paper |
|---|---|---|
| `Basic.lean` | cells, the eight matrices, isometries and their iterates `gpow`, X and N, connectivity; the multiplication table and inverses of the matrices; iterates of an isometry are isometries; a set with an isolated cell is not connected | preliminaries |
| `Check.lean` | the finite check, a Boolean function `coreA a` | the finite computation |
| `Kernel.lean` | `coreA 0`, …, `coreA 7` evaluated by the kernel (`decide +kernel`; about 4 minutes in all) | the finite computation |
| `Closed.lean` | closed forms of g^n for each of the eight matrices; bounds on z and e from \|e·z\| ≤ K | towards Lemma 2 |
| `Bounds.lean` | the bounds for each type of isometry: b lies in the box \|b\|∞ ≤ 8 and the exponents are bounded, or (glide reflection with all exponents of one parity) the case reduces to the translation g² | Lemma 2, including case (e) |
| `CoreSound.lean` | soundness of the check, and small tables (differences inside N, neighbours, X does not contain N) by `decide +kernel` | links the computation to the proof |
| `Main.lean` | chains (`Sol.chain`); the end points are distinct and form all of the copy of N; the exponents minus their minimum; glide reflections have no periodic points (`glide_aperiodic`); T is the union of the chains; the normal form `main_normalized` | Lemmas 1, 3, 4 |
| `Final.lean` | the theorem in general position `no_solution` (apply the inverse of h1 to reach the normal form), non-vacuity, `#print axioms` | Main Theorem |

Differences from the paper's text (the same argument):

- X is centred at the origin and distances are measured in the maximum norm. The bounds are derived again in Lean:
  \|b\|∞ ≤ 8; the exponents minus their minimum are at most 10 for translations and glide reflections, 3 for
  quarter-turns and 1 for half-turns and reflections.
- "Is a copy of N" is replaced by necessary conditions (one cell and one orientation account for the other four cells;
  every cell has a neighbour; every difference of two cells occurs inside a copy of N). For each case that these do not
  exclude, the check verifies a certificate for a glide reflection: two cells of X on one orbit, hence a bound on the
  least exponent, and for every exponent in that range either a violated chain condition or an isolated cell of S.
- For glide reflections with exponents of one parity, Lean shows that the exponent pattern is exactly that of the
  translation g², and the translation rows of the same check exclude it.

Size of the check (for reference): 8 matrices × the box of 17 × 17 vectors b × 5 base cells of X × exponent vectors
(pruned by the difference condition). 416 cases pass the necessary conditions for a copy of N; all of them are glide
reflections, and all have a certificate. `gen/proto.py` is a Python version of the same check that gives these counts
(`gen/proto2.py` … `proto4.py` are later versions with the same definitions and finer pruning; all print
`test-positive 416`). They were used to design the check and are not part of the proof.

## Not formalized

- The seven entries "?" of the non-flip table (I–F, I–F′, L–X, L′–X, N–X, N′–X, W–T; in the programs I–R, I–RR, L–X,
  LL–X, S–X, SS–X, W–T). These are settled by computation only (`certify_v2.py`, `closure_v2.c` and the reviewer's
  programs). N–X and N′–X also follow from the Main Theorem. The same construction should apply, but it has not been done.
- The check of the whole tables, the brute force (`brute.c`) and the forced closure (`closure_v2.c`).
- The reading of the problem: that the lattice isometries are exactly these maps, and that Friedman's `S5` is the N
  pentomino (see the definitions above).

## How to build

Needs [elan](https://github.com/leanprover/elan).

```sh
cd lean
lake exe cache get     # download the compiled Mathlib for this version
lake build             # builds Problem4; prints the #print axioms lines above
```

The first build of `Problem4` takes about 5 minutes after Mathlib is in place (the kernel evaluation in `Kernel.lean`
about 4 minutes); later builds about 1 minute. These times are from a machine with 48 GB of memory and
`LEAN_NUM_THREADS=4`. The warnings about the module system and about deprecated names in the logs do not affect the
result.
