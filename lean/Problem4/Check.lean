/-
The finite core: a Boolean checker over a bounded set of (g, exponent vectors), proved by kernel evaluation.
-/
import Problem4.Basic

namespace P4

/-- translation part of g² for a reflection: g² p = p + wv a b -/
def wv (a : ℕ) (b : Cell) : Cell := (b.1 + (lin a b).1, b.2 + (lin a b).2)

/-- glide reflection = reflection part with a non-zero translation part of g² -/
def isGlide (a : ℕ) (b : Cell) : Bool := decide (4 ≤ a ∧ a < 8 ∧ wv a b ≠ (0, 0))

/-- bound on the exponents e_j that the checker enumerates -/
def ebound (a : ℕ) (b : Cell) : ℕ :=
  if a = 0 then (if b = (0, 0) then 0 else 10)
  else if a = 2 then 1
  else if a < 4 then 3
  else if wv a b = (0, 0) then 1 else 10

def closeB (p q : Cell) : Bool :=
  decide (-3 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 3 ∧ -3 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 3)

/-- p - q is a difference of two distinct cells of a copy of N -/
def dnB (p q : Cell) : Bool :=
  let A := (p.1 - q.1).natAbs
  let B := (p.2 - q.2).natAbs
  (decide (A ≤ 1 ∧ 1 ≤ B ∧ B ≤ 3 ∧ ¬ (A = 0 ∧ B = 3))) || (decide (B ≤ 1 ∧ 1 ≤ A ∧ A ≤ 3 ∧ ¬ (B = 0 ∧ A = 3)))

def adjB (p q : Cell) : Bool := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs == 1

/-- necessary condition for the list R to be a copy of N: some cell q and some orientation o
    with q + lin o (nb i) ∈ R for i = 1..4 -/
def testN (R : List Cell) : Bool :=
  R.any fun q => (List.range 8).any fun o =>
    [nb 1, nb 2, nb 3, nb 4].all fun n => R.contains (lin o n + q)

/-- every cell of R has an edge-neighbour in R -/
def noIso (R : List Cell) : Bool := R.all fun p => R.any fun q => adjB p q

def XL : List Cell := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

def kv (k : List ℕ) (j : ℕ) : ℕ := k.getD j 0

/-- hits g^{k_j}(x_j) -/
def HL (a : ℕ) (b : Cell) (k : List ℕ) : List Cell := (List.range 5).map fun j => gpow a b (kv k j) (xc j)

/-- some chain violates the chain conditions -/
def chainBad (a : ℕ) (b : Cell) (k : List ℕ) : Bool :=
  (List.range 5).any fun j => (List.range (kv k j + 1)).any fun τ =>
    (decide (τ < kv k j) && (HL a b k).contains (gpow a b τ (xc j))) ||
    (decide (1 ≤ τ) && XL.contains (gpow a b τ (xc j)))

/-- the cells g^τ(x_j), 1 ≤ τ ≤ k_j  (= S when g has no finite orbit) -/
def SL (a : ℕ) (b : Cell) (k : List ℕ) : List Cell :=
  (List.range 5).flatMap fun j => (List.range (kv k j)).map fun τ => gpow a b (τ + 1) (xc j)

/-- SL has a cell c with no neighbour in SL, and another cell d -/
def isoCert (a : ℕ) (b : Cell) (k : List ℕ) : Bool :=
  (SL a b k).any fun c => (SL a b k).any (fun d => c != d) && (SL a b k).all fun q => !adjB c q

/-- glide certificate: x_{i2} = g^s(x_i) (shared orbit), so k_i ≤ s-1, i.e. the shift m < s - e_i;
    for every such m the chains k = e + m are invalid or S has an isolated cell -/
def glideCert (a : ℕ) (b : Cell) (e : List ℕ) : Bool :=
  (List.range 5).any fun i => (List.range 5).any fun i2 => (List.range 13).any fun s =>
    decide (1 ≤ s) && gpow a b s (xc i) == xc i2 &&
    (List.range (s - kv e i)).all fun m => chainBad a b (e.map (· + m)) || isoCert a b (e.map (· + m))

def Rv (a : ℕ) (b : Cell) (e : ℕ) (j : ℕ) : Cell := gpow a b e (xc j)

/-- the leaf test -/
def leafB (a : ℕ) (b : Cell) (e0 e1 e2 e3 e4 : ℕ) : Bool :=
  let R := [Rv a b e0 0, Rv a b e1 1, Rv a b e2 2, Rv a b e3 3, Rv a b e4 4]
  !(noIso R && testN R) || (isGlide a b && glideCert a b [e0, e1, e2, e3, e4])

def okE (i0 j e : ℕ) : Bool := !(i0 == j) || e == 0

/-- all exponent vectors for one g -/
def coreAB (a : ℕ) (b : Cell) : Bool :=
  let E := ebound a b
  (List.range 5).all fun i0 =>
  (List.range (E + 1)).all fun e0 =>
    !(okE i0 0 e0 && closeB (Rv a b e0 0) (xc i0)) ||
  (List.range (E + 1)).all fun e1 =>
    !(okE i0 1 e1 && closeB (Rv a b e1 1) (xc i0) && dnB (Rv a b e1 1) (Rv a b e0 0)) ||
  (List.range (E + 1)).all fun e2 =>
    !(okE i0 2 e2 && closeB (Rv a b e2 2) (xc i0) && dnB (Rv a b e2 2) (Rv a b e0 0) &&
      dnB (Rv a b e2 2) (Rv a b e1 1)) ||
  (List.range (E + 1)).all fun e3 =>
    !(okE i0 3 e3 && closeB (Rv a b e3 3) (xc i0) && dnB (Rv a b e3 3) (Rv a b e0 0) &&
      dnB (Rv a b e3 3) (Rv a b e1 1) && dnB (Rv a b e3 3) (Rv a b e2 2)) ||
  (List.range (E + 1)).all fun e4 =>
    !(okE i0 4 e4 && closeB (Rv a b e4 4) (xc i0) && dnB (Rv a b e4 4) (Rv a b e0 0) &&
      dnB (Rv a b e4 4) (Rv a b e1 1) && dnB (Rv a b e4 4) (Rv a b e2 2) &&
      dnB (Rv a b e4 4) (Rv a b e3 3)) ||
    leafB a b e0 e1 e2 e3 e4

/-- integers -K..K -/
def zr (K : ℕ) : List ℤ := (List.range (2 * K + 1)).map fun (i : ℕ) => ((i : ℕ) : ℤ) - ((K : ℕ) : ℤ)

def coreA (a : ℕ) : Bool := (zr 8).all fun bx => (zr 8).all fun by_ => coreAB a (bx, by_)

end P4
