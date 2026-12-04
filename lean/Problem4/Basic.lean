/-
Problem 4 (Friedman, Math Magic Nov 2006): X pentomino and N pentomino.
Basic definitions: cells, the 8 linear parts of lattice isometries, iterates.
-/
import Mathlib

namespace P4

abbrev Cell := ℤ × ℤ

/-- the 8 linear parts (signed permutation matrices); index ≥ 7 behaves like 7 -/
def lin (a : ℕ) (p : Cell) : Cell :=
  match a with
  | 0 => (p.1, p.2)
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | 3 => (p.2, -p.1)
  | 4 => (-p.1, p.2)
  | 5 => (p.1, -p.2)
  | 6 => (p.2, p.1)
  | _ => (-p.2, -p.1)

/-- the lattice isometry p ↦ lin a p + b -/
def gapp (a : ℕ) (b : Cell) (p : Cell) : Cell := ((lin a p).1 + b.1, (lin a p).2 + b.2)

/-- iterate: gpow a b n = g^n -/
def gpow (a : ℕ) (b : Cell) : ℕ → Cell → Cell
  | 0, p => p
  | n + 1, p => gapp a b (gpow a b n p)

/-- composition table: lin a ∘ lin c = lin (mulT a c) -/
def mulT (a c : ℕ) : ℕ :=
  ([[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 6, 4, 5], [2, 3, 0, 1, 5, 4, 7, 6], [3, 0, 1, 2, 6, 7, 5, 4],
    [4, 6, 5, 7, 0, 2, 1, 3], [5, 7, 4, 6, 2, 0, 3, 1], [6, 5, 7, 4, 3, 1, 0, 2], [7, 4, 6, 5, 1, 3, 2, 0]].getD
    a []).getD c 0

/-- inverse table: lin (invT a) ∘ lin a = id -/
def invT (a : ℕ) : ℕ := [0, 3, 2, 1, 4, 5, 6, 7].getD a 0

theorem lin_fst_snd (a : ℕ) (p : Cell) : lin a p = lin a (p.1, p.2) := rfl

theorem lin_add (a : ℕ) (p q : Cell) : lin a (p + q) = lin a p + lin a q := by
  unfold lin; split <;> ext <;> simp <;> ring

theorem lin_sub (a : ℕ) (p q : Cell) : lin a (p - q) = lin a p - lin a q := by
  unfold lin; split <;> ext <;> simp <;> ring

theorem lin_zero (a : ℕ) : lin a 0 = 0 := by
  unfold lin; split <;> rfl

theorem lin_mul (a c : ℕ) (ha : a < 8) (hc : c < 8) (p : Cell) : lin a (lin c p) = lin (mulT a c) p := by
  interval_cases a <;> interval_cases c <;> simp [lin, mulT]

theorem mulT_lt (a c : ℕ) (ha : a < 8) (hc : c < 8) : mulT a c < 8 := by
  interval_cases a <;> interval_cases c <;> decide

theorem lin_inv (a : ℕ) (ha : a < 8) (p : Cell) : lin (invT a) (lin a p) = p := by
  interval_cases a <;> simp [lin, invT]

theorem invT_lt (a : ℕ) (ha : a < 8) : invT a < 8 := by
  interval_cases a <;> decide

theorem lin_injective (a : ℕ) (ha : a < 8) : Function.Injective (lin a) := by
  intro p q h
  have := congrArg (lin (invT a)) h
  rwa [lin_inv a ha, lin_inv a ha] at this

theorem gapp_eq (a : ℕ) (b p : Cell) : gapp a b p = lin a p + b := rfl

theorem gapp_injective (a : ℕ) (ha : a < 8) (b : Cell) : Function.Injective (gapp a b) := by
  intro p q h
  rw [gapp_eq, gapp_eq] at h
  exact lin_injective a ha (add_right_cancel h)

theorem gpow_zero (a : ℕ) (b p : Cell) : gpow a b 0 p = p := rfl

theorem gpow_succ (a : ℕ) (b p : Cell) (n : ℕ) : gpow a b (n + 1) p = gapp a b (gpow a b n p) := rfl

theorem gpow_add (a : ℕ) (b : Cell) (m n : ℕ) (p : Cell) :
    gpow a b (m + n) p = gpow a b m (gpow a b n p) := by
  induction m with
  | zero => simp [gpow]
  | succ m ih => rw [Nat.succ_add, gpow_succ, ih, gpow_succ]

theorem gpow_succ' (a : ℕ) (b p : Cell) (n : ℕ) : gpow a b (n + 1) p = gpow a b n (gapp a b p) := by
  rw [gpow_add]; rfl

theorem gpow_injective (a : ℕ) (ha : a < 8) (b : Cell) (n : ℕ) : Function.Injective (gpow a b n) := by
  induction n with
  | zero => intro p q h; simpa [gpow] using h
  | succ n ih => intro p q h; exact ih (gapp_injective a ha b h)

/-- every iterate is again a lattice isometry -/
theorem gpow_affine (a : ℕ) (ha : a < 8) (b : Cell) (n : ℕ) :
    ∃ c < 8, ∃ d : Cell, ∀ p, gpow a b n p = lin c p + d := by
  induction n with
  | zero => exact ⟨0, by norm_num, 0, fun p => by simp [gpow, lin]⟩
  | succ n ih =>
    obtain ⟨c, hc, d, hd⟩ := ih
    refine ⟨mulT a c, mulT_lt a c ha hc, lin a d + b, fun p => ?_⟩
    rw [gpow_succ, hd, gapp_eq, lin_add, lin_mul a c ha hc]
    abel

/-! ## The shapes -/

/-- the X pentomino (plus), centre at the origin -/
def xc (i : ℕ) : Cell :=
  match i with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (-1, 0)
  | 3 => (0, 1)
  | _ => (0, -1)

def Xset : Finset Cell := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- the N pentomino (Friedman's S5): column of 3 then a shifted column of 2 -/
def nb (i : ℕ) : Cell :=
  match i with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 2)
  | _ => (1, 3)

def Nset : Finset Cell := {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)}

/-- a placed copy of N -/
def Ncopy (o : ℕ) (t : Cell) : Finset Cell := Nset.image (fun p => lin o p + t)

theorem mem_Xset (p : Cell) : p ∈ Xset ↔ ∃ i < 5, xc i = p := by
  constructor
  · intro h
    simp only [Xset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact ⟨0, by norm_num, h.symm⟩
    · exact ⟨1, by norm_num, h.symm⟩
    · exact ⟨2, by norm_num, h.symm⟩
    · exact ⟨3, by norm_num, h.symm⟩
    · exact ⟨4, by norm_num, h.symm⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp [Xset, xc]

theorem xc_mem (i : ℕ) : xc i ∈ Xset := by
  unfold xc; split <;> simp [Xset]

theorem xc_inj (i j : ℕ) (hi : i < 5) (hj : j < 5) (h : xc i = xc j) : i = j := by
  interval_cases i <;> interval_cases j <;> simp_all [xc]

theorem mem_Nset (p : Cell) : p ∈ Nset ↔ ∃ i < 5, nb i = p := by
  constructor
  · intro h
    simp only [Nset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact ⟨0, by norm_num, h.symm⟩
    · exact ⟨1, by norm_num, h.symm⟩
    · exact ⟨2, by norm_num, h.symm⟩
    · exact ⟨3, by norm_num, h.symm⟩
    · exact ⟨4, by norm_num, h.symm⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp [Nset, nb]

theorem card_Ncopy (o : ℕ) (ho : o < 8) (t : Cell) : (Ncopy o t).card = 5 := by
  unfold Ncopy
  rw [Finset.card_image_of_injective]
  · rfl
  · intro p q h
    exact lin_injective o ho (add_right_cancel h)

/-! ## Edge-connectivity -/

def adj (p q : Cell) : Prop := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

instance (p q : Cell) : Decidable (adj p q) := by unfold adj; infer_instance

/-- S is non-empty and any two cells of S are joined by a path of edge-adjacent cells of S -/
def EdgeConnected (S : Finset Cell) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) p q

theorem not_connected_of_isolated (S : Finset Cell) (c d : Cell) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    (hiso : ∀ q ∈ S, ¬ adj c q) : ¬ EdgeConnected S := by
  rintro ⟨_, h⟩
  have := h c hc d hd
  rcases this.cases_head with h1 | ⟨c', ⟨_, hc', hadj⟩, _⟩
  · exact hcd h1
  · exact hiso c' hc' hadj

end P4
