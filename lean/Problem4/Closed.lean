/-
Closed forms of the iterates g^n for each linear part, and the nonlinear helper.
-/
import Problem4.Check

namespace P4

theorem gpow0 (b p : Cell) (n : ℕ) : gpow 0 b n p = (p.1 + n * b.1, p.2 + n * b.2) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih => rw [gpow_succ, ih]; simp [gapp, lin]; constructor <;> ring

theorem gpow1_4 (b p : Cell) : gpow 1 b 4 p = p := by
  ext <;> simp [gpow, gapp, lin] <;> ring

theorem gpow3_4 (b p : Cell) : gpow 3 b 4 p = p := by
  ext <;> simp [gpow, gapp, lin] <;> ring

theorem gpow2_2 (b p : Cell) : gpow 2 b 2 p = p := by
  simp [gpow, gapp, lin]

theorem gpow4 (b p : Cell) (n : ℕ) :
    gpow 4 b n p = (if n % 2 = 0 then p.1 else -p.1 + b.1, p.2 + n * b.2) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [gpow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp [gapp, lin, h, h']; ring
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [gapp, lin, h, h']; ring

theorem gpow5 (b p : Cell) (n : ℕ) :
    gpow 5 b n p = (p.1 + n * b.1, if n % 2 = 0 then p.2 else -p.2 + b.2) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [gpow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp [gapp, lin, h, h']; ring
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [gapp, lin, h, h']; ring

theorem gpow6 (b p : Cell) (n : ℕ) :
    gpow 6 b n p = if n % 2 = 0 then (p.1 + (n / 2 : ℕ) * (b.1 + b.2), p.2 + (n / 2 : ℕ) * (b.1 + b.2))
      else (p.2 + b.1 + (n / 2 : ℕ) * (b.1 + b.2), p.1 + b.2 + (n / 2 : ℕ) * (b.1 + b.2)) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [gpow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp [gapp, lin, h, h', h2]; constructor <;> ring
    · have h' : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp [gapp, lin, h, h', h2]; constructor <;> ring

theorem gpow7 (b p : Cell) (n : ℕ) :
    gpow 7 b n p = if n % 2 = 0 then (p.1 + (n / 2 : ℕ) * (b.1 - b.2), p.2 - (n / 2 : ℕ) * (b.1 - b.2))
      else (-p.2 + b.1 + (n / 2 : ℕ) * (b.1 - b.2), -p.1 + b.2 - (n / 2 : ℕ) * (b.1 - b.2)) := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [gpow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      simp [gapp, lin, h, h', h2]; constructor <;> ring
    · have h' : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp [gapp, lin, h, h', h2]; constructor <;> ring

/-- |e z| ≤ K with e ≥ 1 bounds z; with z ≠ 0 it bounds e -/
theorem nlb (e : ℕ) (z K : ℤ) (h1 : -K ≤ (e : ℤ) * z) (h2 : (e : ℤ) * z ≤ K) :
    (1 ≤ e → -K ≤ z ∧ z ≤ K) ∧ (z ≠ 0 → (e : ℤ) ≤ K) := by
  have he : (0 : ℤ) ≤ e := by positivity
  refine ⟨fun h => ?_, fun hz => ?_⟩
  · have he1 : (1 : ℤ) ≤ e := by exact_mod_cast h
    rcases le_or_gt 0 z with hz | hz
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · rcases lt_or_gt_of_ne hz with hz | hz
    · nlinarith
    · nlinarith

theorem xc_bd (i : ℕ) : -1 ≤ (xc i).1 ∧ (xc i).1 ≤ 1 ∧ -1 ≤ (xc i).2 ∧ (xc i).2 ≤ 1 ∧
    -1 ≤ (xc i).1 + (xc i).2 ∧ (xc i).1 + (xc i).2 ≤ 1 ∧ -1 ≤ (xc i).1 - (xc i).2 ∧ (xc i).1 - (xc i).2 ≤ 1 := by
  unfold xc; split <;> simp

end P4
