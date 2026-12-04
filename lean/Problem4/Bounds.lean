/-
Lemma 2 (bounds) in the form used by the checker: from the closeness of R_j = g^{e_j}(x_j) to x_{i0}
we get b in the box |b| ≤ 8 and e_j ≤ ebound a b, or (glide, all e_j even) a translation configuration.
-/
import Problem4.Closed

namespace P4

def CloseP (p q : Cell) : Prop := -3 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 3 ∧ -3 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 3

def Box (p : Cell) : Prop := -8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8

def Concl (a : ℕ) (b : Cell) (e : ℕ → ℕ) : Prop :=
  (Box b ∧ ∀ j < 5, e j ≤ ebound a b) ∨
  (isGlide a b = true ∧ Box (wv a b) ∧ ∀ j < 5, e j % 2 = 0 ∧ e j / 2 ≤ 10 ∧
      gpow a b (e j) (xc j) = gpow 0 (wv a b) (e j / 2) (xc j))

structure BH (a : ℕ) (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) : Prop where
  hcl : ∀ j < 5, CloseP (gpow a b (e j) (xc j)) (xc i0)
  hpos : ∃ j < 5, 1 ≤ e j
  hper : ∀ j < 5, ∀ n, 1 ≤ n → gpow a b n (xc j) = xc j → e j < n

theorem bound0 (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH 0 b e i0) : Concl 0 b e := by
  left
  obtain ⟨c1, c2, c3, c4, -⟩ := xc_bd i0
  by_cases hb : b = (0, 0)
  · exfalso
    obtain ⟨j, hj, hej⟩ := H.hpos
    have := H.hper j hj 1 le_rfl (by rw [gpow0, hb]; simp)
    omega
  · have hb' : b.1 ≠ 0 ∨ b.2 ≠ 0 := by
      by_contra h; push Not at h; exact hb (Prod.ext h.1 h.2)
    have key : ∀ j < 5, (1 ≤ e j → -5 ≤ b.1 ∧ b.1 ≤ 5 ∧ -5 ≤ b.2 ∧ b.2 ≤ 5) ∧ e j ≤ 10 := by
      intro j hj
      have h := H.hcl j hj
      rw [gpow0] at h
      dsimp only [CloseP] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
      have n1 := nlb (e j) b.1 5 (by omega) (by omega)
      have n2 := nlb (e j) b.2 5 (by omega) (by omega)
      refine ⟨fun he => ⟨(n1.1 he).1, (n1.1 he).2, (n2.1 he).1, (n2.1 he).2⟩, ?_⟩
      rcases hb' with hb' | hb'
      · have := n1.2 hb'; omega
      · have := n2.2 hb'; omega
    obtain ⟨j, hj, hej⟩ := H.hpos
    obtain ⟨k1, k2, k3, k4⟩ := (key j hj).1 hej
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun j hj => ?_⟩
    have : ebound 0 b = 10 := by simp [ebound, hb]
    rw [this]; exact (key j hj).2

/-- rotations: finite order n0, closed forms for 1 ≤ e < n0 bound b -/
theorem bound_rot (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3) (b : Cell) (e : ℕ → ℕ) (i0 : ℕ)
    (H : BH a b e i0) : Concl a b e := by
  left
  obtain ⟨c1, c2, c3, c4, -⟩ := xc_bd i0
  have hlt : ∀ j < 5, e j ≤ ebound a b := by
    intro j hj
    rcases ha with rfl | rfl | rfl
    · have := H.hper j hj 4 (by norm_num) (gpow1_4 b _); simp [ebound]; omega
    · have := H.hper j hj 2 (by norm_num) (gpow2_2 b _); simp [ebound]; omega
    · have := H.hper j hj 4 (by norm_num) (gpow3_4 b _); simp [ebound]; omega
  refine ⟨?_, hlt⟩
  obtain ⟨j, hj, hej⟩ := H.hpos
  have h := H.hcl j hj
  have hl := hlt j hj
  obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
  obtain ⟨n, hn⟩ : ∃ n, e j = n := ⟨_, rfl⟩
  rw [hn] at h hej hl
  unfold Box
  rcases ha with rfl | rfl | rfl
  · have hl' : n ≤ 3 := by simpa [ebound] using hl
    interval_cases n <;> simp [CloseP, gpow, gapp, lin] at h <;> omega
  · have hl' : n ≤ 1 := by simpa [ebound] using hl
    interval_cases n <;> simp [CloseP, gpow, gapp, lin] at h <;> omega
  · have hl' : n ≤ 3 := by simpa [ebound] using hl
    interval_cases n <;> simp [CloseP, gpow, gapp, lin] at h <;> omega

theorem bound4 (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH 4 b e i0) : Concl 4 b e := by
  obtain ⟨c1, c2, c3, c4, -⟩ := xc_bd i0
  have hw : wv 4 b = (0, b.2 + b.2) := by simp [wv, lin]
  by_cases hb2 : b.2 = 0
  · -- pure reflection, order 2
    left
    have hwz : wv 4 b = (0, 0) := by rw [hw, hb2]; simp
    have he : ebound 4 b = 1 := by simp [ebound, hwz]
    have hlt : ∀ j < 5, e j ≤ 1 := by
      intro j hj
      have := H.hper j hj 2 (by norm_num) (by rw [gpow4]; simp [hb2])
      omega
    rw [he]; refine ⟨?_, hlt⟩
    obtain ⟨j, hj, hej⟩ := H.hpos
    have h := H.hcl j hj
    have h1 : e j = 1 := by have := hlt j hj; omega
    rw [h1, gpow4] at h
    obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
    simp [CloseP] at h
    unfold Box; omega
  · have hg : isGlide 4 b = true := by
      simp [isGlide, hw]; omega
    have hwz : wv 4 b ≠ (0, 0) := by rw [hw]; simp; omega
    have he : ebound 4 b = 10 := by simp [ebound, hwz]
    -- per cell
    have key : ∀ j < 5, e j ≤ 5 ∧ (1 ≤ e j → -5 ≤ b.2 ∧ b.2 ≤ 5) ∧
        (e j % 2 = 1 → -5 ≤ b.1 ∧ b.1 ≤ 5) := by
      intro j hj
      have h := H.hcl j hj
      rw [gpow4] at h
      obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
      dsimp only [CloseP] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have n2 := nlb (e j) b.2 5 (by omega) (by omega)
      refine ⟨by have := n2.2 hb2; omega, n2.1, fun hodd => ?_⟩
      have : e j % 2 ≠ 0 := by omega
      simp only [this, if_false] at h1 h2
      omega
    by_cases hodd : ∃ j < 5, e j % 2 = 1
    · left
      obtain ⟨j, hj, hj1⟩ := hodd
      obtain ⟨k1, k2⟩ := (key j hj).2.2 hj1
      obtain ⟨k3, k4⟩ := (key j hj).2.1 (by omega)
      rw [he]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, fun j hj => by have := (key j hj).1; omega⟩
    · right
      push Not at hodd
      have hev : ∀ j < 5, e j % 2 = 0 := fun j hj => by have := hodd j hj; omega
      refine ⟨hg, ?_, fun j hj => ⟨hev j hj, by have := (key j hj).1; omega, ?_⟩⟩
      · obtain ⟨j, hj, hej⟩ := H.hpos
        have h := H.hcl j hj
        rw [gpow4] at h
        obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have hE : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) := by have := hev j hj; omega
        have hm : ((e j : ℕ) : ℤ) * b.2 = ((e j / 2 : ℕ) : ℤ) * (b.2 + b.2) := by rw [hE]; ring
        have n2 := nlb (e j / 2) (b.2 + b.2) 5 (by omega) (by omega)
        have := n2.1 (by have := hev j hj; omega)
        rw [hw]; unfold Box; simp only; omega
      · have hE : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) := by have := hev j hj; omega
        rw [gpow4, gpow0, hw, if_pos (hev j hj), hE]
        ext <;> simp <;> ring

theorem bound5 (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH 5 b e i0) : Concl 5 b e := by
  obtain ⟨c1, c2, c3, c4, -⟩ := xc_bd i0
  have hw : wv 5 b = (b.1 + b.1, 0) := by simp [wv, lin]
  by_cases hb1 : b.1 = 0
  · left
    have hwz : wv 5 b = (0, 0) := by rw [hw, hb1]; simp
    have he : ebound 5 b = 1 := by simp [ebound, hwz]
    have hlt : ∀ j < 5, e j ≤ 1 := by
      intro j hj
      have := H.hper j hj 2 (by norm_num) (by rw [gpow5]; simp [hb1])
      omega
    rw [he]; refine ⟨?_, hlt⟩
    obtain ⟨j, hj, hej⟩ := H.hpos
    have h := H.hcl j hj
    have h1 : e j = 1 := by have := hlt j hj; omega
    rw [h1, gpow5] at h
    obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
    simp [CloseP] at h
    unfold Box; omega
  · have hg : isGlide 5 b = true := by
      simp [isGlide, hw]; omega
    have hwz : wv 5 b ≠ (0, 0) := by rw [hw]; simp; omega
    have he : ebound 5 b = 10 := by simp [ebound, hwz]
    have key : ∀ j < 5, e j ≤ 5 ∧ (1 ≤ e j → -5 ≤ b.1 ∧ b.1 ≤ 5) ∧
        (e j % 2 = 1 → -5 ≤ b.2 ∧ b.2 ≤ 5) := by
      intro j hj
      have h := H.hcl j hj
      rw [gpow5] at h
      obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
      dsimp only [CloseP] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have n1 := nlb (e j) b.1 5 (by omega) (by omega)
      refine ⟨by have := n1.2 hb1; omega, n1.1, fun hodd => ?_⟩
      have : e j % 2 ≠ 0 := by omega
      simp only [this, if_false] at h3 h4
      omega
    by_cases hodd : ∃ j < 5, e j % 2 = 1
    · left
      obtain ⟨j, hj, hj1⟩ := hodd
      obtain ⟨k1, k2⟩ := (key j hj).2.2 hj1
      obtain ⟨k3, k4⟩ := (key j hj).2.1 (by omega)
      rw [he]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, fun j hj => by have := (key j hj).1; omega⟩
    · right
      push Not at hodd
      have hev : ∀ j < 5, e j % 2 = 0 := fun j hj => by have := hodd j hj; omega
      refine ⟨hg, ?_, fun j hj => ⟨hev j hj, by have := (key j hj).1; omega, ?_⟩⟩
      · obtain ⟨j, hj, hej⟩ := H.hpos
        have h := H.hcl j hj
        rw [gpow5] at h
        obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have hE : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) := by have := hev j hj; omega
        have hm : ((e j : ℕ) : ℤ) * b.1 = ((e j / 2 : ℕ) : ℤ) * (b.1 + b.1) := by rw [hE]; ring
        have n1 := nlb (e j / 2) (b.1 + b.1) 5 (by omega) (by omega)
        have := n1.1 (by have := hev j hj; omega)
        rw [hw]; unfold Box; simp only; omega
      · have hE : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) := by have := hev j hj; omega
        rw [gpow5, gpow0, hw, if_pos (hev j hj), hE]
        ext <;> simp <;> ring

theorem bound6 (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH 6 b e i0) : Concl 6 b e := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := xc_bd i0
  have hw : wv 6 b = (b.1 + b.2, b.2 + b.1) := by simp [wv, lin]
  by_cases hs : b.1 + b.2 = 0
  · left
    have hwz : wv 6 b = (0, 0) := by rw [hw]; ext <;> simp <;> omega
    have he : ebound 6 b = 1 := by simp [ebound, hwz]
    have hlt : ∀ j < 5, e j ≤ 1 := by
      intro j hj
      have := H.hper j hj 2 (by norm_num) (by rw [gpow6]; ext <;> simp <;> omega)
      omega
    rw [he]; refine ⟨?_, hlt⟩
    obtain ⟨j, hj, hej⟩ := H.hpos
    have h := H.hcl j hj
    have h1 : e j = 1 := by have := hlt j hj; omega
    rw [h1, gpow6] at h
    obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
    simp [CloseP] at h
    unfold Box; omega
  · have hg : isGlide 6 b = true := by
      simp [isGlide, hw]; omega
    have hwz : wv 6 b ≠ (0, 0) := by rw [hw]; simp; omega
    have he : ebound 6 b = 10 := by simp [ebound, hwz]
    have key : ∀ j < 5, e j ≤ 10 ∧ (e j % 2 = 0 → 1 ≤ e j → -5 ≤ b.1 + b.2 ∧ b.1 + b.2 ≤ 5) ∧
        (e j % 2 = 1 → -8 ≤ b.1 ∧ b.1 ≤ 8 ∧ -8 ≤ b.2 ∧ b.2 ≤ 8) := by
      intro j hj
      have h := H.hcl j hj
      rw [gpow6] at h
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := xc_bd j
      rcases Nat.mod_two_eq_zero_or_one (e j) with hp | hp
      · rw [if_pos hp] at h
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have n1 := nlb (e j / 2) (b.1 + b.2) 5 (by omega) (by omega)
        refine ⟨by have := n1.2 hs; omega, fun _ he1 => n1.1 (by omega), fun h => by omega⟩
      · rw [if_neg (by omega)] at h
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have hE : ((e j : ℕ) : ℤ) * (b.1 + b.2) = (b.1 + b.2) + 2 * (((e j / 2 : ℕ) : ℤ) * (b.1 + b.2)) := by
          have : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) + 1 := by omega
          rw [this]; ring
        have n1 := nlb (e j) (b.1 + b.2) 8 (by omega) (by omega)
        refine ⟨by have := n1.2 hs; omega, fun h => by omega, fun _ => ?_⟩
        have := n1.1 (by omega)
        omega
    by_cases hodd : ∃ j < 5, e j % 2 = 1
    · left
      obtain ⟨j, hj, hj1⟩ := hodd
      obtain ⟨k1, k2, k3, k4⟩ := (key j hj).2.2 hj1
      rw [he]
      exact ⟨⟨k1, k2, k3, k4⟩, fun j hj => (key j hj).1⟩
    · right
      push Not at hodd
      have hev : ∀ j < 5, e j % 2 = 0 := fun j hj => by have := hodd j hj; omega
      refine ⟨hg, ?_, fun j hj => ⟨hev j hj, by have := (key j hj).1; omega, ?_⟩⟩
      · obtain ⟨j, hj, hej⟩ := H.hpos
        obtain ⟨k1, k2⟩ := (key j hj).2.1 (hev j hj) hej
        rw [hw]; unfold Box; simp only; omega
      · rw [gpow6, gpow0, hw, if_pos (hev j hj)]
        ext <;> dsimp only <;> ring

theorem bound7 (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH 7 b e i0) : Concl 7 b e := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := xc_bd i0
  have hw : wv 7 b = (b.1 - b.2, b.2 - b.1) := by simp [wv, lin]; constructor <;> ring
  by_cases hs : b.1 - b.2 = 0
  · left
    have hwz : wv 7 b = (0, 0) := by rw [hw]; ext <;> simp <;> omega
    have he : ebound 7 b = 1 := by simp [ebound, hwz]
    have hlt : ∀ j < 5, e j ≤ 1 := by
      intro j hj
      have := H.hper j hj 2 (by norm_num) (by rw [gpow7]; ext <;> simp <;> omega)
      omega
    rw [he]; refine ⟨?_, hlt⟩
    obtain ⟨j, hj, hej⟩ := H.hpos
    have h := H.hcl j hj
    have h1 : e j = 1 := by have := hlt j hj; omega
    rw [h1, gpow7] at h
    obtain ⟨x1, x2, x3, x4, -⟩ := xc_bd j
    simp [CloseP] at h
    unfold Box; omega
  · have hg : isGlide 7 b = true := by
      simp [isGlide, hw]; omega
    have hwz : wv 7 b ≠ (0, 0) := by rw [hw]; simp; omega
    have he : ebound 7 b = 10 := by simp [ebound, hwz]
    have key : ∀ j < 5, e j ≤ 10 ∧ (e j % 2 = 0 → 1 ≤ e j → -5 ≤ b.1 - b.2 ∧ b.1 - b.2 ≤ 5) ∧
        (e j % 2 = 1 → -8 ≤ b.1 ∧ b.1 ≤ 8 ∧ -8 ≤ b.2 ∧ b.2 ≤ 8) := by
      intro j hj
      have h := H.hcl j hj
      rw [gpow7] at h
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := xc_bd j
      rcases Nat.mod_two_eq_zero_or_one (e j) with hp | hp
      · rw [if_pos hp] at h
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have n1 := nlb (e j / 2) (b.1 - b.2) 5 (by omega) (by omega)
        refine ⟨by have := n1.2 hs; omega, fun _ he1 => n1.1 (by omega), fun h => by omega⟩
      · rw [if_neg (by omega)] at h
        dsimp only [CloseP] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        have hE : ((e j : ℕ) : ℤ) * (b.1 - b.2) = (b.1 - b.2) + 2 * (((e j / 2 : ℕ) : ℤ) * (b.1 - b.2)) := by
          have : ((e j : ℕ) : ℤ) = 2 * ((e j / 2 : ℕ) : ℤ) + 1 := by omega
          rw [this]; ring
        have n1 := nlb (e j) (b.1 - b.2) 8 (by omega) (by omega)
        refine ⟨by have := n1.2 hs; omega, fun h => by omega, fun _ => ?_⟩
        have := n1.1 (by omega)
        omega
    by_cases hodd : ∃ j < 5, e j % 2 = 1
    · left
      obtain ⟨j, hj, hj1⟩ := hodd
      obtain ⟨k1, k2, k3, k4⟩ := (key j hj).2.2 hj1
      rw [he]
      exact ⟨⟨k1, k2, k3, k4⟩, fun j hj => (key j hj).1⟩
    · right
      push Not at hodd
      have hev : ∀ j < 5, e j % 2 = 0 := fun j hj => by have := hodd j hj; omega
      refine ⟨hg, ?_, fun j hj => ⟨hev j hj, by have := (key j hj).1; omega, ?_⟩⟩
      · obtain ⟨j, hj, hej⟩ := H.hpos
        obtain ⟨k1, k2⟩ := (key j hj).2.1 (hev j hj) hej
        rw [hw]; unfold Box; simp only; omega
      · rw [gpow7, gpow0, hw, if_pos (hev j hj)]
        ext <;> simp <;> ring

theorem bound_all (a : ℕ) (ha : a < 8) (b : Cell) (e : ℕ → ℕ) (i0 : ℕ) (H : BH a b e i0) : Concl a b e := by
  interval_cases a
  · exact bound0 b e i0 H
  · exact bound_rot 1 (by norm_num) b e i0 H
  · exact bound_rot 2 (by norm_num) b e i0 H
  · exact bound_rot 3 (by norm_num) b e i0 H
  · exact bound4 b e i0 H
  · exact bound5 b e i0 H
  · exact bound6 b e i0 H
  · exact bound7 b e i0 H

end P4
