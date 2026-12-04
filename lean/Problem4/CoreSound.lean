/-
What a passed `coreA` check means (soundness of the Boolean checker), plus small decided tables.
-/
import Problem4.Bounds

namespace P4

theorem imp_elim {c r : Bool} (h : (!c || r) = true) (hc : c = true) : r = true := by
  subst hc; simpa using h

theorem mem_zr (K : ℕ) (x : ℤ) : x ∈ zr K ↔ -(K : ℤ) ≤ x ∧ x ≤ K := by
  simp only [zr, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
  · intro h; exact ⟨(x + K).toNat, List.mem_range.2 (by omega), by omega⟩

theorem closeB_iff (p q : Cell) : closeB p q = true ↔ CloseP p q := by
  simp [closeB, CloseP]

theorem dnB_add (p q t : Cell) : dnB (p + t) (q + t) = dnB p q := by
  simp [dnB]

theorem adjB_add (p q t : Cell) : adjB (p + t) (q + t) = adjB p q := by
  simp [adjB]

theorem dnB_close (p q : Cell) (h : dnB p q = true) : CloseP p q := by
  simp [dnB] at h
  unfold CloseP
  omega

theorem CloseP_symm (p q : Cell) (h : CloseP p q) : CloseP q p := by
  unfold CloseP at *; omega

theorem adjB_iff (p q : Cell) : adjB p q = true ↔ adj p q := by
  simp [adjB, adj]

theorem dn_table : ∀ o < 8, ∀ i < 5, ∀ j < 5, i ≠ j → dnB (lin o (nb j)) (lin o (nb i)) = true := by
  decide +kernel

theorem nbr_table : ∀ o < 8, ∀ i < 5, ∃ j < 5, adjB (lin o (nb i)) (lin o (nb j)) = true := by
  decide +kernel

theorem xnot_table : ∀ o < 8, ∀ j0 < 5, ∃ i < 5, XL.contains (lin o (nb i) + xc j0) = false := by
  decide +kernel

theorem isGlide_zero (w : Cell) : isGlide 0 w = false := by simp [isGlide]

theorem nb_zero : nb 0 = (0, 0) := rfl

theorem mem_XL (p : Cell) : p ∈ XL ↔ p ∈ Xset := by simp [XL, Xset]

theorem coreAB_sound (a : ℕ) (b : Cell) (h : coreAB a b = true) (i0 : ℕ) (hi0 : i0 < 5) (e : ℕ → ℕ)
    (he0 : e i0 = 0) (hE : ∀ j < 5, e j ≤ ebound a b)
    (hcl : ∀ j < 5, closeB (Rv a b (e j) j) (xc i0) = true)
    (hdn : ∀ i < 5, ∀ j < 5, i < j → dnB (Rv a b (e j) j) (Rv a b (e i) i) = true) :
    leafB a b (e 0) (e 1) (e 2) (e 3) (e 4) = true := by
  have okE_t : ∀ j < 5, okE i0 j (e j) = true := by
    intro j hj; unfold okE
    by_cases hij : i0 = j
    · subst hij; simp [he0]
    · simp [hij]
  have hm : ∀ j < 5, e j ∈ List.range (ebound a b + 1) := fun j hj => List.mem_range.2 (by have := hE j hj; omega)
  unfold coreAB at h
  simp only [List.all_eq_true] at h
  have h0 := h i0 (List.mem_range.2 hi0)
  have h1 := imp_elim (h0 (e 0) (hm 0 (by norm_num)))
    (by simp only [Bool.and_eq_true]; exact ⟨okE_t 0 (by norm_num), hcl 0 (by norm_num)⟩)
  rw [List.all_eq_true] at h1
  have h2 := imp_elim (h1 (e 1) (hm 1 (by norm_num)))
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨okE_t 1 (by norm_num), hcl 1 (by norm_num)⟩, hdn 0 (by norm_num) 1 (by norm_num) (by norm_num)⟩)
  rw [List.all_eq_true] at h2
  have h3 := imp_elim (h2 (e 2) (hm 2 (by norm_num)))
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨⟨okE_t 2 (by norm_num), hcl 2 (by norm_num)⟩, hdn 0 (by norm_num) 2 (by norm_num) (by norm_num)⟩,
          hdn 1 (by norm_num) 2 (by norm_num) (by norm_num)⟩)
  rw [List.all_eq_true] at h3
  have h4 := imp_elim (h3 (e 3) (hm 3 (by norm_num)))
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨okE_t 3 (by norm_num), hcl 3 (by norm_num)⟩, hdn 0 (by norm_num) 3 (by norm_num) (by norm_num)⟩,
          hdn 1 (by norm_num) 3 (by norm_num) (by norm_num)⟩, hdn 2 (by norm_num) 3 (by norm_num) (by norm_num)⟩)
  rw [List.all_eq_true] at h4
  exact imp_elim (h4 (e 4) (hm 4 (by norm_num)))
    (by simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨okE_t 4 (by norm_num), hcl 4 (by norm_num)⟩, hdn 0 (by norm_num) 4 (by norm_num) (by norm_num)⟩,
          hdn 1 (by norm_num) 4 (by norm_num) (by norm_num)⟩, hdn 2 (by norm_num) 4 (by norm_num) (by norm_num)⟩,
          hdn 3 (by norm_num) 4 (by norm_num) (by norm_num)⟩)

theorem coreA_sound (a : ℕ) (h : coreA a = true) (b : Cell) (hb : Box b) : coreAB a b = true := by
  unfold coreA at h
  rw [List.all_eq_true] at h
  have h1 := h b.1 ((mem_zr 8 b.1).2 (by unfold Box at hb; push_cast; omega))
  rw [List.all_eq_true] at h1
  exact h1 b.2 ((mem_zr 8 b.2).2 (by unfold Box at hb; push_cast; omega))

end P4
