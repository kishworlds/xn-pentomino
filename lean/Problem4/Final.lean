/-
Friedman, Math Magic, November 2006, Problem 1, the open pair (X5, S5 = N pentomino), with reflections allowed:

  there is no edge-connected finite S such that one copy of X and one copy of S tile the same shape
  as one copy of N and one copy of S.

Copies are images under lattice isometries p ↦ lin a p + b (a < 8: the 4 rotations and 4 reflections).
-/
import Problem4.Main
import Problem4.Kernel

namespace P4

/-- a lattice isometry of Z²: p ↦ lin a p + b -/
structure LIso where
  a : ℕ
  ha : a < 8
  b : Cell

def LIso.app (h : LIso) (p : Cell) : Cell := lin h.a p + h.b

theorem adj_lin (c : ℕ) (hc : c < 8) (d p q : Cell) : adj (lin c p + d) (lin c q + d) ↔ adj p q := by
  rw [← adjB_iff, ← adjB_iff, adjB_add, adjB_iff, adjB_iff]
  unfold adj
  interval_cases c <;> simp [lin] <;> omega

theorem EdgeConnected.image_lin (S : Finset Cell) (hS : EdgeConnected S) (c : ℕ) (hc : c < 8) (d : Cell) :
    EdgeConnected (S.image (fun p => lin c p + d)) := by
  obtain ⟨⟨p0, hp0⟩, h⟩ := hS
  refine ⟨⟨_, Finset.mem_image_of_mem _ hp0⟩, ?_⟩
  intro p' hp' q' hq'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
  have key : ∀ u v, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) u v →
      Relation.ReflTransGen (fun u v => u ∈ S.image (fun p => lin c p + d) ∧
        v ∈ S.image (fun p => lin c p + d) ∧ adj u v) (lin c u + d) (lin c v + d) := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      obtain ⟨hu, hv, h'⟩ := hst
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv, (adj_lin c hc d _ _).2 h'⟩
  exact key p q (h p hp q hq)

theorem iso_comp (a1 a2 : ℕ) (h1 : a1 < 8) (h2 : a2 < 8) (b1 b2 p : Cell) :
    lin (invT a1) (lin a2 p + b2 - b1) = lin (mulT (invT a1) a2) p + lin (invT a1) (b2 - b1) := by
  rw [add_sub_assoc, lin_add, lin_mul _ _ (invT_lt a1 h1) h2]

/-- the normalised form, with the finite check discharged by the kernel -/
theorem no_solution_normalized (a : ℕ) (b : Cell) (o : ℕ) (t : Cell) (T : Finset Cell)
    (S : Sol a b o t T) : ¬ EdgeConnected (T \ Xset) :=
  main_normalized coreA_all a b o t T S

/-- **Main theorem.** For every finite edge-connected S and all lattice isometries h1 … h4,
    h1(X) ⊔ h2(S) ≠ h3(N) ⊔ h4(S) (as disjoint unions). -/
theorem no_solution (S : Finset Cell) (hS : EdgeConnected S) (h1 h2 h3 h4 : LIso) :
    ¬ (Disjoint (Xset.image h1.app) (S.image h2.app) ∧ Disjoint (Nset.image h3.app) (S.image h4.app) ∧
       Xset.image h1.app ∪ S.image h2.app = Nset.image h3.app ∪ S.image h4.app) := by
  classical
  rintro ⟨hd1, hd2, heq⟩
  have hi1 := invT_lt _ h1.ha
  obtain ⟨φ, hφ⟩ : ∃ φ : Cell → Cell, ∀ q, φ q = lin (invT h1.a) (q - h1.b) := ⟨_, fun q => rfl⟩
  have hφinj : Function.Injective φ := by
    intro p q h
    rw [hφ, hφ] at h
    have := lin_injective _ hi1 h
    simpa using this
  have hc1 : φ ∘ h1.app = id := by
    funext p; simp only [Function.comp, hφ, LIso.app, add_sub_cancel_right, lin_inv _ h1.ha, id]
  have hcomp : ∀ h : LIso, φ ∘ h.app =
      fun p => lin (mulT (invT h1.a) h.a) p + lin (invT h1.a) (h.b - h1.b) := by
    intro h; funext p; simp only [Function.comp, hφ, LIso.app]; exact iso_comp _ _ h1.ha h.ha _ _ p
  have e1 : (Xset.image h1.app).image φ = Xset := by rw [Finset.image_image, hc1, Finset.image_id]
  have eS : ∀ h : LIso, (S.image h.app).image φ =
      S.image (fun p => lin (mulT (invT h1.a) h.a) p + lin (invT h1.a) (h.b - h1.b)) := by
    intro h; rw [Finset.image_image, hcomp]
  have e3 : (Nset.image h3.app).image φ = Ncopy (mulT (invT h1.a) h3.a) (lin (invT h1.a) (h3.b - h1.b)) := by
    rw [Finset.image_image, hcomp]; rfl
  -- names
  set c2 := mulT (invT h1.a) h2.a with hc2
  set d2 := lin (invT h1.a) (h2.b - h1.b) with hd2'
  set c4 := mulT (invT h1.a) h4.a with hc4
  set d4 := lin (invT h1.a) (h4.b - h1.b) with hd4'
  set o := mulT (invT h1.a) h3.a with ho
  set t := lin (invT h1.a) (h3.b - h1.b) with ht
  have hc2l : c2 < 8 := mulT_lt _ _ hi1 h2.ha
  have hc4l : c4 < 8 := mulT_lt _ _ hi1 h4.ha
  have hol : o < 8 := mulT_lt _ _ hi1 h3.ha
  set S1 := S.image (fun p => lin c2 p + d2) with hS1
  set S2 := S.image (fun p => lin c4 p + d4) with hS2
  have hd1' : Disjoint Xset S1 := by
    rw [← e1, hS1, ← eS]; exact (Finset.disjoint_image hφinj).2 hd1
  have hd2'' : Disjoint (Ncopy o t) S2 := by
    rw [← e3, hS2, ← eS]; exact (Finset.disjoint_image hφinj).2 hd2
  have heq' : Xset ∪ S1 = Ncopy o t ∪ S2 := by
    have := congrArg (Finset.image φ) heq
    rw [Finset.image_union, Finset.image_union, e1, e3, eS, eS] at this
    exact this
  -- the isometry g with g ∘ ψ4 = ψ2
  set ag := mulT c2 (invT c4) with hag
  have hagl : ag < 8 := mulT_lt _ _ hc2l (invT_lt _ hc4l)
  set bg := d2 - lin ag d4 with hbg
  have hgψ : ∀ p, gapp ag bg (lin c4 p + d4) = lin c2 p + d2 := by
    intro p
    rw [gapp_eq, lin_add, hbg, ← lin_mul _ _ hc2l (invT_lt _ hc4l), lin_inv _ hc4l]
    abel
  set T := Xset ∪ S1 with hT
  have hTX : T \ Xset = S1 := Finset.union_sdiff_cancel_left hd1'
  have hTN : T \ Ncopy o t = S2 := by rw [heq']; exact Finset.union_sdiff_cancel_left hd2''
  have Sol' : Sol ag bg o t T := by
    refine ⟨hagl, hol, Finset.subset_union_left, ?_, ?_⟩
    · rw [heq']; exact Finset.subset_union_left
    · rw [hTN, hTX, hS2, Finset.image_image, hS1]
      congr 1; funext p; exact hgψ p
  apply no_solution_normalized ag bg o t T Sol'
  rw [hTX, hS1]
  exact EdgeConnected.image_lin S hS c2 hc2l d2

/-! ## Non-vacuity: Plover's disconnected solution satisfies the tiling equation -/

/-- the 3-cell disconnected S from Corey Plover's picture (1 cell + 2 cells) -/
def Splover : Finset Cell := {(-1, -2), (-1, -1), (1, -1)}
def isoId : LIso := ⟨0, by norm_num, (0, 0)⟩
def isoN : LIso := ⟨2, by norm_num, (0, 1)⟩
def isoS : LIso := ⟨4, by norm_num, (0, 1)⟩

/-- with this S the equation of `no_solution` holds, so the theorem is not vacuous and
    the connectivity hypothesis is what rules it out -/
theorem plover_equation :
    Disjoint (Xset.image isoId.app) (Splover.image isoId.app) ∧
    Disjoint (Nset.image isoN.app) (Splover.image isoS.app) ∧
    Xset.image isoId.app ∪ Splover.image isoId.app = Nset.image isoN.app ∪ Splover.image isoS.app := by
  decide +kernel

theorem plover_not_connected : ¬ EdgeConnected Splover :=
  not_connected_of_isolated Splover (1, -1) (-1, -1) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel)

end P4

#print axioms P4.no_solution
#print axioms P4.no_solution_normalized
#print axioms P4.main_normalized
#print axioms P4.coreA_all
#print axioms P4.plover_equation
#print axioms P4.plover_not_connected
