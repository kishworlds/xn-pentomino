/-
Lemma 1 (chains), Lemma 3 (shared orbit), Lemma 4 (no finite orbit for glides) and the main theorem.
-/
import Problem4.CoreSound

namespace P4

/-- a normalised solution: X fixed, N placed by (o, t), g = (a, b) maps T \ N' onto T \ X -/
structure Sol (a : ℕ) (b : Cell) (o : ℕ) (t : Cell) (T : Finset Cell) : Prop where
  ha : a < 8
  ho : o < 8
  hX : Xset ⊆ T
  hN : Ncopy o t ⊆ T
  hg : (T \ Ncopy o t).image (gapp a b) = T \ Xset

section
variable {a : ℕ} {b : Cell} {o : ℕ} {t : Cell} {T : Finset Cell}

theorem Sol.fwd (S : Sol a b o t T) {p : Cell} (hp : p ∈ T) (hpN : p ∉ Ncopy o t) :
    gapp a b p ∈ T ∧ gapp a b p ∉ Xset := by
  have : gapp a b p ∈ T \ Xset := by
    rw [← S.hg]; exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hp, hpN⟩)
  exact Finset.mem_sdiff.1 this

theorem Sol.bwd (S : Sol a b o t T) {q : Cell} (hq : q ∈ T) (hqX : q ∉ Xset) :
    ∃ p ∈ T, p ∉ Ncopy o t ∧ gapp a b p = q := by
  have : q ∈ (T \ Ncopy o t).image (gapp a b) := by rw [S.hg]; exact Finset.mem_sdiff.2 ⟨hq, hqX⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 this
  exact ⟨p, (Finset.mem_sdiff.1 hp).1, (Finset.mem_sdiff.1 hp).2, rfl⟩

end

theorem exists_period (a : ℕ) (ha : a < 8) (b : Cell) (T : Finset Cell) (p : Cell)
    (h : ∀ n, gpow a b n p ∈ T) : ∃ n, 1 ≤ n ∧ gpow a b n p = p := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨gpow a b n p, h n⟩ : {x // x ∈ T}))
  simp only [Subtype.mk.injEq] at heq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have e1 : gpow a b j p = gpow a b i (gpow a b (j - i) p) := by
      rw [← gpow_add]; congr 1; omega
    rw [e1] at heq
    exact (gpow_injective a ha b i heq).symm
  · refine ⟨i - j, by omega, ?_⟩
    have e1 : gpow a b i p = gpow a b j (gpow a b (i - j) p) := by
      rw [← gpow_add]; congr 1; omega
    rw [e1] at heq
    exact gpow_injective a ha b j heq

/-- Lemma 1 (chains): the forward orbit of a cell of X stays in T until it first meets N' -/
theorem Sol.chain {a : ℕ} {b : Cell} {o : ℕ} {t : Cell} {T : Finset Cell} (S : Sol a b o t T)
    (x : Cell) (hx : x ∈ Xset) :
    ∃ k, gpow a b k x ∈ Ncopy o t ∧ (∀ j ≤ k, gpow a b j x ∈ T) ∧ (∀ j < k, gpow a b j x ∉ Ncopy o t) ∧
      (∀ j, 1 ≤ j → j ≤ k → gpow a b j x ∉ Xset) := by
  classical
  have hex : ∃ n, gpow a b n x ∈ Ncopy o t := by
    by_contra hne
    push Not at hne
    have hT : ∀ n, gpow a b n x ∈ T := by
      intro n
      induction n with
      | zero => exact S.hX hx
      | succ n ih => rw [gpow_succ]; exact (S.fwd ih (hne n)).1
    obtain ⟨n, hn1, hn⟩ := exists_period a S.ha b T x hT
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := (S.fwd (hT m) (hne m)).2
    rw [← gpow_succ, hn] at h2
    exact h2 hx
  have hT : ∀ j ≤ Nat.find hex, gpow a b j x ∈ T := by
    intro j hj
    induction j with
    | zero => exact S.hX hx
    | succ j ih =>
      rw [gpow_succ]
      exact (S.fwd (ih (by omega)) (Nat.find_min hex (by omega))).1
  refine ⟨Nat.find hex, Nat.find_spec hex, hT, fun j hj => Nat.find_min hex hj, ?_⟩
  intro j hj1 hjk
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [gpow_succ]
  exact (S.fwd (hT m (by omega)) (Nat.find_min hex (by omega))).2

/-- glide reflections have no periodic point -/
theorem glide_aperiodic (a : ℕ) (b : Cell) (hg : isGlide a b = true) (n : ℕ) (hn : 1 ≤ n) (p : Cell) :
    gpow a b n p ≠ p := by
  simp only [isGlide, decide_eq_true_eq] at hg
  obtain ⟨h4, h8, hw⟩ := hg
  intro hp
  have e1 := congrArg Prod.fst hp
  have e2 := congrArg Prod.snd hp
  interval_cases a
  · rw [gpow4] at e2; dsimp only at e2
    have h : ((n : ℕ) : ℤ) * b.2 = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact hw (by simp [wv, lin, h])
  · rw [gpow5] at e1; dsimp only at e1
    have h : ((n : ℕ) : ℤ) * b.1 = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact hw (by simp [wv, lin, h])
  · rw [gpow6] at e1 e2
    split_ifs at e1 e2 with hpar
    · dsimp only at e1
      have h : ((n / 2 : ℕ) : ℤ) * (b.1 + b.2) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact hw (by ext <;> simp [wv, lin] <;> linarith)
    · dsimp only at e1 e2
      obtain ⟨f, hf⟩ : ∃ f, n / 2 = f := ⟨_, rfl⟩
      rw [hf] at e1 e2
      have h : ((2 * f + 1 : ℕ) : ℤ) * (b.1 + b.2) = 0 := by push_cast; linarith
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact hw (by ext <;> simp [wv, lin] <;> linarith)
  · rw [gpow7] at e1 e2
    split_ifs at e1 e2 with hpar
    · dsimp only at e1
      have h : ((n / 2 : ℕ) : ℤ) * (b.1 - b.2) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact hw (by ext <;> simp [wv, lin] <;> linarith)
    · dsimp only at e1 e2
      obtain ⟨f, hf⟩ : ∃ f, n / 2 = f := ⟨_, rfl⟩
      rw [hf] at e1 e2
      have h : ((2 * f + 1 : ℕ) : ℤ) * (b.1 - b.2) = 0 := by push_cast; linarith
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact hw (by ext <;> simp [wv, lin] <;> linarith)

theorem memL (R : ℕ → Cell) (p : Cell) : p ∈ [R 0, R 1, R 2, R 3, R 4] ↔ ∃ j < 5, R j = p := by
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> exact ⟨_, by norm_num, h.symm⟩
  · rintro ⟨j, hj, rfl⟩
    interval_cases j <;> simp

theorem lin_nb0_add (o : ℕ) (t : Cell) : lin o (nb 0) + t = t := by
  ext <;> unfold lin nb <;> split <;> simp

theorem leaf_facts (R : ℕ → Cell) (o' : ℕ) (ho : o' < 8) (t' : Cell)
    (RA : ∀ i < 5, ∃ i' < 5, R i = lin o' (nb i') + t')
    (RB : ∀ i' < 5, ∃ j < 5, R j = lin o' (nb i') + t') :
    noIso [R 0, R 1, R 2, R 3, R 4] = true ∧ testN [R 0, R 1, R 2, R 3, R 4] = true := by
  constructor
  · unfold noIso
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := (memL R p).1 hp
    obtain ⟨i', hi', hRi⟩ := RA i hi
    obtain ⟨j', hj', hadj⟩ := nbr_table o' ho i' hi'
    obtain ⟨j, hj, hRj⟩ := RB j' hj'
    rw [List.any_eq_true]
    exact ⟨R j, (memL R _).2 ⟨j, hj, rfl⟩, by rw [hRi, hRj, adjB_add]; exact hadj⟩
  · unfold testN
    rw [List.any_eq_true]
    obtain ⟨j0, hj0, hRj0⟩ := RB 0 (by norm_num)
    refine ⟨R j0, (memL R _).2 ⟨j0, hj0, rfl⟩, ?_⟩
    rw [List.any_eq_true]
    refine ⟨o', List.mem_range.2 ho, ?_⟩
    rw [List.all_eq_true]
    intro n hn
    have hn' : ∃ i' < 5, nb i' = n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h | h <;> exact ⟨_, by norm_num, h.symm⟩
    obtain ⟨i', hi', rfl⟩ := hn'
    obtain ⟨j, hj, hRj⟩ := RB i' hi'
    rw [hRj0, lin_nb0_add]
    have : lin o' (nb i') + t' ∈ [R 0, R 1, R 2, R 3, R 4] := (memL R _).2 ⟨j, hj, hRj⟩
    simpa using this

theorem kv5 (f : ℕ → ℕ) (i : ℕ) (hi : i < 5) : kv [f 0, f 1, f 2, f 3, f 4] i = f i := by
  interval_cases i <;> rfl

theorem mem_SL (a : ℕ) (b : Cell) (K : List ℕ) (q : Cell) :
    q ∈ SL a b K ↔ ∃ j < 5, ∃ τ < kv K j, gpow a b (τ + 1) (xc j) = q := by
  simp [SL]

/-- the main theorem, normalised: X at the origin, N placed anywhere by an isometry (o, t),
    g = (a, b) any lattice isometry with g(T \ N') = T \ X.  Then S = T \ X is not edge-connected.
    The hypothesis `hcore` is the finite check (proved by `decide +kernel` in `Problem4.Kernel`). -/
theorem main_normalized (hcore : ∀ a < 8, coreA a = true)
    (a : ℕ) (b : Cell) (o : ℕ) (t : Cell) (T : Finset Cell) (S : Sol a b o t T) :
    ¬ EdgeConnected (T \ Xset) := by
  classical
  have ha := S.ha
  choose k hkN hkT hkNot hkX using fun i => S.chain (xc i) (xc_mem i)
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Cell, ∀ i, H i = gpow a b (k i) (xc i) := ⟨_, fun i => rfl⟩
  -- the hits are distinct
  have Hinj : ∀ i < 5, ∀ j < 5, H i = H j → i = j := by
    have key : ∀ i < 5, ∀ j < 5, k i ≤ k j → H i = H j → i = j := by
      intro i hi j hj hle hij
      rw [hH, hH] at hij
      have e1 : gpow a b (k j) (xc j) = gpow a b (k i) (gpow a b (k j - k i) (xc j)) := by
        rw [← gpow_add]; congr 1; omega
      have e2 : xc i = gpow a b (k j - k i) (xc j) := by
        apply gpow_injective a ha b (k i); rw [← e1]; exact hij
      by_cases hd : k j - k i = 0
      · rw [hd, gpow_zero] at e2; exact xc_inj i j hi hj e2
      · exfalso
        exact hkX j (k j - k i) (by omega) (by omega) (by rw [← e2]; exact xc_mem i)
    intro i hi j hj hij
    rcases le_total (k i) (k j) with h | h
    · exact key i hi j hj h hij
    · exact (key j hj i hi h hij.symm).symm
  -- every cell of N' is a hit
  have Nfull : ∀ p ∈ Ncopy o t, ∃ j < 5, H j = p := by
    have hsub : (Finset.range 5).image H ⊆ Ncopy o t := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      rw [hH]; exact hkN i
    have hcard : (Finset.range 5).image H = Ncopy o t := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [card_Ncopy o S.ho t, Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        exact Hinj i (by simpa using hi) j (by simpa using hj) hij
    intro p hp
    rw [← hcard] at hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨j, by simpa using hj, rfl⟩
  -- the smallest k
  obtain ⟨i0, hi0r, hmin⟩ := Finset.exists_min_image (Finset.range 5) k ⟨0, by simp⟩
  have hi0 : i0 < 5 := by simpa using hi0r
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, ∀ i, e i = k i - k i0 := ⟨_, fun i => rfl⟩
  have hke : ∀ i < 5, k i = k i0 + e i := by
    intro i hi; have := hmin i (by simpa using hi); rw [he]; omega
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Cell, ∀ i, R i = gpow a b (e i) (xc i) := ⟨_, fun i => rfl⟩
  have HR : ∀ i < 5, H i = gpow a b (k i0) (R i) := by
    intro i hi; rw [hH, hR, ← gpow_add, ← hke i hi]
  obtain ⟨c, hc, d, hd⟩ := gpow_affine a ha b (k i0)
  have hic := invT_lt c hc
  have ho'8 : mulT (invT c) o < 8 := mulT_lt _ _ hic S.ho
  have RofH : ∀ i < 5, R i = lin (invT c) (H i - d) := by
    intro i hi; rw [HR i hi, hd, add_sub_cancel_right, lin_inv c hc]
  have conv : ∀ n, lin (invT c) (lin o n + t - d) = lin (mulT (invT c) o) n + lin (invT c) (t - d) := by
    intro n
    rw [add_sub_assoc, lin_add, lin_mul _ _ hic S.ho]
  have RA : ∀ i < 5, ∃ i' < 5, R i = lin (mulT (invT c) o) (nb i') + lin (invT c) (t - d) := by
    intro i hi
    have hmem := hkN i
    simp only [Ncopy, Finset.mem_image] at hmem
    obtain ⟨n, hn, hn'⟩ := hmem
    obtain ⟨i', hi', rfl⟩ := (mem_Nset n).1 hn
    refine ⟨i', hi', ?_⟩
    rw [RofH i hi, hH, ← hn']
    exact conv _
  have RB : ∀ i' < 5, ∃ j < 5, R j = lin (mulT (invT c) o) (nb i') + lin (invT c) (t - d) := by
    intro i' hi'
    have hmem : lin o (nb i') + t ∈ Ncopy o t :=
      Finset.mem_image.2 ⟨nb i', (mem_Nset _).2 ⟨i', hi', rfl⟩, rfl⟩
    obtain ⟨j, hj, hHj⟩ := Nfull _ hmem
    exact ⟨j, hj, by rw [RofH j hj, hHj]; exact conv _⟩
  have Rinj : ∀ i < 5, ∀ j < 5, R i = R j → i = j := by
    intro i hi j hj h; apply Hinj i hi j hj; rw [HR i hi, HR j hj, h]
  have he0 : e i0 = 0 := by rw [he]; omega
  have R0 : R i0 = xc i0 := by rw [hR, he0]; rfl
  -- pairwise differences, closeness
  have hdn : ∀ i < 5, ∀ j < 5, i ≠ j → dnB (R j) (R i) = true := by
    intro i hi j hj hij
    obtain ⟨i', hi', hRi⟩ := RA i hi
    obtain ⟨j', hj', hRj⟩ := RA j hj
    have hne : i' ≠ j' := by
      rintro rfl; exact hij (Rinj i hi j hj (hRi.trans hRj.symm))
    rw [hRi, hRj, dnB_add]; exact dn_table _ ho'8 i' hi' j' hj' hne
  have hclose : ∀ j < 5, CloseP (R j) (xc i0) := by
    intro j hj
    by_cases hj0 : j = i0
    · subst hj0; rw [R0]; unfold CloseP; omega
    · rw [← R0]; exact dnB_close _ _ (hdn i0 hi0 j hj (Ne.symm hj0))
  -- not all exponents are 0 (X is not a copy of N)
  have hpos : ∃ j < 5, 1 ≤ e j := by
    by_contra hne
    push Not at hne
    have hR0 : ∀ j < 5, R j = xc j := by
      intro j hj; rw [hR]; have : e j = 0 := by have := hne j hj; omega
      rw [this]; rfl
    obtain ⟨j0, hj0, hj0'⟩ := RB 0 (by norm_num)
    rw [lin_nb0_add, hR0 j0 hj0] at hj0'
    obtain ⟨i', hi', hXc⟩ := xnot_table _ ho'8 j0 hj0
    obtain ⟨j1, hj1, hj1'⟩ := RB i' hi'
    rw [hR0 j1 hj1, ← hj0'] at hj1'
    have hin : lin (mulT (invT c) o) (nb i') + xc j0 ∈ XL := by
      rw [← hj1', mem_XL]; exact xc_mem j1
    have : XL.contains (lin (mulT (invT c) o) (nb i') + xc j0) = true := by simpa using hin
    rw [this] at hXc; exact absurd hXc (by decide)
  -- finite order: exponents below the period
  have hper : ∀ j < 5, ∀ n, 1 ≤ n → gpow a b n (xc j) = xc j → e j < n := by
    intro j hj n hn hfix
    have : k j < n := by
      by_contra hc'
      push Not at hc'
      exact hkX j n hn hc' (by rw [hfix]; exact xc_mem j)
    rw [he]; omega
  have hBH : BH a b e i0 := ⟨fun j hj => by rw [← hR]; exact hclose j hj, hpos, hper⟩
  have hcl' : ∀ j < 5, closeB (Rv a b (e j) j) (xc i0) = true := by
    intro j hj; rw [closeB_iff]; show CloseP (gpow a b (e j) (xc j)) (xc i0); rw [← hR]; exact hclose j hj
  have hdn' : ∀ i < 5, ∀ j < 5, i < j → dnB (Rv a b (e j) j) (Rv a b (e i) i) = true := by
    intro i hi j hj hij
    show dnB (gpow a b (e j) (xc j)) (gpow a b (e i) (xc i)) = true
    rw [← hR, ← hR]; exact hdn i hi j hj (by omega)
  obtain ⟨hnI, htN⟩ := leaf_facts R _ ho'8 _ RA RB
  rcases bound_all a ha b e i0 hBH with ⟨hbox, hEb⟩ | ⟨hg, hbw, hev⟩
  · -- b in the box: run the checker
    have hleaf := coreAB_sound a b (coreA_sound a (hcore a ha) b hbox) i0 hi0 e he0 hEb hcl' hdn'
    have hconv : ∀ j, Rv a b (e j) j = R j := fun j => (hR j).symm
    unfold leafB at hleaf
    simp only [hconv, hnI, htN, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hleaf
    obtain ⟨hgl, hgc⟩ := hleaf
    -- the glide certificate
    unfold glideCert at hgc
    simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range, Bool.or_eq_true] at hgc
    obtain ⟨i, hi, i2, hi2, s, -, ⟨hs1, hsfix⟩, hall⟩ := hgc
    rw [kv5 e i hi] at hall
    have hki : k i < s := by
      by_contra hc'
      push Not at hc'
      exact hkX i s hs1 hc' (by rw [hsfix]; exact xc_mem i2)
    have hm := hall (k i0) (by have := hke i hi; omega)
    have kvK : ∀ j < 5, kv ([e 0, e 1, e 2, e 3, e 4].map (· + k i0)) j = k j := by
      intro j hj
      have : [e 0, e 1, e 2, e 3, e 4].map (· + k i0) =
          [(fun i => e i + k i0) 0, (fun i => e i + k i0) 1, (fun i => e i + k i0) 2,
           (fun i => e i + k i0) 3, (fun i => e i + k i0) 4] := rfl
      rw [this, kv5 (fun i => e i + k i0) j hj, hke j hj]; ring
    set K := [e 0, e 1, e 2, e 3, e 4].map (· + k i0) with hK
    rcases hm with hbad | hiso
    · -- chainBad contradicts Lemma 1
      exfalso
      unfold chainBad at hbad
      simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hbad
      obtain ⟨j, hj, τ, hτ, hb⟩ := hbad
      rw [kvK j hj] at hτ hb
      rcases hb with ⟨hτk, hmem⟩ | ⟨hτ1, hmem⟩
      · have hmem' : gpow a b τ (xc j) ∈ HL a b K := by simpa using hmem
        simp only [HL, List.mem_map, List.mem_range] at hmem'
        obtain ⟨j', hj', hj'eq⟩ := hmem'
        rw [kvK j' hj'] at hj'eq
        exact hkNot j τ hτk (by rw [← hj'eq]; exact hkN j')
      · have hmem' : gpow a b τ (xc j) ∈ XL := by simpa using hmem
        exact hkX j τ hτ1 (by omega) ((mem_XL _).1 hmem')
    · -- Lemma 4: T \ X is exactly the set of chain cells, then an isolated cell
      have hD : ∀ q ∈ T, ∃ j < 5, ∃ τ ≤ k j, gpow a b τ (xc j) = q := by
        by_contra hne
        push Not at hne
        obtain ⟨q0, hq0T, hq0⟩ := hne
        obtain ⟨D, hDdef⟩ : ∃ D : Finset Cell, ∀ q, q ∈ D ↔ q ∈ T ∧ ∀ j < 5, ∀ τ ≤ k j, gpow a b τ (xc j) ≠ q :=
          ⟨T.filter (fun q => ∀ j < 5, ∀ τ ≤ k j, gpow a b τ (xc j) ≠ q), fun q => by simp only [Finset.mem_filter]⟩
        have hpre : ∀ q ∈ D, ∃ p ∈ D, gapp a b p = q := by
          intro q hq
          rw [hDdef] at hq
          obtain ⟨hqT, hqc⟩ := hq
          have hqX : q ∉ Xset := by
            intro hx
            obtain ⟨j, hj, rfl⟩ := (mem_Xset q).1 hx
            exact hqc j hj 0 (Nat.zero_le _) rfl
          obtain ⟨p, hpT, hpN, rfl⟩ := S.bwd hqT hqX
          refine ⟨p, ?_, rfl⟩
          rw [hDdef]
          refine ⟨hpT, fun j hj τ hτ hpe => ?_⟩
          have hτk : τ ≠ k j := by
            rintro rfl; exact hpN (by rw [← hpe]; exact hkN j)
          exact hqc j hj (τ + 1) (by omega) (by rw [gpow_succ, hpe])
        have hsub : D ⊆ D.image (gapp a b) := by
          intro q hq
          obtain ⟨p, hp, hpq⟩ := hpre q hq
          exact Finset.mem_image.2 ⟨p, hp, hpq⟩
        have himg : D.image (gapp a b) = D := by
          symm
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_image_of_injective _ (gapp_injective a ha b)]
        have horb : ∀ n, gpow a b n q0 ∈ D := by
          intro n
          induction n with
          | zero =>
            rw [hDdef]
            exact ⟨hq0T, fun j hj τ hτ => hq0 j hj τ hτ⟩
          | succ n ih =>
            rw [gpow_succ, ← himg]; exact Finset.mem_image_of_mem _ ih
        obtain ⟨n, hn1, hn⟩ := exists_period a ha b D q0 horb
        exact glide_aperiodic a b hgl n hn1 q0 hn
      have L4 : ∀ q, q ∈ T \ Xset ↔ q ∈ SL a b K := by
        intro q
        rw [mem_SL]
        constructor
        · intro hq
          obtain ⟨hqT, hqX⟩ := Finset.mem_sdiff.1 hq
          obtain ⟨j, hj, τ, hτ, rfl⟩ := hD q hqT
          cases τ with
          | zero => exact absurd (xc_mem j) hqX
          | succ τ => exact ⟨j, hj, τ, by rw [kvK j hj]; omega, rfl⟩
        · rintro ⟨j, hj, τ, hτ, rfl⟩
          rw [kvK j hj] at hτ
          exact Finset.mem_sdiff.2 ⟨hkT j (τ + 1) (by omega), hkX j (τ + 1) (by omega) (by omega)⟩
      unfold isoCert at hiso
      simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at hiso
      obtain ⟨cc, hcc, ⟨dd, hdd, hne⟩, hisol⟩ := hiso
      apply not_connected_of_isolated (T \ Xset) cc dd ((L4 cc).2 hcc) ((L4 dd).2 hdd) hne
      intro q hq hadj
      have := hisol q ((L4 q).1 hq)
      rw [← adjB_iff] at hadj
      rw [hadj] at this; exact absurd this (by decide)
  · -- glide with all exponents even: the same R comes from the translation by w = g²
    exfalso
    have hw0 : wv a b ≠ (0, 0) := by
      simp only [isGlide, decide_eq_true_eq] at hg; exact hg.2.2
    have heb : ebound 0 (wv a b) = 10 := by simp [ebound, hw0]
    have hconv : ∀ j < 5, Rv 0 (wv a b) (e j / 2) j = R j := by
      intro j hj; rw [hR]; exact ((hev j hj).2.2).symm
    have hleaf := coreAB_sound 0 (wv a b) (coreA_sound 0 (hcore 0 (by norm_num)) _ hbw) i0 hi0
      (fun j => e j / 2) (by simp [he0]) (fun j hj => by rw [heb]; exact (hev j hj).2.1)
      (fun j hj => by rw [hconv j hj, closeB_iff]; exact hclose j hj)
      (fun i hi j hj hij => by rw [hconv j hj, hconv i hi]; exact hdn i hi j hj (by omega))
    unfold leafB at hleaf
    simp only [hconv 0 (by norm_num), hconv 1 (by norm_num), hconv 2 (by norm_num), hconv 3 (by norm_num),
      hconv 4 (by norm_num), hnI, htN, isGlide_zero] at hleaf
    simp at hleaf

end P4
