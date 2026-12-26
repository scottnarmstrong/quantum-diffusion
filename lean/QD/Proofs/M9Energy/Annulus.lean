module

public import QD.Lib.SmoothBoxes


/-!
# Poincaré's inequality on the annulus `𝒜_r = Q_{4r} \ Q_r`

proof of Lemma 14.11: cover the annulus by the coordinate slabs, apply Poincaré on each slab and compare the means
on the intersections.
-/

public section

open scoped Matrix

open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The lower corner of the slab of `Q_R` beyond `t` in the coordinate `i`, on the side `s`. -/
@[expose] def slabLo (a x : Fin 3 → ℤ) (R t : ℤ) (i : Fin 3) (s : Bool) : Fin 3 → ℤ :=
  fun c => if c = i ∧ s = true then max (a c + 1) (x c + t + 1) else max (a c + 1) (x c - R)

/-- The upper corner of the slab. -/
@[expose] def slabHi (a : Fin 3 → ℤ) (n : ℕ) (x : Fin 3 → ℤ) (R t : ℤ) (i : Fin 3) (s : Bool) : Fin 3 → ℤ :=
  fun c => if c = i ∧ s = false then min (a c + n) (x c - t - 1) else min (a c + n) (x c + R)

lemma mem_slab (x : Fin 3 → ℤ) {R t : ℤ} (ht : 0 ≤ t) (i : Fin 3) (s : Bool) (y : Fin 3 → ℤ) :
    y ∈ box (slabLo a x R t i s) (slabHi a n x R t i s) ↔
      y ∈ cube a n ∧ (∀ c, (x c - y c).natAbs ≤ R) ∧ if s then t < y i - x i else y i - x i < -t := by
  rw [box, Finset.mem_Icc, Pi.le_def, Pi.le_def, mem_cube_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ c, a c + 1 ≤ y c ∧ y c ≤ a c + n ∧ (x c - y c).natAbs ≤ R := by
      intro c
      have h3 := h1 c
      have h4 := h2 c
      simp only [slabLo, slabHi] at h3 h4
      split_ifs at h3 h4 <;> omega
    refine ⟨fun c => ⟨(key c).1, (key c).2.1⟩, fun c => (key c).2.2, ?_⟩
    have h3 := h1 i
    have h4 := h2 i
    cases s <;> simp only [slabLo, slabHi, and_true, and_false, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] at h3 h4 ⊢ <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun c => ?_, fun c => ?_⟩
    all_goals
      have h4 := h1 c
      have h5 := h2 c
      simp only [slabLo, slabHi]
      split_ifs with h6
      · obtain ⟨rfl, rfl⟩ := h6
        simp only [↓reduceIte, Bool.false_eq_true] at h3
        omega
      · omega

lemma nrm_union_le (Q Q' : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : nrm (Q ∪ Q') u ≤ nrm Q u + nrm Q' u := by
  have h : siteNormSqOn (Q ∪ Q') u ≤ siteNormSqOn Q u + siteNormSqOn Q' u := by
    unfold siteNormSqOn
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 := _root_.sq_nonneg ‖u x‖
    by_cases h1 : x.1 ∈ Q <;> by_cases h2 : x.1 ∈ Q' <;> simp [h1, h2, h0]
  refine le_of_sq_le_sq ?_ (add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _))
  rw [nrm_sq, add_sq, nrm_sq, nrm_sq]
  linarith [mul_nonneg (nrm_nonneg Q u) (nrm_nonneg Q' u)]

lemma nrm_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin 3 → ℤ)) (u : Λ → ℂ) :
    nrm (s.biUnion f) u ≤ ∑ k ∈ s, nrm (f k) u := by
  classical
  induction s using Finset.induction with
  | empty => simp [nrm, siteNormSqOn]
  | insert k s hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    exact (nrm_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Two boxes whose intersection is a definite fraction of the first one, coordinate by coordinate. -/
lemma card_box_le_inter {lo hi lo' hi' : Fin 3 → ℤ} (j : Fin 3)
    (hj : (((hi j + 1 - lo j).toNat : ℕ) : ℝ) ≤ 27 * (((min (hi j) (hi' j) + 1 - max (lo j) (lo' j)).toNat : ℕ) : ℝ))
    (hc : ∀ c, c ≠ j → lo' c ≤ lo c ∧ hi c ≤ hi' c) :
    ((box lo hi).card : ℝ) ≤ 27 ^ 2 * (box lo hi ∩ box lo' hi').card := by
  have e : box lo hi ∩ box lo' hi' = box (fun c => max (lo c) (lo' c)) (fun c => min (hi c) (hi' c)) := by
    ext y
    simp only [Finset.mem_inter, box, Finset.mem_Icc, Pi.le_def, max_le_iff, le_min_iff, forall_and]
    tauto
  rw [e, card_box_eq, card_box_eq]
  set f : Fin 3 → ℝ := fun c => (((min (hi c) (hi' c) + 1 - max (lo c) (lo' c)).toNat : ℕ) : ℝ) with hf
  have h : ∀ c, (((hi c + 1 - lo c).toNat : ℕ) : ℝ) ≤ (if c = j then 27 else 1) * f c := by
    intro c
    split_ifs with h
    · rw [h]
      exact hj
    · rw [one_mul, hf]
      dsimp only
      rw [min_eq_left (hc c h).2, max_eq_left (hc c h).1]
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => Nat.cast_nonneg _) fun c _ => h c).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- The inward slabs: along each coordinate one of the two sides of the slab is complete. -/
lemma exists_inward {x : Fin 3 → ℤ} (hx : x ∈ cube a n) {R t : ℤ} (ht : 0 ≤ t) (hn : 2 * R + 1 ≤ n) (i : Fin 3) :
    ∃ s : Bool, slabHi a n x R t i s i + 1 - slabLo a x R t i s i = R - t := by
  have hx' := mem_cube_iff.1 hx i
  by_cases h : x i + R ≤ a i + n
  · refine ⟨true, ?_⟩
    simp only [slabLo, slabHi, and_true, Bool.true_eq_false, and_false, ↓reduceIte]
    omega
  · refine ⟨false, ?_⟩
    simp only [slabLo, slabHi, and_true, Bool.false_eq_true, and_false, ↓reduceIte]
    omega

/-- The annulus inequality and the comparison with the mean over an inward slab (`u_r` of the paper). -/
lemma annulus (hΛ : Λ = cube a n) (x : Λ) {r : ℝ} (hr : 1 ≤ r) (hn : 30 * r ≤ n) (u : Λ → ℂ) :
    ∃ u₀ : ℂ,
      nrm (boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r) (u - fun _ => u₀) ≤
        200000 * r * √(gradNormSqOn (boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r) u) ∧
      nrm (boxAbout Λ x.1 (6 * r)) (u - fun _ => u₀) ≤
        2000 * r * √(gradNormSqOn (boxAbout Λ x.1 (6 * r)) u) ∧
      √(boxAbout Λ x.1 (6 * r)).card * ‖u₀‖ ≤ 27 * nrm (boxAbout Λ x.1 (6 * r)) u := by
  have hx : x.1 ∈ cube a n := hΛ ▸ x.2
  have hr0 : 0 ≤ r := by linarith
  set A := boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r with hA
  set Q6 := boxAbout Λ x.1 (6 * r) with hQ6
  set R : ℤ := (⌊4 * r⌋₊ : ℤ) with hR
  set t : ℤ := (⌊r⌋₊ : ℤ) with ht
  have ht0 : 0 ≤ t := Int.natCast_nonneg _
  have hR4 : (R : ℝ) ≤ 4 * r := by
    rw [hR, Int.cast_natCast]
    exact Nat.floor_le (by positivity)
  have hR4' : 4 * r < R + 1 := by
    rw [hR, Int.cast_natCast]
    exact Nat.lt_floor_add_one _
  have htr : (t : ℝ) ≤ r := by
    rw [ht, Int.cast_natCast]
    exact Nat.floor_le hr0
  have hwidth : 2 * r ≤ ((R - t : ℤ) : ℝ) := by
    push_cast
    linarith
  have htR : t ≤ R := by
    have : (0 : ℝ) ≤ ((R - t : ℤ) : ℝ) := le_trans (by positivity) hwidth
    have h : 0 ≤ R - t := by exact_mod_cast this
    omega
  have hnR : 2 * R + 1 ≤ n := by
    have : ((2 * R + 1 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  set B : Fin 3 → Bool → Finset (Fin 3 → ℤ) := fun i s => box (slabLo a x.1 R t i s) (slabHi a n x.1 R t i s)
    with hB
  have hmem : ∀ i s y, y ∈ B i s ↔
      y ∈ cube a n ∧ (∀ c, (x.1 c - y c).natAbs ≤ R) ∧ if s then t < y i - x.1 i else y i - x.1 i < -t :=
    fun i s y => mem_slab x.1 ht0 i s y
  have hBA : ∀ i s, B i s ⊆ A := by
    intro i s y hy
    obtain ⟨h1, h2, h3⟩ := (hmem i s y).1 hy
    rw [hA, Finset.mem_sdiff, mem_boxAbout_iff (by positivity), mem_boxAbout_iff hr0]
    have h1' : y ∈ Λ := by
      rw [← hΛ] at h1
      exact h1
    refine ⟨⟨h1', fun c => ?_⟩, fun h => ?_⟩
    · have := h2 c
      omega
    have h4 := h.2 i
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 <;> omega
  have hAB : A = Finset.univ.biUnion fun p : Fin 3 × Bool => B p.1 p.2 := by
    refine Finset.Subset.antisymm (fun y hy => ?_) (Finset.biUnion_subset.2 fun p _ => hBA p.1 p.2)
    rw [hA, Finset.mem_sdiff, mem_boxAbout_iff (by positivity), mem_boxAbout_iff hr0] at hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    have h4 : ¬ ∀ c, (x.1 c - y c).natAbs ≤ ⌊r⌋₊ := fun h => h3 ⟨h1, h⟩
    obtain ⟨i, hi⟩ := not_forall.1 h4
    have h5 : ∀ c, ((x.1 c - y c).natAbs : ℤ) ≤ R := fun c => by
      have := h2 c
      omega
    rw [Finset.mem_biUnion]
    by_cases h6 : 0 < y i - x.1 i
    · refine ⟨(i, true), Finset.mem_univ _, (hmem i true y).2 ⟨hΛ ▸ h1, h5, ?_⟩⟩
      simp only [↓reduceIte]
      omega
    · refine ⟨(i, false), Finset.mem_univ _, (hmem i false y).2 ⟨hΛ ▸ h1, h5, ?_⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  have hBΛ : ∀ i s, B i s ⊆ Λ := fun i s => (hBA i s).trans (Finset.sdiff_subset.trans (boxAbout_subset _ _))
  -- the sides of the slabs
  set full : Fin 3 → ℤ := fun c => min (a c + n) (x.1 c + R) + 1 - max (a c + 1) (x.1 c - R) with hfull
  have hfull9 : ∀ c, (((full c).toNat : ℕ) : ℝ) ≤ 9 * r := by
    intro c
    have h1 : (full c).toNat ≤ (2 * R + 1).toNat := by
      simp only [hfull]
      omega
    have h2 : (((2 * R + 1).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
      have h3 : (((2 * R + 1).toNat : ℕ) : ℤ) = 2 * R + 1 := by omega
      exact_mod_cast h3
    have h4 : (((full c).toNat : ℕ) : ℝ) ≤ (((2 * R + 1).toNat : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hside : ∀ i s c, (slabHi a n x.1 R t i s c + 1 - slabLo a x.1 R t i s c).toNat ≤ (full c).toNat := by
    intro i s c
    simp only [hfull, slabLo, slabHi]
    split_ifs <;> omega
  choose σ hσ using exists_inward hx ht0 hnR
  have hoff : ∀ i s c, c ≠ i → slabLo a x.1 R t i s c = max (a c + 1) (x.1 c - R) ∧
      slabHi a n x.1 R t i s c = min (a c + n) (x.1 c + R) := by
    intro i s c hc
    simp [slabLo, slabHi, hc]
  have hin : ∀ i s c, max (a c + 1) (x.1 c - R) ≤ slabLo a x.1 R t i s c ∧
      slabHi a n x.1 R t i s c ≤ min (a c + n) (x.1 c + R) := by
    intro i s c
    simp only [slabLo, slabHi]
    split_ifs <;> omega
  have hover : ∀ i j s, i ≠ j → ((B i s).card : ℝ) ≤ 27 ^ 2 * (B i s ∩ B j (σ j)).card := by
    intro i j s hij
    refine card_box_le_inter j ?_ fun c hc => ?_
    · have h1 := hoff i s j hij.symm
      have h2 := hin j (σ j) j
      have h3 : min (slabHi a n x.1 R t i s j) (slabHi a n x.1 R t j (σ j) j) + 1 -
          max (slabLo a x.1 R t i s j) (slabLo a x.1 R t j (σ j) j) = R - t := by
        rw [h1.1, h1.2, min_eq_right h2.2, max_eq_right h2.1]
        exact hσ j
      rw [h3]
      have h4 : (((slabHi a n x.1 R t i s j + 1 - slabLo a x.1 R t i s j).toNat : ℕ) : ℝ) ≤ 9 * r :=
        le_trans (by exact_mod_cast hside i s j) (hfull9 j)
      have h5 : (((R - t).toNat : ℕ) : ℝ) = ((R - t : ℤ) : ℝ) := by
        have h6 : (((R - t).toNat : ℕ) : ℤ) = R - t := by omega
        exact_mod_cast h6
      rw [h5]
      linarith
    · rw [(hoff j (σ j) c hc).1, (hoff j (σ j) c hc).2]
      exact hin i s c
  set G := √(gradNormSqOn A u) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hP : ∀ i s, nrm (B i s) (u - fun _ => av (B i s) u) ≤ 18 * (r * G) := by
    intro i s
    have h := nrm_sub_av_le (hBΛ i s) u (N := 9 * r) (by positivity)
      (fun c => le_trans (by exact_mod_cast hside i s c) (hfull9 c))
    refine h.trans ?_
    have h2 : √(gradNormSqOn (B i s) u) ≤ G := Real.sqrt_le_sqrt (gradNormSqOn_mono (hBA i s) u)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  set u₀ := av (B 0 (σ 0)) u with hu₀
  have hrG : 0 ≤ r * G := mul_nonneg hr0 hG0
  have hI : ∀ j, nrm (B j (σ j)) (u - fun _ => u₀) ≤ 990 * (r * G) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · exact (hP 0 (σ 0)).trans (by linarith)
    refine (nrm_sub_const_le (hBΛ _ _) u _ u₀ (by norm_num : (0 : ℝ) ≤ 27) (hP j (σ j)) (hP 0 (σ 0))
      (hover j 0 (σ j) hj)).trans_eq ?_
    ring
  have hS : ∀ i s, nrm (B i s) (u - fun _ => u₀) ≤ 27234 * (r * G) := by
    intro i s
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
    refine (nrm_sub_const_le (hBΛ _ _) u _ u₀ (by norm_num : (0 : ℝ) ≤ 27) (hP i s) (hI j)
      (hover i j s hj)).trans_eq ?_
    ring
  have hI6 : B 0 (σ 0) ⊆ Q6 :=
    (hBA _ _).trans (Finset.sdiff_subset.trans (boxAbout_mono (by linarith)))
  have h6n : 6 * r ≤ n := by linarith
  have hcard : (Q6.card : ℝ) ≤ 27 ^ 2 * (B 0 (σ 0)).card := by
    have h1 := card_boxAbout_le hΛ x (ρ := 6 * r) (by linarith)
    have h2 : ∀ c, 2 * r ≤ (((slabHi a n x.1 R t 0 (σ 0) c + 1 - slabLo a x.1 R t 0 (σ 0) c).toNat : ℕ) : ℝ) := by
      intro c
      rcases eq_or_ne c 0 with hc | hc
      · rw [hc, hσ 0]
        have h6 : (((R - t).toNat : ℕ) : ℤ) = R - t := by omega
        have h7 : (((R - t).toNat : ℕ) : ℝ) = ((R - t : ℤ) : ℝ) := by exact_mod_cast h6
        rwa [h7]
      · rw [(hoff 0 (σ 0) c hc).1, (hoff 0 (σ 0) c hc).2]
        have h3 := (side_bounds hx (ρ := 4 * r) (by linarith) c).2 (by linarith)
        exact le_trans (by linarith) h3
    have h3 : (2 * r) ^ 3 ≤ (B 0 (σ 0)).card := by
      rw [hB]
      dsimp only
      rw [card_box_eq]
      refine le_of_eq_of_le (by simp) (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 3 => 2 * r)
        (fun _ _ => by positivity) fun c _ => h2 c)
    rw [← hQ6] at h1
    have h4 : (0 : ℝ) ≤ r ^ 3 := by positivity
    nlinarith
  refine ⟨u₀, ?_, ?_, ?_⟩
  · have h1 : nrm A (u - fun _ => u₀) ≤ ∑ p : Fin 3 × Bool, nrm (B p.1 p.2) (u - fun _ => u₀) := by
      conv_lhs => rw [hAB]
      exact nrm_biUnion_le _ _ _
    refine h1.trans ((Finset.sum_le_sum fun p _ => hS p.1 p.2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    linarith
  · set G6 := √(gradNormSqOn Q6 u) with hG6
    have hGG : G ≤ G6 := Real.sqrt_le_sqrt (gradNormSqOn_mono
      (Finset.sdiff_subset.trans (boxAbout_mono (by linarith))) u)
    have h1 := boxAbout_poincare hΛ x (ρ := 6 * r) (by linarith) u
    rw [← hQ6, ← hG6] at h1
    have h2 := (hP 0 (σ 0)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGG hr0) (by norm_num))
    have hQ6Λ : Q6 ⊆ Λ := boxAbout_subset _ _
    refine (nrm_sub_const_le hQ6Λ u _ u₀ (by norm_num : (0 : ℝ) ≤ 27) h1 h2 ?_).trans ?_
    · rwa [Finset.inter_eq_right.2 hI6]
    have h3 : 0 ≤ r * G6 := mul_nonneg hr0 (Real.sqrt_nonneg _)
    linarith
  · have h1 := (norm_av_le (hBΛ 0 (σ 0)) u).trans (nrm_mono hI6 u)
    rw [← hu₀] at h1
    have h2 : √Q6.card ≤ 27 * √(B 0 (σ 0)).card := by
      refine (Real.sqrt_le_sqrt hcard).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)

end QD.M9Energy
