module

public import QD.Proofs.M12Averages.Transforms

/-!
# Lemma 17.3: the facts on the transforms

From the trace fields: invertibility of the two grid transforms, the identities of the row sums, ranges and norms of
`Υ = T̂⁻¹T'` and `Υ₀ = T₀⁻¹T`, the masses, and the first bound of (17.8) (proof of Lemma 17.3).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QD.Lib.SlidingAverage

namespace QD.M12Averages

variable {c : Fin 3 → ℤ} {n : ℕ}

/-- What the change of variables needs from the four transforms. -/
structure Facts (𝒢 : Finpartition (cube c n)) (J κ : ℝ) (E : ℝ) (z₁ z₂ : ℂ) (g g₁ g₂ : cube c n → ℂ)
    (Th T₀ T T' : Matrix (cube c n) (cube c n) ℂ) (ι αh : ℂ) : Prop where
  alpha : alphaTau (tauOf J) (specGap z₁ z₂) (vStarReal E) = αh * ι
  alphaHat_eq : αh = specGap z₁ z₂ / (specGap z₁ z₂ + tauOf J * vStarPair (scStieltjes z₁) (scStieltjes z₂))
  unit : IsUnit Th
  unit0 : IsUnit T₀
  row : (T' *ᵥ fun _ => 1) = ι • (Th *ᵥ fun _ => 1)
  row0 : (T *ᵥ fun _ => 1) = T₀ *ᵥ fun _ => 1
  range : SiteHasRange (4 * (ellOf J : ℝ)) (Th⁻¹ * T')
  range0 : SiteHasRange (4 * (ellOf J : ℝ)) (T₀⁻¹ * T)
  norm : ‖Th⁻¹ * T'‖ ≤ 4
  norm0 : ‖T₀⁻¹ * T‖ ≤ 4
  diff : ‖Th⁻¹ * T' - T₀⁻¹ * T‖ ≤ 24 * weightConst κ * J ^ (-7 : ℝ)
  iota_sub : ‖ι - 1‖ ≤ 24 * weightConst κ * J ^ (-7 : ℝ)
  iota : ‖ι‖ ≤ 2
  alphaHat : ‖αh‖ ≤ 2 / κ * J ^ (-3 : ℝ)
  mass : ∀ x, ‖(Thᵀ *ᵥ fun _ => 1) x‖ ≤ 3
  mass' : ∀ x, ‖(T'ᵀ *ᵥ fun _ => 1) x‖ ≤ 3
  first : matOpNorm (T' - T) + (⨆ x : cube c n, ‖transposeSum T' x - transposeSum T x‖) ≤
    16 * weightConst κ * J ^ (-7 : ℝ)

lemma facts [Nonempty (cube c n)] (𝒢 : Finpartition (cube c n)) {J : ℝ} (hJ : 2000 ≤ J) (hℓn : ellOf J + 1 ≤ n)
    (hgrid : IsGridOfLevel (ellOf J) (cube c n) 𝒢) {A E E₁ E₂ η δ : ℝ} (hE : |E| ≤ A) (hA : A < 2)
    (hE1 : |E₁ - E| ≤ δ) (hE2 : |E₂ - E| ≤ δ) (hpos : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ J ^ (-399 : ℝ))
    (hJA : 2 / (2 - A) ≤ J) {z₁ z₂ : ℂ} (hz1 : z₁ = ⟨E₁, η⟩) (hz2 : z₂ = conj (⟨E₂, η⟩ : ℂ)) {g g₁ g₂ : cube c n → ℂ}
    {a : ℝ} (ha : ∀ Q ⊆ cube c n, IsBoxWithSidesAtLeast (ellOf J : ℝ) Q → rmsDeviation Q g (mscBoundary E) ≤ a)
    (had : a / (√(4 - A ^ 2) / 2) ≤ 1 / 14) (hg : ∀ x, ‖g x‖ ≤ J) (hg1 : ∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ))
    (hg2 : ∀ x, ‖g₂ x - g x‖ ≤ J ^ (-7 : ℝ)) (hJK : 112 * weightConst (floorOf A) ≤ J) :
    ∃ (ι αh : ℂ), Facts 𝒢 J (floorOf A) E z₁ z₂ g g₁ g₂
      (transformT (cellAverage 𝒢) (tauOf J) (specGap z₁ z₂) (vStarPair (scStieltjes z₁) (scStieltjes z₂))
        (traceGap g₁ (fun x => conj (g₂ x))))
      (slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E)))
      (slidingTransform (slidingAverage (cube c n) (ellOf J)) (massRatio g (vStarReal E)))
      (transformT (slidingAverage (cube c n) (ellOf J)) (tauOf J) (specGap z₁ z₂) (vStarReal E)
        (traceGap g₁ (fun x => conj (g₂ x)))) ι αh := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have hκ := floorOf_pos hA0 hA
  have h399 : J ^ (-399 : ℝ) ≤ J⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hδinv : δ ≤ J⁻¹ := hδ.trans h399
  have hδ1 : δ ≤ 1 := hδinv.trans (inv_le_one_of_one_le₀ hJ1)
  have h2A : 0 < 2 - A := by linarith
  have hδA : δ ≤ (2 - A) / 2 := by
    refine hδinv.trans ((inv_anti₀ (div_pos two_pos h2A) hJA).trans_eq ?_)
    rw [inv_div]
  obtain ⟨hvs, hvs1, hvsc, hΔre, hΔ, hβ⟩ := pair_facts hE hA hE1 hE2 hpos hηδ hδA hδ1 hz1 hz2
  set κ := floorOf A with hκd
  set vs := vStarReal E with hvsd
  set Δ := specGap z₁ z₂ with hΔd
  set vsc := vStarPair (scStieltjes z₁) (scStieltjes z₂) with hvscd
  set τ := tauOf J with hτd
  set v := traceGap g₁ (fun x => conj (g₂ x)) with hvd
  set υ := massRatio g vs with hυd
  set P := slidingAverage (cube c n) (ellOf J) with hPd
  set Q := cellAverage 𝒢 with hQd
  set K := weightConst κ with hKd
  have hvs0 : 0 < vs := hκ.trans_le hvs
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hK0 : 0 ≤ K := by
    rw [hKd, weightConst]
    positivity
  set J7 := J ^ (-7 : ℝ) with hJ7
  have hJ70 : 0 < J7 := Real.rpow_pos_of_pos hJ0 _
  have hJ7inv : J7 ≤ J⁻¹ := by
    rw [hJ7, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hKJ : K * J7 ≤ 1 / 112 := by
    refine (mul_le_mul_of_nonneg_left hJ7inv hK0).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hJ0]
    linarith
  -- powers of `J`
  have p1 : J * J ^ (-399 : ℝ) ≤ J7 := by
    nth_rewrite 1 [← Real.rpow_one J]
    rw [← Real.rpow_add hJ0, hJ7]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have p2 : J ^ (-399 : ℝ) / τ = J ^ (-397 : ℝ) := by
    rw [hτd, tauOf, ← Real.rpow_sub hJ0]
    norm_num
  have p3 : J * J ^ (-397 : ℝ) ≤ J7 := by
    nth_rewrite 1 [← Real.rpow_one J]
    rw [← Real.rpow_add hJ0, hJ7]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have p4 : J ^ (-399 : ℝ) ≤ J7 := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have p5 : J ^ (-397 : ℝ) ≤ J ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hΔτ : ‖Δ‖ / τ ≤ 2 * J ^ (-397 : ℝ) := by
    rw [← p2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hΔ.trans (mul_le_mul_of_nonneg_left hδ two_pos.le)) hτ.le
  -- the weights
  have hω : ∀ x, ‖v x - ((g x).im : ℂ)‖ ≤ J7 := by
    intro x
    have e : v x - ((g x).im : ℂ) = ((g₁ x - g x) - conj (g₂ x - g x)) / (2 * Complex.I) := by
      have him : ((g x).im : ℂ) = (g x - conj (g x)) / (2 * Complex.I) := by
        rw [Complex.sub_conj]
        push_cast
        field_simp
      rw [hvd, traceGap, him, map_sub]
      ring
    rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos, mul_two]
    refine (norm_sub_le _ _).trans (add_le_add (hg1 x) ?_)
    rw [Complex.norm_conj]
    exact hg2 x
  have hw : ∀ (c' : ℂ), κ ≤ c'.re → ‖c' - (vs : ℂ)‖ ≤ δ / κ → ∀ x,
      ‖τ / (Δ + τ * c') * (v x - c') - ((υ x : ℂ) - 1)‖ ≤ K * J7 := by
    intro c' hc' hb x
    refine (weight_le (ω := (g x).im) hτ hκ hvs hc' hΔre hb (hω x)).trans ?_
    have hωJ : |(g x).im| ≤ J := (Complex.abs_im_le_norm _).trans (hg x)
    have t1 : |(g x).im| * (δ / κ) / κ ^ 2 ≤ J7 / κ ^ 3 := by
      have h := mul_le_mul hωJ (div_le_div_of_nonneg_right hδ hκ.le) (div_nonneg (hpos.le.trans hηδ) hκ.le) hJ0.le
      refine (div_le_div_of_nonneg_right h (sq_nonneg κ)).trans ?_
      have e : J * (J ^ (-399 : ℝ) / κ) / κ ^ 2 = J * J ^ (-399 : ℝ) / κ ^ 3 := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right p1 (pow_nonneg hκ.le 3)
    have t2 : (|(g x).im| + vs) * ‖Δ‖ / (τ * κ ^ 2) ≤ 4 * J7 / κ ^ 2 := by
      have e : (|(g x).im| + vs) * ‖Δ‖ / (τ * κ ^ 2) = (|(g x).im| + vs) * (‖Δ‖ / τ) / κ ^ 2 := by
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg κ)
      refine (mul_le_mul (b := 2 * J) (by linarith) hΔτ (div_nonneg (norm_nonneg _) hτ.le) (by linarith)).trans ?_
      linarith
    refine (add_le_add (add_le_add le_rfl t1) t2).trans_eq ?_
    rw [hKd, weightConst]
    ring
  have hb0 : ‖(vs : ℂ) - (vs : ℂ)‖ ≤ δ / κ := by
    rw [sub_self, norm_zero]
    exact div_nonneg (hpos.le.trans hηδ) hκ.le
  have hw1 := hw (vs : ℂ) (by rwa [Complex.ofReal_re]) hb0
  have hw2 := hw vsc hvsc hβ
  -- the real transforms
  have ha0 : 0 ≤ a := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (cube c n))
    exact (Real.sqrt_nonneg _).trans (ha _ (Finset.filter_subset _ _) (nbhd_sides hℓn x.2))
  obtain ⟨hv0, -, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  set d := a / (√(4 - A ^ 2) / 2) with hdd
  have hd0 : 0 ≤ d := div_nonneg ha0 hv0.le
  have hυn : ∀ x, ‖((υ x : ℂ) - 1)‖ ^ 2 = |υ x - 1| ^ 2 := fun x => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hbox : ∀ S ⊆ cube c n, IsBoxWithSidesAtLeast (ellOf J : ℝ) S →
      boxMean S (fun x : cube c n => ‖((υ x : ℂ) - 1)‖ ^ 2) ≤ d ^ 2 := by
    intro S hS hSb
    simp only [hυn]
    exact boxMean_massRatio_le hE hA g (ha S hS hSb)
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hcell : ∀ S ∈ 𝒢.parts, boxMean S (fun x : cube c n => ‖((υ x : ℂ) - 1)‖ ^ 2) ≤ d ^ 2 := fun S hS =>
    hbox S (𝒢.le hS) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hS)
  have hslide : ∀ y : cube c n, boxMean (nbhd (cube c n) (ellOf J) y.1)
      (fun x : cube c n => ‖((υ x : ℂ) - 1)‖ ^ 2) ≤ d ^ 2 := fun y =>
    hbox _ (Finset.filter_subset _ _) (nbhd_sides hℓn y.2)
  have hQn : ‖Q‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  have hPn : ‖P‖ ≤ 8 := norm_slidingAverage_le hℓn
  have hQ1 : (Q *ᵥ fun _ => (1 : ℂ)) = fun _ => 1 := (cellAverage_facts hgrid).2.2
  have hP1 : (P *ᵥ fun _ => (1 : ℂ)) = fun _ => 1 := (slidingAverage_facts (ellOf J) c n).2.2
  set T := slidingTransform P υ with hTd
  set T₀ := slidingTransform Q υ with hT0d
  set T' := transformT P τ Δ (vs : ℂ) v with hT'd
  set Th := transformT Q τ Δ vsc v with hThd
  have hT1 : ‖T - 1‖ ≤ 3 * d := by
    rw [hTd, slidingTransform, add_sub_cancel_left]
    exact norm_sliding_diagonal_le hℓn _ hd0 hslide
  have hT01 : ‖T₀ - 1‖ ≤ d := by
    rw [hT0d, slidingTransform, add_sub_cancel_left]
    exact QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 _ hd0 hcell
  have hKJ0 : 0 ≤ K * J7 := mul_nonneg hK0 hJ70.le
  have hT'T : ‖T' - T‖ ≤ K * J7 * 8 := by
    rw [hT'd, hTd, transformT_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul (QD.Lib.norm_diagonal_le hKJ0 hw1) hPn (norm_nonneg _) hKJ0)
  have hThT : ‖Th - T₀‖ ≤ K * J7 := by
    rw [hThd, hT0d, transformT_sub]
    refine (norm_mul_le _ _).trans ((mul_le_mul (QD.Lib.norm_diagonal_le hKJ0 hw2) hQn (norm_nonneg _) hKJ0).trans_eq ?_)
    rw [mul_one]
  have hd14 : d ≤ 1 / 14 := had
  have hTh1 : ‖Th - 1‖ ≤ 1 / 2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub Th T₀ 1
    linarith
  obtain ⟨hU, hUi⟩ := isUnit_norm_inv_of_near_one hTh1
  obtain ⟨hU0, hU0i⟩ := isUnit_norm_inv_of_near_one (A := T₀) (hT01.trans (by linarith))
  have h1n : ‖(1 : Matrix (cube c n) (cube c n) ℂ)‖ = 1 := norm_one
  have hTn : ‖T‖ ≤ 2 := by
    have h := norm_le_norm_add_norm_sub' T 1
    linarith
  have hT'n : ‖T'‖ ≤ 2 := by
    have h := norm_le_norm_add_norm_sub' T' T
    have h' := norm_le_norm_add_norm_sub' T 1
    linarith
  -- ranges
  have hcellsTh : ∀ x y : cube c n, 𝒢.part x.1 ≠ 𝒢.part y.1 → Th x y = 0 := by
    intro x y h
    rw [hThd, transformT_eq Q τ Δ vsc v υ]
    exact cells_eq_zero _ h
  have hcells0 : ∀ x y : cube c n, 𝒢.part x.1 ≠ 𝒢.part y.1 → T₀ x y = 0 := by
    intro x y h
    rw [hT0d, slidingTransform]
    exact cells_eq_zero _ h
  have hℓr : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
  have hPr : ∀ w : cube c n → ℂ, SiteHasRange (ellOf J : ℝ) (1 + Matrix.diagonal w * P) := by
    intro w x y h
    have hxy : x ≠ y := by
      intro e
      rw [e, QD.Lib.Walk.supDist_self, Nat.cast_zero] at h
      linarith
    rw [Matrix.add_apply, Matrix.one_apply_ne hxy, Matrix.diagonal_mul, hPd, siteHasRange_slidingAverage x y h,
      mul_zero, add_zero]
  have hTr : SiteHasRange (ellOf J : ℝ) T := by
    rw [hTd, slidingTransform]
    exact hPr _
  have hT'r : SiteHasRange (ellOf J : ℝ) T' := by
    rw [hT'd, transformT_eq P τ Δ vs v υ]
    exact hPr _
  have h4 : 3 * (ellOf J : ℝ) + ellOf J = 4 * ellOf J := by ring
  have hr := h4 ▸ siteHasRange_mul (siteHasRange_inv_of_cells hgrid hU hcellsTh) hT'r
  have hr0 := h4 ▸ siteHasRange_mul (siteHasRange_inv_of_cells hgrid hU0 hcells0) hTr
  -- the multipliers
  set ι : ℂ := (Δ + τ * vsc) / (Δ + τ * vs) with hι
  set αh : ℂ := Δ / (Δ + τ * vsc) with hαh
  have hden : ∀ c' : ℂ, κ ≤ c'.re → τ * κ ≤ ‖Δ + τ * c'‖ := by
    intro c' hc'
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc' hτ.le).trans (le_add_of_nonneg_left hΔre)
  have hτκ : 0 < τ * κ := mul_pos hτ hκ
  have hds := hden (vs : ℂ) (by rwa [Complex.ofReal_re])
  have hdsc := hden vsc hvsc
  have hds0 : Δ + τ * (vs : ℂ) ≠ 0 := norm_pos_iff.1 (hτκ.trans_le hds)
  have hdsc0 : Δ + τ * vsc ≠ 0 := norm_pos_iff.1 (hτκ.trans_le hdsc)
  have hι1 : ‖ι - 1‖ ≤ K * J7 := by
    have e : ι - 1 = τ * (vsc - vs) / (Δ + τ * vs) := by
      rw [hι, div_sub_one hds0]
      ring
    have h1 : ‖ι - 1‖ ≤ J ^ (-399 : ℝ) / κ ^ 2 := by
      rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      refine (div_le_div₀ (mul_nonneg hτ.le (div_nonneg (hpos.le.trans hηδ) hκ.le))
        (mul_le_mul_of_nonneg_left hβ hτ.le) hτκ hds).trans ?_
      rw [mul_div_mul_left _ _ hτ.ne', sq, ← div_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hδ hκ.le) hκ.le
    refine h1.trans ((div_le_div_of_nonneg_right p4 (sq_nonneg κ)).trans ?_)
    have h2 : 1 / κ ^ 2 ≤ K := by
      have h3 : 0 ≤ 1 / κ + 1 / κ ^ 3 + 3 / κ ^ 2 := by positivity
      have e2 : K = 1 / κ ^ 2 + (1 / κ + 1 / κ ^ 3 + 3 / κ ^ 2) := by
        rw [hKd, weightConst]
        ring
      linarith
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hJ70.le
  have hαhn : ‖αh‖ ≤ 2 / κ * J ^ (-3 : ℝ) := by
    rw [hαh, norm_div]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) hτκ hdsc).trans ?_
    rw [← div_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hΔτ.trans (mul_le_mul_of_nonneg_left p5 two_pos.le)) hκ.le
  -- the masses
  have hcol : ∀ x, ‖(Thᵀ *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 3 := by
    intro x
    rw [hThd, transformT_eq Q τ Δ vsc v υ, transpose_sum_apply]
    simp only [add_mul, Finset.sum_add_distrib, hQd, cellAverage_apply_eq]
    have s1 : ‖∑ y, ((υ y : ℂ) - 1) * (QD.Lib.realAverage 𝒢 y x : ℂ)‖ ≤ d := by
      refine norm_sum_weight_le _ _ (fun y => QD.Lib.realAverage_nonneg 𝒢 y x) (sum_cell_col_one 𝒢 x).le
        (t := d ^ 2) ?_ hd0 (one_mul _).le
      rw [sum_cell_col]
      exact hcell _ (𝒢.part_mem.2 x.2)
    have s2 : ‖∑ y, (τ / (Δ + τ * vsc) * (v y - vsc) - ((υ y : ℂ) - 1)) * (QD.Lib.realAverage 𝒢 y x : ℂ)‖ ≤
        K * J7 := by
      refine (norm_sum_le _ _).trans ?_
      have h : ∀ y, ‖(τ / (Δ + τ * vsc) * (v y - vsc) - ((υ y : ℂ) - 1)) * (QD.Lib.realAverage 𝒢 y x : ℂ)‖ ≤
          K * J7 * QD.Lib.realAverage 𝒢 y x := fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (QD.Lib.realAverage_nonneg 𝒢 y x)]
        exact mul_le_mul_of_nonneg_right (hw2 y) (QD.Lib.realAverage_nonneg 𝒢 y x)
      refine (Finset.sum_le_sum fun y _ => h y).trans_eq ?_
      rw [← Finset.mul_sum, sum_cell_col_one, mul_one]
    refine (norm_add_le _ _).trans ((add_le_add norm_one.le ((norm_add_le _ _).trans (add_le_add s1 s2))).trans ?_)
    linarith
  have hsum1 : ∀ x, ‖∑ y, ((υ y : ℂ) - 1) * P y x‖ ≤ 8 * d := by
    intro x
    simp only [hPd, slidingAverage_apply]
    refine norm_sum_weight_le _ _ (fun y => avgReal_nonneg y x) (sum_avgReal_col_le_eight hℓn x)
      (sum_avgReal_col_le hℓn x _ (fun y => sq_nonneg _) (hslide x)) (mul_nonneg (by norm_num) hd0) (le_of_eq ?_)
    ring
  have hsum2 : ∀ x, ‖∑ y, (τ / (Δ + τ * vs) * (v y - vs) - ((υ y : ℂ) - 1)) * P y x‖ ≤ K * J7 * 8 := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ y, ‖(τ / (Δ + τ * vs) * (v y - vs) - ((υ y : ℂ) - 1)) * P y x‖ ≤
        K * J7 * avgReal (cube c n) (ellOf J) y x := fun y => by
      rw [norm_mul, hPd, slidingAverage_apply, Complex.norm_real, Real.norm_of_nonneg (avgReal_nonneg y x)]
      exact mul_le_mul_of_nonneg_right (hw1 y) (avgReal_nonneg y x)
    refine (Finset.sum_le_sum fun y _ => h y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_avgReal_col_le_eight hℓn x) hKJ0
  have hcol' : ∀ x, ‖(T'ᵀ *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 3 := by
    intro x
    rw [hT'd, transformT_eq P τ Δ vs v υ, transpose_sum_apply]
    simp only [add_mul, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans ((add_le_add norm_one.le ((norm_add_le _ _).trans
      (add_le_add (hsum1 x) (hsum2 x)))).trans ?_)
    linarith
  have hfirst : matOpNorm (T' - T) + (⨆ x : cube c n, ‖transposeSum T' x - transposeSum T x‖) ≤ 16 * K * J7 := by
    have h1 : (⨆ x : cube c n, ‖transposeSum T' x - transposeSum T x‖) ≤ K * J7 * 8 := by
      refine ciSup_le fun x => ?_
      have e : transposeSum T' x - transposeSum T x = ∑ y, (τ / (Δ + τ * vs) * (v y - vs) - ((υ y : ℂ) - 1)) * P y x := by
        rw [transposeSum, transposeSum, ← Pi.sub_apply, ← Matrix.sub_mulVec, ← Matrix.transpose_sub, hT'd, hTd,
          transformT_sub]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_mul, mul_one]
      rw [e]
      exact hsum2 x
    have h2 : matOpNorm (T' - T) ≤ K * J7 * 8 := by
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
      exact hT'T
    linarith
  refine ⟨ι, αh, ⟨?_, hαh, hU, hU0, ?_, ?_, hr, hr0, ?_, ?_, ?_, ?_, ?_, hαhn, hcol, hcol', hfirst⟩⟩
  · rw [alphaTau, hαh, hι, div_mul_div_cancel₀ hdsc0]
  · rw [hT'd, hThd, transformT_mulVec_one hP1, transformT_mulVec_one hQ1]
    funext x
    rw [Pi.smul_apply, smul_eq_mul, hι]
    field_simp
    ring
  · rw [hTd, hT0d, slidingTransform_mulVec_one hP1, slidingTransform_mulVec_one hQ1]
  · exact (norm_mul_le _ _).trans ((mul_le_mul hUi hT'n (norm_nonneg _) two_pos.le).trans_eq (by norm_num))
  · exact (norm_mul_le _ _).trans ((mul_le_mul hU0i hTn (norm_nonneg _) two_pos.le).trans_eq (by norm_num))
  · refine (norm_quotient_sub_le (e := K * J7) hU hU0 hUi hU0i hTn hT'T (by rw [norm_sub_rev]; exact hThT)).trans (le_of_eq ?_)
    ring
  · exact hι1.trans (by linarith)
  · have h := norm_le_norm_add_norm_sub' ι 1
    rw [norm_one] at h
    linarith

end QD.M12Averages
