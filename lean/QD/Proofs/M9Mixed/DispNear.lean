module

public import QD.Proofs.M9Mixed.Disp
public import QD.Proofs.M9Mixed.Near
public import QD.Lib.BlockNorm
public import QD.Lib.NoiseCore
public import QD.Lib.Resolvent
public import QD.Lib.CubeDist
public import QD.Lib.SiteFacts
public import QD.Lib.SmoothForm

/-!
# The displacement errors at a nearby parameter (Lemma 14.23)
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Mixed

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entries of `𝒳(G, G^*)` are nonnegative: `|𝒳_{xy}|` is the squared Hilbert–Schmidt norm of the block. -/
lemma norm_twoRes_adj (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes G Gᴴ x y‖ = QD.Lib.Resolvent.blockSq G x y := by
  have e : twoRes G Gᴴ x y = ((QD.Lib.Resolvent.blockSq G x y : ℝ) : ℂ) := QD.Lib.Resolvent.twoRes_conjTranspose G x y
  rw [e, Complex.norm_real]
  exact Real.norm_of_nonneg (QD.Lib.Resolvent.blockSq_nonneg G x y)

/-- `𝒳(G, G^*)` is its own matrix of absolute values. -/
lemma cplx_norm_twoRes (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    cplx (Matrix.of fun x y => ‖twoRes G Gᴴ x y‖) = twoRes G Gᴴ := by
  ext x y
  change ((‖twoRes G Gᴴ x y‖ : ℝ) : ℂ) = twoRes G Gᴴ x y
  rw [norm_twoRes_adj]
  exact (QD.Lib.Resolvent.twoRes_conjTranspose G x y).symm

/-- An entry of `𝒳(G, G^*)` is at most the block norm, where that is at most one. -/
lemma norm_twoRes_le_block (hM : 1 ≤ M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ)
    (h1 : matOpNorm (block G x y) ≤ 1) : ‖twoRes G Gᴴ x y‖ ≤ matOpNorm (block G x y) := by
  have h0 : 0 ≤ matOpNorm (block G x y) := by
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact norm_nonneg _
  rw [norm_twoRes_adj]
  refine (QD.Lib.NoiseCore.blockSq_le_sq G x y hM le_rfl).trans ?_
  rw [sq]
  exact mul_le_of_le_one_right h0 h1

/-- A sum dominated termwise wherever the dominating term is at most one. -/
lemma sum_le_of_dom {ι : Type*} (F : Finset ι) {f g : ι → ℝ} {e : ℝ} (he : e ≤ 1) (hfg : ∀ i ∈ F, f i ≤ 1 → g i ≤ f i)
    (h0 : ∀ i, 0 ≤ f i) (hs : ∑ i ∈ F, f i ≤ e) : ∑ i ∈ F, g i ≤ e := by
  refine (Finset.sum_le_sum fun i hi => hfg i hi ?_).trans hs
  exact (Finset.single_le_sum (fun j _ => h0 j) hi).trans (hs.trans he)

/-- The far block sums of `G` bound the far sums of `𝒳(G, G^*)`. -/
lemma far_twoRes (hM : 1 ≤ M) {R e : ℝ} (he : e ≤ 1) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : BlockTailsAtMost R e G) :
    (∀ x : Λ, ∑ y ∈ Finset.univ.filter (fun y : Λ => R < (supDist x.1 y.1 : ℝ)), ‖twoRes G Gᴴ x y‖ ≤ e) ∧
      ∀ y : Λ, ∑ x ∈ Finset.univ.filter (fun x : Λ => R < (supDist x.1 y.1 : ℝ)), ‖twoRes G Gᴴ x y‖ ≤ e := by
  have h0 : ∀ x y : Λ, 0 ≤ matOpNorm (block G x y) := fun x y => by
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact norm_nonneg _
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have h1 : ∑ y ∈ Finset.univ.filter (fun y : Λ => R < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y) ≤ e :=
      (le_ciSup (f := fun x : Λ => ∑ y ∈ Finset.univ.filter (fun y : Λ => R < (supDist x.1 y.1 : ℝ)),
        matOpNorm (block G x y)) (Set.finite_range _).bddAbove x).trans h.1
    exact sum_le_of_dom _ he (fun y _ => norm_twoRes_le_block hM G x y) (h0 x) h1
  · have h1 : ∑ x ∈ Finset.univ.filter (fun x : Λ => R < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y) ≤ e :=
      (le_ciSup (f := fun y : Λ => ∑ x ∈ Finset.univ.filter (fun x : Λ => R < (supDist x.1 y.1 : ℝ)),
        matOpNorm (block G x y)) (Set.finite_range _).bddAbove y).trans h.2
    exact sum_le_of_dom _ he (fun x _ => norm_twoRes_le_block hM G x y) (fun x => h0 x y) h1

/-- Matrices with small absolute row and column sums. -/
lemma norm_cplx_norm_le [Nonempty Λ] {Y : Matrix Λ Λ ℂ} {e : ℝ} (hr : normInfInf Y ≤ e) (hc : normOneOne Y ≤ e) :
    ‖cplx (Matrix.of fun x y => ‖Y x y‖)‖ ≤ e := by
  have hrow : ∀ x, ∑ y, ‖Y x y‖ ≤ e := fun x =>
    (Finset.le_sup' (fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ x)).trans hr
  have hcol : ∀ y, ∑ x, ‖Y x y‖ ≤ e := fun y =>
    (Finset.le_sup' (fun j => ∑ i, ‖Y i j‖) (Finset.mem_univ y)).trans hc
  have e0 : 0 ≤ e := by
    obtain ⟨x⟩ := ‹Nonempty Λ›
    exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrow x)
  have h : ∀ x y, ‖cplx (Matrix.of fun x y => ‖Y x y‖) x y‖ = ‖Y x y‖ := by
    intro x y
    change ‖((‖Y x y‖ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, norm_norm]
  exact QD.Lib.Schur.norm_le_of_row_col_sum _ e0 (fun x => by simpa only [h] using hrow x)
    (fun y => by simpa only [h] using hcol y)

/-- The powers of `J` entering the displacement errors. -/
lemma disp_powers {J cv γ : ℝ} (hJ : 1000 ≤ J) (hcv : 0 < cv) (hJc : 4 / cv ^ 3 ≤ J) (hγ : γ ≤ 1 / 1000) :
    (J ^ (1 + γ / 4) / J) ^ 200 ≤ J ∧
      (⌈J ^ 3⌉₊ : ℝ) * (2 * (J ^ (-10 : ℝ) / cv) / cv ^ 2) ≤ (J ^ 6)⁻¹ ∧
      (1 - tauOf J) ^ ⌈J ^ 3⌉₊ ≤ Real.exp (-J) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h2 : tauOf J = (J ^ 2)⁻¹ := by rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  have h3 : (1 : ℝ) ≤ J ^ 3 := one_le_pow₀ hJ1
  have hNlo : J ^ 3 ≤ (⌈J ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hNhi : (⌈J ^ 3⌉₊ : ℝ) ≤ 2 * J ^ 3 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ J ^ 3 by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : J ^ (1 + γ / 4) / J = J ^ (γ / 4) := by
      rw [Real.rpow_add hJ0, Real.rpow_one, mul_div_cancel_left₀ _ hJ0.ne']
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans (Real.rpow_one J).le
    push_cast
    linarith
  · have h10 : J ^ (-10 : ℝ) = (J ^ 10)⁻¹ := by rw [Real.rpow_neg hJ0.le]; norm_cast
    have hc : 4 ≤ J * cv ^ 3 := by rwa [div_le_iff₀ (pow_pos hcv 3)] at hJc
    have hd : 0 ≤ 2 * (J ^ (-10 : ℝ) / cv) / cv ^ 2 := by
      have := Real.rpow_nonneg hJ0.le (-10 : ℝ)
      positivity
    refine (mul_le_mul_of_nonneg_right hNhi hd).trans ?_
    have e : 2 * J ^ 3 * (2 * (J ^ (-10 : ℝ) / cv) / cv ^ 2) = (J ^ 6)⁻¹ * (4 / (J * cv ^ 3)) := by
      rw [h10]
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg hJ0.le _)) ?_
    rw [div_le_one (mul_pos hJ0 (pow_pos hcv _))]
    exact hc
  · have hτ1 : tauOf J ≤ 1 := by
      rw [h2]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
    have h := Real.one_sub_le_exp_neg (tauOf J)
    refine (pow_le_pow_left₀ (by linarith) h _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h4 : J ≤ (⌈J ^ 3⌉₊ : ℝ) * tauOf J := by
      rw [h2, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hJ0 _)]
      calc J * J ^ 2 = J ^ 3 := by ring
        _ ≤ _ := hNlo
    linarith

/-- The weighted remainders of the geometric expansion are negligible. -/
lemma disp_remainder {J b s : ℝ} {n N : ℕ} (hJ : 1000 ≤ J) (hnb : (n : ℝ) ≤ J ^ b)
    (hexp : J ^ (203 * b + 5) * Real.exp (-J) ≤ 1 / 2) (hs0 : 0 ≤ s) (hs : s ^ N ≤ Real.exp (-J)) :
    (n : ℝ) ^ 3 * (((n : ℝ) / J) ^ 200 * (s ^ N * J ^ 2)) ≤ (J ^ 3)⁻¹ / 2 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h1 : (n : ℝ) ^ 3 * ((n : ℝ) / J) ^ 200 ≤ J ^ (203 * b) := by
    have h2 : ((n : ℝ) / J) ^ 200 ≤ (n : ℝ) ^ 200 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hJ0.le) (div_le_self (Nat.cast_nonneg _) hJ1) _
    refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    rw [← pow_add, show (203 : ℝ) * b = b * ((203 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hJ0.le,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnb _
  have h3 : J ^ (203 * b) * J ^ 5 * Real.exp (-J) ≤ 1 / 2 := by
    rwa [Real.rpow_add hJ0, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hexp
  have h4 : J ^ (203 * b) * (Real.exp (-J) * J ^ 2) ≤ (J ^ 3)⁻¹ / 2 := by
    have e : J ^ (203 * b) * (Real.exp (-J) * J ^ 2) = (J ^ 3)⁻¹ * (J ^ (203 * b) * J ^ 5 * Real.exp (-J)) := by
      field_simp
    rw [e, div_eq_mul_one_div _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (pow_nonneg hJ0.le _))
  rw [← mul_assoc]
  refine le_trans ?_ h4
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hs (pow_nonneg hJ0.le _)) (mul_nonneg (pow_nonneg hs0 _)
    (pow_nonneg hJ0.le _)) (Real.rpow_nonneg hJ0.le _)

/-- **The displacement errors at a nearby parameter.** -/
lemma disp_near [Nonempty Λ] (hM : 1 ≤ M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J cv γ b η N : ℝ} {n : ℕ} (hJ : 1000 ≤ J) (hcv : 0 < cv) (hJc : 4 / cv ^ 3 ≤ J)
    (hγ : γ ≤ 1 / 1000) (hcube : IsCubeOfSide Λ n) (hn : J ^ (90 : ℝ) ≤ n) (hnb : (n : ℝ) ≤ J ^ b)
    (hexp : J ^ (203 * b + 5) * Real.exp (-J) ≤ 1 / 2) (hN : 500 ≤ N) (hη0 : 0 ≤ η) (hη : η ≤ J ^ (-10 : ℝ))
    {m mE : ℂ} (hmE : ‖mE‖ = 1) (hm : cv ≤ ‖m‖) (hm1 : ‖m‖ ≤ 1) (hmd : ‖m - mE‖ ≤ J ^ (-10 : ℝ) / cv)
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (i : Fin 3)
    (hE : displacementError (tauOf J) 0 i (twoRes G Gᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) mE (conj mE)) ≤ 1 / 20)
    (hX : matOpNorm (((tauOf J : ℝ) : ℂ) • twoRes G Gᴴ) ≤ J)
    (hdi : normInfInf (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ))
    (hdo : normOneOne (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ))
    (ht : BlockTailsAtMost (J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N)) G)
    (ht' : BlockTailsAtMost (J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N)) G') :
    displacementError (tauOf J) η i (twoRes G' G'ᴴ) (walkKernel (walkMatrix c Λ) (timeOf J) m (conj m)) ≤
      1 / 5 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h2 : tauOf J = (J ^ 2)⁻¹ := by rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := by
    rw [h2]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  obtain ⟨p1, p2, p3⟩ := disp_powers hJ hcv hJc hγ
  set s := timeOf J with hs
  have hst : s = 1 - tauOf J := rfl
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s < 1 := by linarith
  have h1s : 1 - s = tauOf J := by rw [hst, sub_sub_cancel]
  rw [← hst] at p3
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by norm_num : (0 : ℝ) ≤ 90)).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- the block tails
  have htail : (n : ℝ) ^ (-N) ≤ ((n : ℝ) ^ 300)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have htail1 : (n : ℝ) ^ (-N) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hfar : ((n : ℝ) / J) ^ 200 * (n : ℝ) ^ (-N) ≤ J⁻¹ ^ 9 := by
    have a1 : ((n : ℝ) / J) ^ 200 ≤ (n : ℝ) ^ 200 :=
      pow_le_pow_left₀ (div_nonneg hn0.le hJ0.le) (div_le_self hn0.le hJ1) _
    refine (mul_le_mul a1 htail (Real.rpow_nonneg hn0.le _) (pow_nonneg hn0.le _)).trans ?_
    have a2 : (n : ℝ) ^ 200 * ((n : ℝ) ^ 300)⁻¹ = ((n : ℝ) ^ 100)⁻¹ := by
      rw [show (300 : ℕ) = 200 + 100 from rfl, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hn0.ne'), one_mul]
    rw [a2, inv_pow]
    refine inv_anti₀ (pow_pos hJ0 _) ?_
    have a3 : J ≤ n := by
      refine le_trans ?_ hn
      exact (Real.rpow_one J).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    exact (pow_le_pow_left₀ hJ0.le a3 9).trans (pow_le_pow_right₀ hn1 (by norm_num))
  set S := walkMatrix c Λ with hSdef
  set R := J ^ (1 + γ / 4) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hJ0.le _
  have hd : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ n := fun x y => QD.Lib.CubeDist.supDist_le_of_cube hcube x y
  set X := twoRes G Gᴴ with hXdef
  set X' := twoRes G' G'ᴴ with hX'def
  obtain ⟨f1, f2⟩ := far_twoRes hM htail1 ht
  obtain ⟨f1', f2'⟩ := far_twoRes hM htail1 ht'
  rw [← hXdef] at f1 f2
  rw [← hX'def] at f1' f2'
  have hR200 : 0 ≤ (R / J) ^ 200 := pow_nonneg (div_nonneg hR0 hJ0.le) _
  have hn200 : 0 ≤ ((n : ℝ) / J) ^ 200 := pow_nonneg (div_nonneg hn0.le hJ0.le) _
  have hi9 : 0 ≤ J⁻¹ ^ 9 := pow_nonneg (inv_nonneg.2 hJ0.le) _
  have hXn : ‖X‖ ≤ J ^ 3 := by
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le, h2,
      inv_mul_le_iff₀ (pow_pos hJ0 _)] at hX
    exact hX.trans_eq (by ring)
  -- the weighted kernel at `E`
  have hWX : ‖wmat J i X‖ ≤ J ^ 4 + J⁻¹ ^ 9 := by
    have h := norm_wmat_le (B := Matrix.of fun x y => ‖X x y‖) hJ0 hR0 (Real.rpow_nonneg hn0.le (-N)) hn0.le hd i
      (Y := X) (fun x y => le_rfl) f1 f2
    rw [hXdef, cplx_norm_twoRes, ← hXdef] at h
    refine h.trans (add_le_add ?_ hfar)
    exact (mul_le_mul p1 hXn (norm_nonneg _) hJ0.le).trans_eq (by ring)
  -- the difference of the two resolvent pairs
  have hWd : ‖wmat J i (X' - X)‖ ≤ J * J ^ (-5 : ℝ) + 2 * J⁻¹ ^ 9 := by
    have hF : ∀ {T : Finset Λ} {f g h : Λ → ℝ}, (∀ a ∈ T, f a ≤ g a + h a) → ∑ a ∈ T, g a ≤ (n : ℝ) ^ (-N) →
        ∑ a ∈ T, h a ≤ (n : ℝ) ^ (-N) → ∑ a ∈ T, f a ≤ 2 * (n : ℝ) ^ (-N) := by
      intro T f g h hf hg hh
      refine (Finset.sum_le_sum hf).trans ?_
      rw [Finset.sum_add_distrib]
      linarith
    have h := norm_wmat_le (B := Matrix.of fun x y => ‖(X' - X) x y‖) (R := R) (F := 2 * (n : ℝ) ^ (-N)) hJ0 hR0
      (mul_nonneg zero_le_two (Real.rpow_nonneg hn0.le (-N))) hn0.le hd i (Y := X' - X) (fun x y => le_rfl)
      (fun x => hF (fun y _ => norm_sub_le (X' x y) (X x y)) (f1' x) (f1 x))
      (fun y => hF (fun x _ => norm_sub_le (X' x y) (X x y)) (f2' y) (f2 y))
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul p1 (norm_cplx_norm_le hdi hdo) (norm_nonneg _) hJ0.le
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hfar zero_le_two
  -- the event at `E`
  set KE := walkKernel S s mE (conj mE) with hKE
  set K := walkKernel S s m (conj m) with hK
  have hE' : ‖wmat J i (X - KE)‖ ≤ J ^ 2 / 20 := by
    rw [displacementError_eq hJ0 le_rfl, zero_div, add_zero, one_pow, mul_one, h2,
      inv_mul_le_iff₀ (pow_pos hJ0 _)] at hE
    exact hE.trans_eq (by ring)
  have hWKE : ‖wmat J i KE‖ ≤ J ^ 4 + J⁻¹ ^ 9 + J ^ 2 / 20 := by
    have e : wmat J i KE = wmat J i X - wmat J i (X - KE) := by
      rw [wmat_sub]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hWX hE')
  -- the two walk kernels
  have hm0 : 0 < ‖m‖ := hcv.trans_le hm
  set l : ℝ := (‖m‖ ^ 2)⁻¹ with hl
  have hl1 : 1 ≤ l := (one_le_inv₀ (pow_pos hm0 2)).2 (pow_le_one₀ (norm_nonneg _) hm1)
  have hll : l - 1 ≤ 2 * (J ^ (-10 : ℝ) / cv) / cv ^ 2 := by
    have h1 : 1 - ‖m‖ ≤ J ^ (-10 : ℝ) / cv := by
      have h := norm_sub_norm_le mE m
      rw [hmE, norm_sub_rev] at h
      exact h.trans hmd
    have h3 : 1 - ‖m‖ ^ 2 ≤ 2 * (J ^ (-10 : ℝ) / cv) := by
      have h4 := mul_le_mul h1 (show 1 + ‖m‖ ≤ 2 by linarith) (by positivity)
        ((sub_nonneg.2 hm1).trans h1)
      linarith
    have h5 : 0 ≤ 2 * (J ^ (-10 : ℝ) / cv) := by
      have := Real.rpow_nonneg hJ0.le (-10 : ℝ)
      positivity
    have e : l - 1 = (1 - ‖m‖ ^ 2) / ‖m‖ ^ 2 := by
      rw [hl, sub_div, div_self (pow_ne_zero _ hm0.ne'), one_div]
    rw [e]
    exact div_le_div₀ h5 h3 (pow_pos hcv 2) (pow_le_pow_left₀ hcv.le hm 2)
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  rw [← hSdef] at hSn
  have hS0 : ∀ x y, 0 ≤ S x y := (QD.Lib.Smooth.isWalk_walkMatrix c hc hdeg).nonneg
  obtain ⟨P, Q, Rm, R₁, hPQ, hdiff, hQ, hRm, hR₁⟩ := kernel_split hSn hS0 hs0 hs1 hl1 ⌈J ^ 3⌉₊
  have hKE1 : KE = (1 - (s : ℂ) • cplx S)⁻¹ := by
    have e : walkLambda mE (conj mE) = 1 := by
      rw [walkLambda, Complex.mul_conj', hmE]
      simp
    rw [hKE, walkKernel, e, one_smul]
  have hK1 : K = ((l : ℂ) • 1 - (s : ℂ) • cplx S)⁻¹ := by
    have e : walkLambda m (conj m) = (l : ℂ) := by
      rw [walkLambda, Complex.mul_conj', hl]
      push_cast
      rfl
    rw [hK, walkKernel, e]
  rw [← hKE1, ← hK1] at hdiff
  rw [← hKE1] at hQ
  rw [h1s] at hRm hR₁
  set t := s ^ ⌈J ^ 3⌉₊ / tauOf J with ht0
  have htJ : t = s ^ ⌈J ^ 3⌉₊ * J ^ 2 := by rw [ht0, h2, div_inv_eq_mul]
  have ht00 : 0 ≤ t := div_nonneg (pow_nonneg hs0 _) hτ.le
  have hrem : (n : ℝ) ^ 3 * (((n : ℝ) / J) ^ 200 * t) ≤ (J ^ 3)⁻¹ / 2 := by
    rw [htJ]
    exact disp_remainder hJ hnb hexp hs0 p3
  have hcard : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hcube, Nat.cast_pow]
  have hWR₁ : ‖wmat J i R₁‖ ≤ (J ^ 3)⁻¹ / 2 := by
    have h := norm_wmat_le_of_entry hJ0 ht00 hn0.le hd i hR₁
    rw [hcard] at h
    exact h.trans hrem
  have hWRm : ‖wmat J i Rm‖ ≤ (J ^ 3)⁻¹ := by
    have h := norm_wmat_le_of_entry hJ0 (mul_nonneg zero_le_two ht00) hn0.le hd i hRm
    rw [hcard] at h
    refine h.trans ?_
    have e : (n : ℝ) ^ 3 * (((n : ℝ) / J) ^ 200 * (2 * t)) = 2 * ((n : ℝ) ^ 3 * (((n : ℝ) / J) ^ 200 * t)) := by
      ring
    rw [e]
    linarith
  set k : ℝ := (⌈J ^ 3⌉₊ : ℝ) * (l - 1) with hk
  have hk0 : 0 ≤ k := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hl1)
  have hk1 : k ≤ (J ^ 6)⁻¹ := (mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg _)).trans p2
  have hWP : ‖wmat J i (cplx P)‖ ≤ k * ‖wmat J i (cplx Q)‖ := by
    have h := QD.Lib.EntryNorm.norm_le_of_entry_le (wmat J i (cplx P)) (Matrix.of fun x y => k * (wgt J i x y * Q x y))
      (fun x y => by
        rw [norm_wmat_apply]
        change wgt J i x y * ‖((P x y : ℝ) : ℂ)‖ ≤ k * (wgt J i x y * Q x y)
        rw [Complex.norm_real, Real.norm_of_nonneg (hPQ x y).1, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hPQ x y).2 (wgt_nonneg _ _ _ _))
    have e : cplx (Matrix.of fun x y => k * (wgt J i x y * Q x y)) = (k : ℂ) • wmat J i (cplx Q) := by
      ext x y
      change ((k * (wgt J i x y * Q x y) : ℝ) : ℂ) = (k : ℂ) * ((wgt J i x y : ℂ) * ((Q x y : ℝ) : ℂ))
      push_cast
      rfl
    rwa [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hk0] at h
  have hWQ : ‖wmat J i (cplx Q)‖ ≤ J ^ 4 + J⁻¹ ^ 9 + J ^ 2 / 20 + (J ^ 3)⁻¹ / 2 := by
    rw [hQ, wmat_sub]
    exact (norm_sub_le _ _).trans (add_le_add hWKE hWR₁)
  have hWK : ‖wmat J i (KE - K)‖ ≤ (J ^ 6)⁻¹ * (J ^ 4 + J⁻¹ ^ 9 + J ^ 2 / 20 + (J ^ 3)⁻¹ / 2) + (J ^ 3)⁻¹ := by
    rw [hdiff, wmat_add]
    exact (norm_add_le _ _).trans (add_le_add (hWP.trans (mul_le_mul hk1 hWQ (norm_nonneg _)
      (inv_nonneg.2 (pow_nonneg hJ0.le _)))) hWRm)
  -- the total
  have htot : ‖wmat J i (X' - K)‖ ≤ J ^ 2 / 20 + (J * J ^ (-5 : ℝ) + 2 * J⁻¹ ^ 9) +
      ((J ^ 6)⁻¹ * (J ^ 4 + J⁻¹ ^ 9 + J ^ 2 / 20 + (J ^ 3)⁻¹ / 2) + (J ^ 3)⁻¹) := by
    have e : X' - K = (X - KE) + (X' - X) + (KE - K) := by abel
    rw [e, wmat_add, wmat_add]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE' hWd)) hWK)
  have hsmall : tauOf J * ‖wmat J i (X' - K)‖ ≤ 1 / 20 + 1 / 100 := by
    refine (mul_le_mul_of_nonneg_left htot hτ.le).trans ?_
    have h5 : J ^ (-5 : ℝ) = J⁻¹ ^ 5 := by
      rw [Real.rpow_neg hJ0.le, inv_pow]
      norm_cast
    set u := J⁻¹ with hu
    have hu0 : 0 ≤ u := inv_nonneg.2 hJ0.le
    have hu1 : u ≤ 1 / 1000 := by
      rw [hu, one_div]
      exact inv_anti₀ (by norm_num) hJ
    have e : tauOf J * (J ^ 2 / 20 + (J * J ^ (-5 : ℝ) + 2 * u ^ 9) +
        ((J ^ 6)⁻¹ * (J ^ 4 + u ^ 9 + J ^ 2 / 20 + (J ^ 3)⁻¹ / 2) + (J ^ 3)⁻¹)) =
        1 / 20 + (u ^ 6 + 2 * u ^ 11 + u ^ 4 + u ^ 17 + u ^ 6 / 20 + u ^ 11 / 2 + u ^ 5) := by
      rw [h2, h5, hu]
      field_simp
      ring
    rw [e]
    have hp : ∀ k : ℕ, 4 ≤ k → u ^ k ≤ 1 / 1000 := by
      intro k hk
      refine (pow_le_of_le_one hu0 (by linarith) (by omega)).trans hu1
    have := hp 4 le_rfl
    have := hp 5 (by norm_num)
    have := hp 6 (by norm_num)
    have := hp 11 (by norm_num)
    have := hp 17 (by norm_num)
    linarith
  have hfac : (1 + η / tauOf J) ^ 101 ≤ 2 := by
    have h1 : η / tauOf J ≤ 1 / 1000000 := by
      have h10 : J ^ (-10 : ℝ) = (J ^ 10)⁻¹ := by rw [Real.rpow_neg hJ0.le]; norm_cast
      rw [div_le_iff₀ hτ, h2]
      refine hη.trans ?_
      rw [h10]
      have e : (J ^ 10)⁻¹ = (J ^ 8)⁻¹ * (J ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (pow_nonneg hJ0.le _))
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      exact (show (1000000 : ℝ) ≤ 1000 ^ 2 by norm_num).trans ((pow_le_pow_left₀ (by norm_num) hJ 2).trans
        (pow_le_pow_right₀ hJ1 (by norm_num)))
    have h0 : 0 ≤ η / tauOf J := div_nonneg hη0 hτ.le
    refine (pow_le_pow_left₀ (by linarith) (show 1 + η / tauOf J ≤ 1 + 1 / 1000000 by linarith) _).trans ?_
    norm_num
  rw [displacementError_eq hJ0 hη0, mul_right_comm]
  refine (mul_le_mul hsmall hfac (pow_nonneg (add_nonneg zero_le_one (div_nonneg hη0 hτ.le)) _)
    (by norm_num)).trans ?_
  norm_num

end QD.M9Mixed
