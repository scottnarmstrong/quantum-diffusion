module

public import QD.Proofs.M8Corner.Good
public import QD.Proofs.M8Corner.Pivot

/-!
# Lemma 13.14, steps 2 and 3: a bad matrix is moved into the transport event (proof of Lemma 13.14)

For a matrix satisfying the starting estimate and (13.38) for a list, with probability at least `1/2` in the auxiliary
rows and the site rotations the transformed sample lies in the event of Lemma 13.13.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexConjugate ComplexOrder

namespace QD.M8Corner

variable {Λ : Finset (Fin 3 → ℤ)} {M p : ℕ}

/-- The normalized resolvent is invertible and is a square root of the imaginary part. -/
lemma resolvent_facts {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    IsUnit (((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) ∧
      matImPart (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) =
        (((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ)))ᴴ *
          (((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hzi : 0 < z.im := by simpa [hz] using hη
  have e : z.im = η := by simp [hz]
  have hsq : ((Real.sqrt η : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hη).ne'
  constructor
  · have h1 : IsUnit (matResolvent H z).det := by
      have h2 := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hzi)
      exact Matrix.isUnit_nonsing_inv_det _ h2
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hsq)).mul h1
  · have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hzi).1
    change matImPart (matResolvent H z) = (z.im : ℂ) • ((matResolvent H z)ᴴ * matResolvent H z) at h
    rw [h, e, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hη.le]

/-- The rotations are balanced for all but probability `1/4`, uniformly in the auxiliary rows. -/
lemma unbalanced_prod_le {X : Type*} [MeasurableSpace X] (γ : Measure X) [IsProbabilityMeasure γ] {Θ : ℝ}
    (hΘ : 0 < Θ) {Λ' : Finset (Fin 3 → ℤ)} (hΛ : Λ' ⊆ Λ) (piv : Finset Λ) (w : X → Λ × Fin M → ℂ)
    (hw : ∀ i, Measurable fun g => w g i) (h1 : (Λ'.card : ℝ) * M ≤ Θ ^ (3.2 : ℝ))
    (hM : (M : ℝ) ≤ Θ ^ (0.001 : ℝ))
    (hbal : Θ ^ (3.2 : ℝ) * ((Θ ^ 20)⁻¹ * Θ ^ 8 + 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2) ≤ 1 / 4) :
    (γ.prod (Measure.pi fun _ : Λ => haarU M)) {x | Unbalanced Θ Λ' piv (w x.1) x.2} ≤ ENNReal.ofReal (1 / 4) := by
  have hm : MeasurableSet {x : X × (Λ → Matrix.unitaryGroup (Fin M) ℂ) | Unbalanced Θ Λ' piv (w x.1) x.2} := by
    have e : {x : X × (Λ → Matrix.unitaryGroup (Fin M) ℂ) | Unbalanced Θ Λ' piv (w x.1) x.2} =
        ⋃ x : Λ, ⋃ _ : x.1 ∈ Λ' ∧ x ∉ piv, ⋃ a : Fin M,
          {y | ‖((y.2 x : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ fun b => w y.1 (x, b)) a‖ <
            (Θ ^ 20)⁻¹ * M8.siteRowNorm (w y.1) x} := by
      ext y
      simp only [Unbalanced, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [e]
    refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun a => ?_
    refine measurableSet_lt (Measurable.norm ?_) (measurable_const.mul
      ((measurable_siteRowNorm hw x).comp measurable_fst))
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul ?_ ((hw (x, b)).comp measurable_fst)
    have hc : Measurable fun V : Λ → Matrix.unitaryGroup (Fin M) ℂ => (V x : Matrix (Fin M) (Fin M) ℂ) b a :=
      (measurable_pi_apply a).comp ((measurable_pi_apply b).comp
        (measurable_subtype_coe.comp (measurable_pi_apply x)))
    exact continuous_star.measurable.comp (hc.comp measurable_snd)
  rw [Measure.prod_apply hm]
  refine (lintegral_mono fun g => ?_).trans (b := ∫⁻ _, ENNReal.ofReal (1 / 4) ∂γ) (by simp)
  exact measure_unbalanced_le hΘ hΛ piv (w g) h1 hM hbal

lemma half_le_of_compl_subset {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F A B : Set X} (h : Fᶜ ⊆ A ∪ B) (hA : μ A ≤ ENNReal.ofReal (1 / 4)) (hB : μ B ≤ ENNReal.ofReal (1 / 4)) :
    ENNReal.ofReal (1 / 2) ≤ μ F := by
  have hFc : μ Fᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have htot : (1 : ℝ≥0∞) ≤ μ F + ENNReal.ofReal (1 / 2) := by
    refine le_trans ?_ (add_le_add le_rfl hFc)
    have h1 := measure_union_le (μ := μ) F Fᶜ
    rwa [Set.union_compl_self, measure_univ] at h1
  have e : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [e] at htot
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 htot

/-- **Step 2**: the good sites, and the auxiliary rows fail with probability at most `1/4`. -/
lemma exists_good_sites (clip : QD.M5Clipping.Stmt) {ctr Ctr Cη CD D Θ E η : ℝ} (hctr : 0 < ctr)
    (hCtr : 0 < Ctr) (hL : LargeFacts ctr Ctr Cη CD D Θ) (hη : 0 < η) (hηe : η⁻¹ ≤ Real.exp (Cη * Θ))
    (hM : 0 < M) (hp : (p : ℝ) ≤ Θ ^ (0.003 : ℝ)) {Λ' Λ'₀ : Finset (Fin 3 → ℤ)} (hΛ : Λ' ⊆ Λ) (h0 : Λ'₀ ⊆ Λ')
    (hNM : (Λ'.card : ℝ) * M ≤ Θ ^ (3.2 : ℝ)) (hlow : Θ ^ (0.8 : ℝ) ≤ Λ'.card)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hstart : M8.StartEstimate ctr Ctr Θ E η Λ' H)
    (𝓔₀ : Fin p → Λ × Fin M) (hE : Function.Injective 𝓔₀)
    (hres : ∀ i : Λ × Fin M, i.1.1 ∈ Λ'₀ → ∃ d : Fin p → ℂ,
      ∑ q, ‖(((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) q i -
        ∑ j, (((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) q (𝓔₀ j) * d j‖ ^ 2 ≤
          (1 + p) ^ 2 * Real.exp (-(Θ ^ (0.98 : ℝ)))) :
    ∃ (Ds : Finset Λ) (o : Λ → Fin M), 2 * M8.cMany ctr Ctr * Λ'.card ≤ Ds.card ∧
      (∀ x ∈ Ds, x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀) ∧
      stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)
        {g | ¬ GoodRows η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) 𝓔₀
          (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ')
          (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ'₀) Ds (fun x => (x, o x))
          (Real.exp ((11 + 2 * Cη) * Θ)) (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) ((Θ ^ 10)⁻¹) (auxRows g)} ≤
        ENNReal.ofReal (1 / 4) := by
  have hΘ1 := hL.one_le
  have hΘ : 0 < Θ := by linarith
  obtain ⟨hΦu, hIm⟩ := resolvent_facts hH E hη
  obtain ⟨U, R', hU, hR, hΦE⟩ := exists_isometry_factor _ hΦu 𝓔₀ hE
  have hpiv : (M8.pivotSites 𝓔₀).card ≤ p := Finset.card_image_le.trans (by simp)
  have h1 : √(p * (Ctr * ((M : ℝ) * Λ'.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ)))) ≤ ctr * M * Λ'.card / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (p : ℝ) * Ctr * Θ ^ (-(1 / 2 : ℝ)) ≤ ctr ^ 2 / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hCtr.le) (Real.rpow_nonneg hΘ.le _)).trans hL.clip
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((M : ℝ) * Λ'.card))
    calc (p : ℝ) * (Ctr * ((M : ℝ) * Λ'.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ)))
        = p * Ctr * Θ ^ (-(1 / 2 : ℝ)) * ((M : ℝ) * Λ'.card) ^ 2 := by ring
      _ ≤ ctr ^ 2 / 16 * ((M : ℝ) * Λ'.card) ^ 2 := h3
      _ = (ctr * M * Λ'.card / 4) ^ 2 := by ring
  have h2 : (p : ℝ) ≤ ctr ^ 2 / (16 * Ctr) * Λ'.card :=
    hp.trans (hL.piv.trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
  obtain ⟨Ds, o, hD1, hD2, hD3⟩ := exists_dense_sites clip hctr hCtr hM hΛ hstart _ hIm U hU _ hpiv h1 h2
  refine ⟨Ds, o, hD1, hD2, ?_⟩
  obtain ⟨U2, hQ1, hQ2⟩ := exists_unitary_extension U hU
  have hc1 : ((Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ').card : ℝ) ≤ Θ ^ (3.2 : ℝ) := by
    rw [card_coords hΛ]
    exact_mod_cast hNM
  have hc2 : ((Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ'₀).card : ℝ) ≤ Θ ^ (3.2 : ℝ) := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) hc1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h0 hi
  have hσ : 0 < √(ctr / (5 * Θ)) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : √(ctr / (5 * Θ)) ^ 2 = ctr / (5 * Θ) := Real.sq_sqrt (by positivity)
  refine (measure_not_goodRows (η := η) (G := matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) (E := 𝓔₀) (U := U)
    (R' := R') hR hU hΦE _ _ Ds (fun x => (x, o x)) (T := Θ ^ 9) (s := (Θ ^ 6)⁻¹) (τ₁ := Real.exp ((11 + 2 * Cη) * Θ))
    (τ₂ := Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) (r := (Θ ^ 10)⁻¹) (σ := √(ctr / (5 * Θ)))
    (by positivity) (by positivity) (Real.exp_pos _) (Real.exp_pos _) hσ (by positivity)
    (fun x hx => hσ2.le.trans (hD3 x hx))).trans ?_
  refine rows_numeric (p := p) hL hηe hp
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ η⁻¹ fun i _ => ?_).trans ?_
    · exact (sum_normSq_orth U U2 hQ1 hQ2 _).2.trans (sum_normSq_resolvent_col hH E hη i)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc1 (inv_nonneg.2 hη.le)
  · refine (Finset.sum_le_card_nsmul _ _ ((1 + p) ^ 2 * Real.exp (-(Θ ^ (0.98 : ℝ)))) fun i hi => ?_).trans ?_
    · obtain ⟨d, hd⟩ := hres i (Finset.mem_filter.1 hi).2
      exact (sum_normSq_orth_col_le U U2 hQ1 hQ2 _ 𝓔₀ R' hΦE i d).trans hd
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)

/-- **Steps 2 and 3**: a matrix with the starting estimate and (13.38) for the list `E` is moved into the event of
Lemma 13.13 with probability at least `1/2`. -/
lemma half_le_measure_transport (clip : QD.M5Clipping.Stmt) {ctr Ctr Cη CD D Θ E η : ℝ} (hctr : 0 < ctr)
    (hCtr : 0 < Ctr) (hL : LargeFacts ctr Ctr Cη CD D Θ) (hη : 0 < η) (hηe : η⁻¹ ≤ Real.exp (Cη * Θ))
    (hM : 0 < M) (hMΘ : (M : ℝ) ≤ Θ ^ (0.001 : ℝ)) (hp : (p : ℝ) ≤ Θ ^ (0.003 : ℝ))
    {Λ' Λ'₀ : Finset (Fin 3 → ℤ)} (hΛ : Λ' ⊆ Λ) (h0 : Λ'₀ ⊆ Λ') (hcard : (Λ'.card : ℝ) ≤ Θ ^ (3.15 : ℝ))
    (hlow : Θ ^ (0.8 : ℝ) ≤ Λ'.card) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hstart : M8.StartEstimate ctr Ctr Θ E η Λ' H) (𝓔₀ : Fin p → Λ × Fin M) (hE : Function.Injective 𝓔₀)
    (hE0 : ∀ i, (𝓔₀ i).1.1 ∈ Λ'₀)
    (hres : ∀ i : Λ × Fin M, i.1.1 ∈ Λ'₀ → ∃ d : Fin p → ℂ,
      ∑ q, ‖(((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) q i -
        ∑ j, (((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) q (𝓔₀ j) * d j‖ ^ 2 ≤
          (1 + p) ^ 2 * Real.exp (-(Θ ^ (0.98 : ℝ)))) :
    ENNReal.ofReal (1 / 2) ≤
      ((stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)).prod (Measure.pi fun _ : Λ => haarU M))
        {x | (blockU (siteRot (M8.pivotSites 𝓔₀) x.2) * H * (blockU (siteRot (M8.pivotSites 𝓔₀) x.2))ᴴ,
          auxRows x.1 * (blockU (siteRot (M8.pivotSites 𝓔₀) x.2))ᴴ) ∈
            transportSet η E Θ ctr Ctr CD (11 + 2 * Cη) Λ' Λ'₀} := by
  have hΘ1 := hL.one_le
  have hΘ : 0 < Θ := by linarith
  have hNM : (Λ'.card : ℝ) * M ≤ Θ ^ (3.2 : ℝ) := by
    refine (mul_le_mul hcard hMΘ (Nat.cast_nonneg _) (Real.rpow_nonneg hΘ.le _)).trans ?_
    rw [← Real.rpow_add hΘ]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
  obtain ⟨Ds, o, hD1, hD2, hbad⟩ :=
    exists_good_sites clip hctr hCtr hL hη hηe hM hp hΛ h0 hNM hlow hH hstart 𝓔₀ hE hres
  have : IsProbabilityMeasure (stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)) :=
    isProbabilityMeasure_stdGaussianVec
  have hwm : ∀ i, Measurable fun g : (Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ =>
      M8.interpRow η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) (auxRows g) 𝓔₀ i := fun i => by
    exact measurable_interpRow_apply
      (G := fun _ : (Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ => matResolvent H ((E : ℂ) + Complex.I * (η : ℂ)))
      (A := fun g => auxRows g) (fun _ _ => measurable_const)
      (fun a b => (continuous_cg_apply (a, b)).measurable) η 𝓔₀ i
  have hunb := unbalanced_prod_le (stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)) hΘ hΛ
    (M8.pivotSites 𝓔₀) (fun g => M8.interpRow η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) (auxRows g) 𝓔₀)
    hwm hNM hMΘ hL.bal
  refine half_le_of_compl_subset _ (A := {g | ¬ GoodRows η (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) 𝓔₀
      (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ')
      (Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ'₀) Ds (fun x => (x, o x))
      (Real.exp ((11 + 2 * Cη) * Θ)) (Real.exp (-(0.4 * Θ ^ (0.98 : ℝ)))) ((Θ ^ 10)⁻¹) (auxRows g)} ×ˢ
      Set.univ) (fun x hx => ?_) ?_ hunb
  · by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨hgood, hbal⟩ := hc
    refine hx (mem_transportSet_of_good hL hH hη rfl 𝓔₀ hE hE0 Ds o hD1 hD2 x.1 x.2 ?_ hbal)
    by_contra h
    exact hgood ⟨h, Set.mem_univ _⟩
  · rw [Measure.prod_prod, measure_univ, mul_one]
    exact hbad

end QD.M8Corner
