module

public import QD.Proofs.M8Corner.Half
public import QD.Proofs.M8Corner.Law
public import QD.Lib.OrientedBox

/-!
# Lemma 13.14, step 3: averaging over the rotations, and the sizes of the cubes (proof of Lemma 13.14)

The bound of Lemma 13.13 for a fixed matrix of auxiliary rows is a bound for the Gaussian input; averaging it over the
rows and the rotations bounds the probability of the bad matrices for one list.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexConjugate ComplexOrder

namespace QD.M8Corner

variable {Λ : Finset (Fin 3 → ℤ)} {M p : ℕ}

/-- The rows-and-rotations average of the transport bound, for one list `𝓔₀`. -/
lemma prod_transport_le (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (piv : Finset Λ)
    (TE : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)) (hTE : MeasurableSet TE)
    {δ : ℝ≥0∞}
    (h : ∀ A, stdGaussianVec (CubeDirection Λ M) {h | (QD.Lib.M6Path.input (walkMatrix c Λ) h, A) ∈ TE} ≤ δ) :
    MeasurableSet {y : (CubeDirection Λ M → ℝ) ×
        (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) |
      (blockU (siteRot piv y.2.2) * QD.Lib.M6Path.input (walkMatrix c Λ) y.1 * (blockU (siteRot piv y.2.2))ᴴ,
        auxRows y.2.1 * (blockU (siteRot piv y.2.2))ᴴ) ∈ TE} ∧
    ((stdGaussianVec (CubeDirection Λ M)).prod
        ((stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)).prod (Measure.pi fun _ : Λ => haarU M)))
      {y | (blockU (siteRot piv y.2.2) * QD.Lib.M6Path.input (walkMatrix c Λ) y.1 * (blockU (siteRot piv y.2.2))ᴴ,
        auxRows y.2.1 * (blockU (siteRot piv y.2.2))ᴴ) ∈ TE} ≤ δ := by
  have : IsProbabilityMeasure (stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)) :=
    isProbabilityMeasure_stdGaussianVec
  have : IsProbabilityMeasure (stdGaussianVec (CubeDirection Λ M)) := isProbabilityMeasure_stdGaussianVec
  have hB : ∀ a b, Measurable fun y : (CubeDirection Λ M → ℝ) ×
      (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) =>
      blockU (siteRot piv y.2.2) a b := by
    intro a b
    unfold blockU siteRot
    simp only [Matrix.of_apply]
    by_cases hab : a.1 = b.1
    swap
    · simp only [ite_eq_right hab]
      exact measurable_const
    simp only [ite_eq_left hab]
    by_cases hp : a.1 ∈ piv
    · simp only [ite_eq_left hp]
      exact measurable_const
    simp only [ite_eq_right hp, Matrix.transpose_apply]
    exact (measurable_pi_apply a.2).comp ((measurable_pi_apply b.2).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply a.1).comp (measurable_snd.comp measurable_snd))))
  have hBs : ∀ a b, Measurable fun y : (CubeDirection Λ M → ℝ) ×
      (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) =>
      (blockU (siteRot piv y.2.2))ᴴ a b := fun a b => by
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp (hB b a)
  have hI : ∀ a b, Measurable fun y : (CubeDirection Λ M → ℝ) ×
      (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) =>
      QD.Lib.M6Path.input (walkMatrix c Λ) y.1 a b := fun a b =>
    (((QD.Lib.M6Path.continuous_input (walkMatrix c Λ)).matrix_elem a b).measurable).comp measurable_fst
  have hA : ∀ a b, Measurable fun y : (CubeDirection Λ M → ℝ) ×
      (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) =>
      auxRows y.2.1 a b := fun a b =>
    (continuous_cg_apply (a, b)).measurable.comp (measurable_fst.comp measurable_snd)
  have hm : MeasurableSet {y : (CubeDirection Λ M → ℝ) ×
        (((Fin (p + 1) × (Λ × Fin M)) × Bool → ℝ) × (Λ → Matrix.unitaryGroup (Fin M) ℂ)) |
      (blockU (siteRot piv y.2.2) * QD.Lib.M6Path.input (walkMatrix c Λ) y.1 * (blockU (siteRot piv y.2.2))ᴴ,
        auxRows y.2.1 * (blockU (siteRot piv y.2.2))ᴴ) ∈ TE} := by
    refine (Measurable.prodMk ?_ ?_) hTE
    · refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      exact measurable_mul_apply (fun i j => measurable_mul_apply hB hI i j) hBs a b
    · refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      exact measurable_mul_apply hA hBs a b
  refine ⟨hm, ?_⟩
  rw [Measure.prod_apply_symm hm]
  refine (lintegral_mono fun x => ?_).trans (b := ∫⁻ _, δ ∂((stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)).prod
    (Measure.pi fun _ : Λ => haarU M))) (by simp)
  have hE : MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ |
      (H, auxRows x.1 * (blockU (siteRot piv x.2))ᴴ) ∈ TE} := measurable_prodMk_right hTE
  have e := map_input_conj c hc hdeg (blockU (siteRot piv x.2))
    (blockU_mul_conjTranspose _ (siteRot_mul_conjTranspose _ x.2)) (blockU_eq_zero _) hE
  exact e.le.trans (h _)

/-- Markov: if every bad point is moved into `F` with probability at least `1/2`, the bad set has at most twice the mass
of `F`. -/
lemma measure_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SFinite ν] {F : Set (X × Y)} (hF : MeasurableSet F) {bad : Set X}
    (h : ∀ x ∈ bad, ENNReal.ofReal (1 / 2) ≤ ν (Prod.mk x ⁻¹' F)) {δ : ℝ} (hF' : (μ.prod ν) F ≤ ENNReal.ofReal δ) :
    μ bad ≤ ENNReal.ofReal (2 * δ) := by
  have h1 : ENNReal.ofReal (1 / 2) * μ bad ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ hF'
    rw [Measure.prod_apply hF]
    have h2 := mul_meas_ge_le_lintegral₀ (μ := μ) (measurable_measure_prodMk_left (ν := ν) hF).aemeasurable
      (ENNReal.ofReal (1 / 2))
    exact (mul_le_mul' le_rfl (measure_mono h)).trans h2
  have e : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc μ bad = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * μ bad) := by rw [← mul_assoc, e, one_mul]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (2 * δ) := (ENNReal.ofReal_mul (by norm_num)).symm

/-! ### The cubes -/

/-- A box with inward directions contains a full edge. -/
lemma le_card_orientedBox (c : Fin 3 → ℤ) {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (len : ℕ) :
    len ≤ (M8.orientedBox c ε 0 len).card := by
  set f : ℕ → Fin 3 → ℤ := fun t i => c i + ε i * (((0 : Fin 3 → ℕ) i + (if i = 0 then t else 0) : ℕ) : ℤ) with hf
  have hinj : Function.Injective f := by
    intro s t h
    have h0 := congrFun h 0
    simp only [hf, Pi.zero_apply, zero_add, ite_true] at h0
    have h1 : ε 0 ≠ 0 := by rcases hε 0 with h | h <;> omega
    exact_mod_cast mul_left_cancel₀ h1 (add_left_cancel h0)
  have hsub : (Finset.range len).image f ⊆ M8.orientedBox c ε 0 len := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨fun i => if i = 0 then t else 0, Fintype.mem_piFinset.2 fun i => ?_, rfl⟩
    have := Finset.mem_range.1 ht
    refine Finset.mem_range.2 ?_
    split_ifs <;> omega
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at h

/-- The sizes of `Λ'` and `Λ'₀`. -/
lemma cube_sizes (corner : Fin 3 → ℤ) {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ : ℝ} (hΘ : 1 ≤ Θ)
    (hside : Θ ^ (0.8 : ℝ) + Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (0.9 : ℝ)) :
    M8.cornerSubcube corner ε Θ ⊆ M8.countCube corner ε Θ ∧
      ((M8.countCube corner ε Θ).card : ℝ) ≤ Θ ^ (3.15 : ℝ) ∧
      Θ ^ (0.8 : ℝ) ≤ (M8.cornerSubcube corner ε Θ).card := by
  have hΘ0 : 0 < Θ := by linarith
  set k := M8.cellSide Θ with hk
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using Real.one_le_rpow hΘ (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkle : (k : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hΘ0.le _)
  have hfl : ∀ e : ℝ, ((k * ⌊Θ ^ e / (k : ℝ)⌋₊ : ℕ) : ℝ) ≤ Θ ^ e := by
    intro e
    have h := Nat.floor_le (show 0 ≤ Θ ^ e / (k : ℝ) by positivity)
    rw [le_div_iff₀ hk0] at h
    push_cast
    linarith
  have h2 : ((M8.countCubeSide Θ : ℕ) : ℝ) ≤ Θ ^ (1.05 : ℝ) := hfl 1.05
  refine ⟨?_, ?_, ?_⟩
  · refine QD.Lib.OrientedBox.orientedBox_subset_orientedBox _ _ (fun _ => le_rfl) fun _ => ?_
    refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.floor_le_floor ?_)) _
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΘ (by norm_num)) hk0.le
  · have h1 : (M8.countCube corner ε Θ).card ≤ M8.countCubeSide Θ ^ 3 := QD.Lib.card_orientedBox_le _ _ _ _
    have h3 : ((M8.countCube corner ε Θ).card : ℝ) ≤ (Θ ^ (1.05 : ℝ)) ^ 3 :=
      (Nat.cast_le.2 h1).trans (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3)
    refine h3.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ0.le]
    norm_num
  · have h1 : k * ⌊Θ ^ (0.90 : ℝ) / (k : ℝ)⌋₊ ≤ (M8.cornerSubcube corner ε Θ).card :=
      le_card_orientedBox corner hε _
    refine le_trans ?_ (Nat.cast_le.2 h1)
    have h3 := Nat.lt_floor_add_one (Θ ^ (0.90 : ℝ) / (k : ℝ))
    rw [div_lt_iff₀ hk0] at h3
    have e : (0.90 : ℝ) = 0.9 := by norm_num
    rw [e] at h3 ⊢
    push_cast
    nlinarith

end QD.M8Corner
