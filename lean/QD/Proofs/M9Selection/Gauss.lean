module

public import QD.Defs.M5.Gaussian
public import QD.Lib.Direction
public import QD.Lib.RangeOne
public import QD.Lib.CoordLaw
public import QD.Statements.Background.GaussianIsoperimetry

/-!
# Lemma 14.6: `H^Λ_s = L ξ` with a standard Gaussian vector, and the Gaussian isoperimetric step

proof of Lemma 14.6: "Write `H = Lξ` with a standard Gaussian vector `ξ` and a linear map `L` into the Hermitian matrices
of range one. The Gaussian directions are orthogonal … The set of `ξ` for which `Lξ` passes the strict inequalities has probability
greater than `1/4` … Outside probability `e^{-4u}` there is therefore `ζ` with `|ζ| ≤ 1 + √(8u)` such that `H - Lζ` passes the
strict inequalities."

The set of passing `ξ` is enlarged to the `ε`-neighbourhood of the set `T` of passing matrices, which is open: no measurability of
`T` is needed. The later change of the input (Proposition 12.3) absorbs `ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M9Selection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The linear map `L ξ = ∑_ι √s ξ_ι V_ι` of the Gaussian directions of the cube. -/
noncomputable def noise (S : Matrix Λ Λ ℝ) (s : ℝ≥0) (ξ : CubeDirection Λ M → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι : CubeDirection Λ M, ((√(s : ℝ) * ξ ι : ℝ) : ℂ) • direction S ι

lemma noise_sub (S : Matrix Λ Λ ℝ) (s : ℝ≥0) (ξ ζ : CubeDirection Λ M → ℝ) :
    noise S s (ξ - ζ) = noise S s ξ - noise S s ζ := by
  unfold noise
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Pi.sub_apply, mul_sub, Complex.ofReal_sub, sub_smul]

lemma continuous_noise (S : Matrix Λ Λ ℝ) (s : ℝ≥0) :
    Continuous (noise S s : (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  unfold noise
  refine continuous_finsetSum _ fun ι _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply ι))).smul continuous_const

lemma isHermitian_noise (S : Matrix Λ Λ ℝ) (s : ℝ≥0) (ξ : CubeDirection Λ M → ℝ) : (noise S s ξ).IsHermitian := by
  refine isSelfAdjoint_sum _ fun ι _ => ?_
  exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (QD.Lib.Direction.isHermitian_direction S ι)

lemma isRangeOne_noise (S : Matrix Λ Λ ℝ) (s : ℝ≥0) (ξ : CubeDirection Λ M → ℝ) : IsRangeOne (noise S s ξ) :=
  QD.Lib.RangeOne.isRangeOne_sum_direction S _

/-- The directions are orthogonal with squared Hilbert–Schmidt norms at most `1/M`, so `‖L ξ‖_HS ≤ |ξ|`. -/
lemma sum_norm_sq_noise (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y ≤ 1) (s : ℝ≥0) (hs : s ≤ 1)
    (ξ : CubeDirection Λ M → ℝ) : ∑ p, ∑ q, ‖noise S s ξ p q‖ ^ 2 ≤ ∑ ι, ξ ι ^ 2 := by
  set c : CubeDirection Λ M → ℝ := fun ι => √(s : ℝ) * ξ ι with hc
  have hZ : noise S s ξ = ∑ ι : CubeDirection Λ M, ((c ι : ℝ) : ℂ) • direction S ι := rfl
  -- the sum of the squared moduli is the trace of the square
  have hT : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, A.IsHermitian →
      (A * A).trace = ((∑ p, ∑ q, ‖A p q‖ ^ 2 : ℝ) : ℂ) := by
    intro A hA
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← hA.apply q p, Complex.star_def, Complex.mul_conj']
  have hsq : ∀ ι : CubeDirection Λ M, ∑ p, ∑ q, ‖direction S ι p q‖ ^ 2 ≤ 1 := by
    intro ι
    have h1 := QD.Lib.Direction.hsNorm_direction_sq S hS hS1 ι
    rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    refine h1.trans ?_
    rcases Nat.eq_zero_or_pos M with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  have horth : (noise S s ξ * noise S s ξ).trace =
      ((∑ ι, c ι ^ 2 * ∑ p, ∑ q, ‖direction S ι p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZ, Finset.sum_mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Matrix.trace_sum, Finset.sum_eq_single ι]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        hT _ (QD.Lib.Direction.isHermitian_direction S ι), smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    · intro κ _ hκ
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        QD.Lib.Direction.trace_direction_mul_direction S ι κ hκ.symm, smul_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h := Complex.ofReal_injective ((hT _ (isHermitian_noise S s ξ)).symm.trans horth)
  rw [h]
  refine Finset.sum_le_sum fun ι _ => ?_
  have h2 : c ι ^ 2 ≤ ξ ι ^ 2 := by
    rw [hc]
    dsimp only
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg s)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hs)
  calc c ι ^ 2 * ∑ p, ∑ q, ‖direction S ι p q‖ ^ 2 ≤ c ι ^ 2 * 1 := mul_le_mul_of_nonneg_left (hsq ι) (sq_nonneg _)
    _ ≤ ξ ι ^ 2 := by rw [mul_one]; exact h2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- The standard Gaussian vector `ξ` with `H^Λ_s = L ξ`. -/
noncomputable def xi (Λ : Finset (Fin 3 → ℤ)) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    CubeDirection Λ M → ℝ :=
  fun ι => (√(s : ℝ))⁻¹ * W ι.toLattice s ω

lemma hermitianBM_eq_noise (S : Matrix Λ Λ ℝ) {s : ℝ≥0} (hs : 0 < s) (ω : Ω) :
    hermitianBM S W s ω = noise S s (xi Λ W s ω) := by
  have h : √(s : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hs)).ne'
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [xi, mul_inv_cancel_left₀ h]

lemma map_xi (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : 0 < s) :
    Measurable (xi Λ W s) ∧ P.map (xi Λ W s) = stdGaussianVec (CubeDirection Λ M) := by
  obtain ⟨hm, hlaw⟩ := QD.Lib.CoordLaw.map_coords (Λ := Λ) hW s
  set f : (CubeDirection Λ M → ℝ) → CubeDirection Λ M → ℝ := fun w ι => (√(s : ℝ))⁻¹ * w ι with hf
  have hfm : Measurable f := Measurable.of_eval fun ι => (measurable_pi_apply ι).const_mul _
  refine ⟨hfm.comp hm, ?_⟩
  have e : xi Λ W s = f ∘ fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω := rfl
  rw [e, ← Measure.map_map hfm hm, hlaw]
  have h1 : (gaussianReal 0 s).map (fun x => (√(s : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    change ((√(s : ℝ))⁻¹) ^ 2 * (s : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt (NNReal.coe_nonneg s), inv_mul_cancel₀]
    exact_mod_cast hs.ne'
  have hsf : ∀ _ι : CubeDirection Λ M, SigmaFinite ((gaussianReal 0 s).map fun x => (√(s : ℝ))⁻¹ * x) :=
    fun _ => by rw [h1]; infer_instance
  rw [hf, QD.Lib.CoordLaw.coordLaw, Measure.pi_map_pi (fun _ => (measurable_const_mul _).aemeasurable)]
  unfold stdGaussianVec
  rw [h1]

/-- **The isoperimetric step.** If `H^Λ_s` lies in the set `T` with probability greater than `1/4`, then outside probability
`e^{-4u}` there is `ζ` with `|ζ| ≤ 1 + √(8u)` such that `H^Λ_s - L ζ` lies within `ε` of `T`. -/
lemma prob_near (hG : QD.GaussianIsoperimetry.Stmt) (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) {s : ℝ≥0} (hs : 0 < s)
    (T : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) {ε : ℝ} (hε : 0 < ε) (hT : 1 / 4 < P {ω | hermitianBM S W s ω ∈ T})
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ¬ ∃ ζ : CubeDirection Λ M → ℝ, ∑ ι, ζ ι ^ 2 ≤ (1 + √(8 * u)) ^ 2 ∧
        ∃ H₁ ∈ T, ‖hermitianBM S W s ω - noise S s ζ - H₁‖ < ε} ≤ ENNReal.ofReal (Real.exp (-4 * u)) := by
  have hP : IsProbabilityMeasure P := hW.1
  obtain ⟨hxm, hlaw⟩ := map_xi (Λ := Λ) hW hs
  have hγ : IsProbabilityMeasure (stdGaussianVec (CubeDirection Λ M)) := by
    unfold stdGaussianVec
    infer_instance
  set A : Set (CubeDirection Λ M → ℝ) := {ξ | ∃ H₁ ∈ T, ‖noise S s ξ - H₁‖ < ε} with hA
  have hAo : IsOpen A := by
    have e : A = ⋃ H₁ ∈ T, {ξ | ‖noise S s ξ - H₁‖ < ε} := by
      ext ξ
      simp [hA]
    rw [e]
    exact isOpen_biUnion fun H₁ _ => isOpen_lt ((continuous_noise S s).sub continuous_const).norm continuous_const
  have hAγ : ENNReal.ofReal (1 / 4) < stdGaussianVec (CubeDirection Λ M) A := by
    have e4 : ENNReal.ofReal (1 / 4) = 1 / 4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [e4, ← hlaw, Measure.map_apply hxm hAo.measurableSet]
    refine hT.trans_le (measure_mono fun ω hω => ?_)
    refine ⟨_, hω, ?_⟩
    rw [hermitianBM_eq_noise S hs, sub_self, norm_zero]
    exact hε
  set N : Set (CubeDirection Λ M → ℝ) := {x | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < 1 + √(8 * u)} with hN
  have hNo : IsOpen N := by
    have e : N = ⋃ y ∈ A, {x | √(∑ i, (x i - y i) ^ 2) < 1 + √(8 * u)} := by
      ext x
      simp [hN]
    rw [e]
    refine isOpen_biUnion fun y _ => isOpen_lt ?_ continuous_const
    exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2).sqrt
  have hNγ : ENNReal.ofReal (1 - Real.exp (-(4 * u))) ≤ stdGaussianVec (CubeDirection Λ M) N :=
    hG.2 (CubeDirection Λ M) A hAo.measurableSet.nullMeasurableSet hAγ u hu
  have hNc : stdGaussianVec (CubeDirection Λ M) Nᶜ ≤ ENNReal.ofReal (Real.exp (-4 * u)) := by
    have hle : Real.exp (-(4 * u)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [prob_compl_eq_one_sub hNo.measurableSet]
    refine tsub_le_iff_left.2 ?_
    refine le_trans ?_ (add_le_add hNγ le_rfl)
    rw [show -4 * u = -(4 * u) by ring, ← ENNReal.ofReal_add (sub_nonneg.2 hle) (Real.exp_pos _).le,
      sub_add_cancel, ENNReal.ofReal_one]
  refine le_trans (measure_mono (t := xi Λ W s ⁻¹' Nᶜ) fun ω hω hmem => hω ?_) ?_
  · obtain ⟨y, ⟨H₁, hH₁, hlt⟩, hd⟩ := hmem
    refine ⟨xi Λ W s ω - y, ?_, H₁, hH₁, ?_⟩
    · have h0 : 0 ≤ ∑ i, (xi Λ W s ω i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd.le 2
      rw [Real.sq_sqrt h0] at h2
      exact h2
    · rw [hermitianBM_eq_noise S hs, noise_sub, sub_sub_cancel]
      exact hlt
  · rw [← Measure.map_apply hxm hNo.measurableSet.compl, hlaw]
    exact hNc

end QD.M9Selection
