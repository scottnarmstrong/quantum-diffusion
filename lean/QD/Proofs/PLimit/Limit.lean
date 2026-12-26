module

public import QD.Statements.M12.M12Recovery
public import QD.Proofs.PLimit.Facts
public import QD.Proofs.PLimit.Setup
public import QD.Lib.M6Path
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Proposition 17.2: the deterministic argument

From the facts at one `M` (`QD.PLimit.Facts`) and Lemma 17.4: two predictions of
the same observations are close (two events of positive total probability intersect); the consecutive estimate
(17.5); the limit and its rate; the estimate at two energies (17.7); two ratios `B` give the same limit.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ContDiff NNReal ENNReal InnerProductSpace

namespace QD.PLimit

open QD.Lib.BrownianProd

/-! ## Lengths -/

section Lengths

variable {M : ℕ} {B : ℝ}

lemma lengthJ_succ (j : ℕ) : lengthJ M B (j + 1) = lengthJ M B j ^ B := rfl

lemma two_le_lengthJ (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) (j : ℕ) : 2 ≤ lengthJ M B j :=
  h0.trans (QD.Lib.BulkInterval.lengthJ_zero_le (one_le_two.trans hB) j)

lemma lengthJ_zero_le' (hB : 2 ≤ B) (j : ℕ) : lengthJ M B 0 ≤ lengthJ M B j :=
  QD.Lib.BulkInterval.lengthJ_zero_le (one_le_two.trans hB) j

lemma tendsto_lengthJ (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) : Tendsto (fun j => lengthJ M B j) atTop atTop := by
  have h : ∀ j : ℕ, (2 : ℝ) ^ j ≤ lengthJ M B j := by
    intro j
    induction j with
    | zero => simpa using one_le_two.trans h0
    | succ j ih =>
      have h2 := two_le_lengthJ hB h0 j
      have h3 : lengthJ M B j ^ (2 : ℝ) ≤ lengthJ M B j ^ B :=
        Real.rpow_le_rpow_of_exponent_le (one_le_two.trans h2) hB
      rw [Real.rpow_two] at h3
      rw [lengthJ_succ, pow_succ]
      refine le_trans ?_ h3
      rw [sq]
      exact mul_le_mul ih h2 zero_le_two (zero_le_two.trans h2)
  exact tendsto_atTop_mono h (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma tendsto_lengthJ_rpow_neg (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => lengthJ M B j ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp (tendsto_lengthJ hB h0)

/-- `J_{j+1}^{-c} ≤ J_j^{-c} / 2`. -/
lemma lengthJ_succ_rpow_le (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) {c : ℝ} (hc : 0 < c) (hh : 2 ≤ lengthJ M B 0 ^ c)
    (j : ℕ) : lengthJ M B (j + 1) ^ (-c) ≤ lengthJ M B j ^ (-c) / 2 := by
  have hJ := two_le_lengthJ hB h0 j
  have hJ0 : 0 < lengthJ M B j := two_pos.trans_le hJ
  have h2 : 2 ≤ lengthJ M B j ^ c :=
    hh.trans (Real.rpow_le_rpow (zero_le_two.trans h0) (lengthJ_zero_le' hB j) hc.le)
  have h3 : lengthJ M B (j + 1) ^ (-c) ≤ lengthJ M B j ^ (-c) * lengthJ M B j ^ (-c) := by
    rw [lengthJ_succ, ← Real.rpow_mul hJ0.le, ← Real.rpow_add hJ0]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hJ) ?_
    have := mul_le_mul_of_nonneg_right hB hc.le
    linarith
  refine h3.trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hJ0.le _)
  rw [Real.rpow_neg hJ0.le]
  exact inv_anti₀ two_pos h2

/-- Every `t ≥ J_0` lies in a window `J_j ≤ t < J_j^B`. -/
lemma exists_lengthJ_bracket (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) {t : ℝ} (ht : lengthJ M B 0 ≤ t) :
    ∃ j, lengthJ M B j ≤ t ∧ t < lengthJ M B j ^ B := by
  classical
  have hex : ∃ n, t < lengthJ M B n := ((tendsto_lengthJ hB h0).eventually_gt_atTop t).exists
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact absurd this (not_lt.2 ht)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨j, not_lt.1 (Nat.find_min hex (hj ▸ Nat.lt_succ_self j)), ?_⟩
  have := Nat.find_spec hex
  rwa [hj] at this

end Lengths

/-! ## The range -/

section Range

variable {cstar ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ}

lemma quad_nonneg_of_range (hc : 0 ≤ cstar) (h : InCoeffRange cstar ρ a) (w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ quadForm a w := by
  refine le_trans (mul_nonneg (div_nonneg hc (by norm_num)) ?_) (h.2.2.2 w.ofLp).1
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma pos_of_range (h : InCoeffRange cstar ρ a) : 0 < ρ :=
  lt_of_lt_of_le one_half_pos h.1

/-- A matrix of the range has operator norm at most `1/2`. -/
lemma matOpNorm_le_of_range (hc : 0 ≤ cstar) (h : InCoeffRange cstar ρ a) : matOpNorm a ≤ 1 / 2 := by
  have hsym : (Matrix.toEuclideanCLM (𝕜 := ℝ) a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric := by
    have ha : a.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact h.2.2.1
    exact Matrix.isSymmetric_toEuclideanLin_iff.2 ha
  unfold matOpNorm
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsym]
  refine ciSup_le fun x => ?_
  have e : inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) a x) x = dotProduct x.ofLp (a *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have e2 : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h1 := h.2.2.2 x.ofLp
  have h0 : 0 ≤ dotProduct x.ofLp (a *ᵥ x.ofLp) := by
    refine le_trans (mul_nonneg (div_nonneg hc (by norm_num)) ?_) h1.1
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change |inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) a x) x / ‖x‖ ^ 2| ≤ 1 / 2
  rw [e, abs_div, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg ‖x‖)]
  refine div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) ?_
  rw [e2]
  exact h1.2

lemma matOpNorm_triangle (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm (X - Z) ≤ matOpNorm (X - Y) + matOpNorm (Y - Z) := by
  unfold matOpNorm
  simp only [map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma matOpNorm_sub_comm (X Y : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm (X - Y) = matOpNorm (Y - X) := by
  unfold matOpNorm
  simp only [map_sub]
  exact norm_sub_rev _ _

lemma eq_of_matOpNorm_sub_le_zero {X Y : Matrix (Fin 3) (Fin 3) ℝ} (h : matOpNorm (X - Y) ≤ 0) : X = Y := by
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (X - Y) = 0 := norm_le_zero_iff.1 h
  exact sub_eq_zero.1 ((map_eq_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).injective).1 h0)

/-- The inverse of `toEuclideanCLM` is continuous. -/
lemma continuous_ofCLM : Continuous fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).symm T :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).symm.toAlgEquiv.toLinearEquiv.toLinearMap

lemma tendsto_of_matOpNorm {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {X : Matrix (Fin 3) (Fin 3) ℝ} {d : ℕ → ℝ}
    (h : ∀ j, matOpNorm (A j - X) ≤ d j) (hd : Tendsto d atTop (𝓝 0)) : Tendsto A atTop (𝓝 X) := by
  have h1 : Tendsto (fun j => Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)) atTop (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) X)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hd)
    rw [← map_sub]
    exact h j
  have h2 := (continuous_ofCLM.tendsto _).comp h1
  simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using h2

end Range

/-! ## The recovery and the predictions -/

/-- The conclusion of Lemma 17.4 for the profile `f₀`, the radius `R` and the constant `CR`. -/
def Rec (cstar v₀ : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (R CR : ℝ) : Prop :=
  ∀ v : ℝ, v₀ ≤ v → v ≤ 1 →
  ∀ (ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ), InCoeffRange cstar ρ a → InCoeffRange cstar ρ' a' →
    (∀ k : Fin 7, Integrable (fun ξ' => responseSymbol v ρ a (packetFrequency k + R⁻¹ • ξ') *
        ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2)) ∧
    |ρ - ρ'| + matOpNorm (a - a') ≤
      CR * ⨆ k : Fin 7, |packetAverage v f₀ R ρ a (packetFrequency k) - packetAverage v f₀ R ρ' a' (packetFrequency k)|

lemma Rec.le {cstar v₀ R CR v ρ ρ' ε : ℝ} {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : Rec cstar v₀ f₀ R CR) (hCR : 0 ≤ CR) (hv : v₀ ≤ v) (hv1 : v ≤ 1) (hr : InCoeffRange cstar ρ a)
    (hr' : InCoeffRange cstar ρ' a')
    (hε : ∀ k : Fin 7, |packetAverage v f₀ R ρ a (packetFrequency k) -
      packetAverage v f₀ R ρ' a' (packetFrequency k)| ≤ ε) : matOpNorm (a - a') + |ρ - ρ'| ≤ CR * ε := by
  rw [add_comm]
  exact (h v hv hv1 ρ ρ' a a' hr hr').2.trans (mul_le_mul_of_nonneg_left (ciSup_le hε) hCR)

lemma integrable_fourier_sq {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) : Integrable fun ξ => ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2 := by
  have hc : HasCompactSupport f₀ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    (isClosed_tsupport f₀) hs
  have hg : ContDiff ℝ ∞ fun x => (f₀ x : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport fun x => (f₀ x : ℂ) := hc.comp_left Complex.ofReal_zero
  set F : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hgc.toSchwartzMap hg with hF
  set G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := FourierTransform.fourier F with hG
  have hGi : Integrable fun w => ‖G w‖ ^ 2 := by
    have h0 := SchwartzMap.norm_le_seminorm ℝ G
    refine (G.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) G)).mono'
      (G.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (h0 w) (norm_nonneg _)
  refine (hGi.comp_smul (R := (2 * Real.pi)⁻¹) (inv_ne_zero Real.two_pi_pos.ne')).congr
    (Eventually.of_forall fun ξ => ?_)
  have e : fourierR3 (fun x => (f₀ x : ℂ)) ξ = G ((2 * Real.pi)⁻¹ • ξ) := by
    rw [QD.Lib.DecayingSolution.fourierR3_eq, hG, SchwartzMap.fourier_coe]
    rfl
  simp only [e]

/-- The constant `(2π)^{-3} ‖f̂₀‖²`. -/
noncomputable def weight (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-3 : ℤ) * ∫ ξ, ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ‖ ^ 2

lemma weight_nonneg (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : 0 ≤ weight f₀ :=
  mul_nonneg (zpow_nonneg Real.two_pi_pos.le _) (integral_nonneg fun _ => sq_nonneg _)

lemma abs_responseSymbol_sub_le {v v' ρ : ℝ} (hv : 0 < v) (hv' : 0 < v') (hρ : 0 < ρ) {a : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ w, 0 ≤ quadForm a w) (ξ : EuclideanSpace ℝ (Fin 3)) :
    |responseSymbol v ρ a ξ - responseSymbol v' ρ a ξ| ≤ ρ * |v - v'| := by
  have hq : 0 ≤ quadForm a ξ := ha ξ
  have e : ∀ u : ℝ, responseSymbol u ρ a ξ = ρ ^ 2 / (quadForm a ξ + ρ / u) := fun u => rfl
  rw [e, e]
  set q := quadForm a ξ
  set d := q + ρ / v with hd
  set d' := q + ρ / v' with hd'
  have hdv : ρ / v ≤ d := le_add_of_nonneg_left hq
  have hdv' : ρ / v' ≤ d' := le_add_of_nonneg_left hq
  have hd0 : 0 < d := (div_pos hρ hv).trans_le hdv
  have hd0' : 0 < d' := (div_pos hρ hv').trans_le hdv'
  have e2 : ρ ^ 2 / d - ρ ^ 2 / d' = ρ ^ 3 * (v - v') / (v * v' * (d * d')) := by
    have h : d' - d = ρ * (v - v') / (v * v') := by
      rw [hd, hd']
      field_simp
      ring
    rw [div_sub_div _ _ hd0.ne' hd0'.ne', show ρ ^ 2 * d' - d * ρ ^ 2 = ρ ^ 2 * (d' - d) by ring, h]
    field_simp
  have h3 : ρ ^ 2 ≤ v * v' * (d * d') := by
    have h1 : ρ ≤ v * d := by
      rwa [div_le_iff₀ hv, mul_comm] at hdv
    have h2 : ρ ≤ v' * d' := by
      rwa [div_le_iff₀ hv', mul_comm] at hdv'
    calc ρ ^ 2 = ρ * ρ := sq ρ
      _ ≤ (v * d) * (v' * d') := mul_le_mul h1 h2 hρ.le (hρ.le.trans h1)
      _ = v * v' * (d * d') := by ring
  have hden : 0 < v * v' * (d * d') := mul_pos (mul_pos hv hv') (mul_pos hd0 hd0')
  rw [e2, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hρ.le 3), abs_of_pos hden, div_le_iff₀ hden]
  calc ρ ^ 3 * |v - v'| = ρ * |v - v'| * ρ ^ 2 := by ring
    _ ≤ ρ * |v - v'| * (v * v' * (d * d')) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hρ.le (abs_nonneg _))

/-- The change of the prediction with `v_*`. -/
lemma abs_packetAverage_sub_le {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {v v' ρ R : ℝ} (hv : 0 < v) (hv' : 0 < v') (hρ : 0 < ρ)
    {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) (ξ : EuclideanSpace ℝ (Fin 3))
    (hi : Integrable fun ξ' => responseSymbol v ρ a (ξ + R⁻¹ • ξ') * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2)
    (hi' : Integrable fun ξ' => responseSymbol v' ρ a (ξ + R⁻¹ • ξ') * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2) :
    |packetAverage v f₀ R ρ a ξ - packetAverage v' f₀ R ρ a ξ| ≤ ρ * |v - v'| * weight f₀ := by
  have h2π : (0 : ℝ) ≤ (2 * Real.pi) ^ (-3 : ℤ) := zpow_nonneg Real.two_pi_pos.le _
  unfold packetAverage weight
  rw [← mul_sub, ← integral_sub hi hi', abs_mul, abs_of_nonneg h2π, ← mul_assoc (ρ * |v - v'|),
    mul_comm (ρ * |v - v'|), mul_assoc, ← integral_const_mul (ρ * |v - v'|)]
  refine mul_le_mul_of_nonneg_left ?_ h2π
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_fourier_sq hf hs).const_mul _)
    (Eventually.of_forall fun ξ' => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)]
  exact mul_le_mul_of_nonneg_right (abs_responseSymbol_sub_le hv hv' hρ ha _) (sq_nonneg _)

/-! ## Two predictions of the same observations -/

/-- A choice of upper solutions at `(s, z)`. -/
noncomputable def solAt (M : ℕ) (s : ℝ) (z : ℂ) : UpperSolMap M :=
  fun c Λ H' => Classical.epsilon fun g => IsUpperSolution H' (walkMatrix c Λ) s z g

lemma isUpperSolutionChoice_solAt (M : ℕ) (s : ℝ) (z : ℂ) : IsUpperSolutionChoice s z (solAt M s z) :=
  fun _ _ _ h => Classical.epsilon_spec h

section Close

variable {cstar lo hi R Cr c Cd Cr' c' Cd' B B' : ℝ} {M : ℕ} {μ : Measure Cond} {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **Two events intersect**: the predictions at `(E, j)` and `(E', j')` are within the errors of the two observations and the
change of the observation with the energy. -/
lemma packet_close [IsProbabilityMeasure μ] (hDX : QD.DX1Claim.Stmt)
    (F : Facts cstar lo hi f₀ R μ M B Cr c Cd) (F' : Facts cstar lo hi f₀ R μ M B' Cr' c' Cd')
    (hCd : 0 ≤ Cd) (hCd' : 0 ≤ Cd') (hc0 : 0 ≤ cstar) {K : ℝ}
    (hK : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3)
    {E E' : ℝ} (hE : E ∈ Set.Icc lo hi) (hE' : E' ∈ Set.Icc lo hi) (hv : 0 < vStarReal E) (hv' : 0 < vStarReal E')
    {j j' : ℕ} {r : ℝ} (h1 : lengthJ M B j ^ (200 : ℝ) ≤ r) (h2 : r ≤ lengthJ M B j ^ (200 * B))
    (h1' : lengthJ M B' j' ^ (200 : ℝ) ≤ r) (h2' : r ≤ lengthJ M B' j' ^ (200 * B'))
    {sol sol' : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol)
    (hsol' : IsUpperSolutionChoice (timeOf (lengthJ M B' j')) (auxParam E' (lengthJ M B' j')) sol')
    {A A' : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A)
    (hA' : IsCoeffMatrixJ (inputLaw μ) sol' E' (lengthJ M B' j') A') (k : Fin 7) :
    |packetAverage (vStarReal E) f₀ R (massJ (inputLaw μ) sol E (lengthJ M B j)) A (packetFrequency k) -
        packetAverage (vStarReal E') f₀ R (massJ (inputLaw μ) sol' E' (lengthJ M B' j')) A' (packetFrequency k)| ≤
      Cr * lengthJ M B j ^ (-c) + Cr' * lengthJ M B' j' ^ (-c') + 2 * K * r ^ 4 * |E - E'| := by
  have hr1 : lengthJ M B 0 ≤ r := by
    have hJ := two_le_lengthJ F.two_le_B F.two_le j
    refine (lengthJ_zero_le' F.two_le_B j).trans (le_trans ?_ h1)
    exact Real.self_le_rpow_of_one_le (one_le_two.trans hJ) (by norm_num)
  have hr0 : 0 < r := (two_pos.trans_le F.two_le).trans_le hr1
  have h1r : 1 ≤ r := one_le_two.trans (F.two_le.trans hr1)
  have h00 : lengthJ M B' 0 = lengthJ M B 0 := rfl
  obtain ⟨Ω, mΩ, P, ℱ, W, cr, hW, hcr, hlaw⟩ := exists_brownian_prod μ (LatticeDirection M)
  have hP : IsProbabilityMeasure P := hW.1
  set a₀ : Site := fun _ => -(((⌈r ^ 4⌉₊ : ℤ) + 1) / 2) with ha₀
  have hcent : IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊) := by
    refine ⟨a₀, rfl, fun i => ?_⟩
    set n : ℕ := ⌈r ^ 4⌉₊ with hn
    set m : ℤ := ((n : ℤ) + 1) / 2 with hm
    have hm1 : 2 * m ≤ (n : ℤ) + 1 := by omega
    have hm2 : (n : ℤ) ≤ 2 * m := by omega
    have hm1' : 2 * (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm1
    have hm2' : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm2
    have e : ((a₀ i : ℤ) : ℝ) = -(m : ℝ) := by
      rw [ha₀]
      push_cast
      rfl
    rw [e, Pi.zero_apply, Int.cast_zero, sub_zero, abs_le]
    constructor <;> linarith
  obtain ⟨sE, hsE⟩ := F.range E hE j sol hsol
  obtain ⟨sE', hsE'⟩ := F'.range E' hE' j' sol' hsol'
  have hR1 := hsE A hA
  have hR2 := hsE' A' hA'
  obtain ⟨bad, hbad, hgood⟩ := F.obs E hE j r a₀ h1 h2 hcent sol hsol A hA (quad_nonneg_of_range hc0 hR1)
    (pos_of_range hR1) hv Ω mΩ P ℱ W cr hW hcr hlaw
  obtain ⟨bad', hbad', hgood'⟩ := F'.obs E' hE' j' r a₀ h1' h2' hcent sol' hsol' A' hA' (quad_nonneg_of_range hc0 hR2)
    (pos_of_range hR2) hv' Ω mΩ P ℱ W cr hW hcr hlaw
  have hsmall : Cd * r ^ (-1 : ℝ) + Cd' * r ^ (-1 : ℝ) < 1 := by
    have h3 := F.prob_small
    have h4 : 2 * Cd' < lengthJ M B 0 := h00 ▸ F'.prob_small
    rw [Real.rpow_neg_one, ← add_mul, ← div_eq_mul_inv, div_lt_one hr0]
    linarith
  have hex : ∃ w, w ∉ bad ∪ bad' := by
    by_contra h
    push Not at h
    have huniv : bad ∪ bad' = Set.univ := Set.eq_univ_of_forall h
    have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Cd * r ^ (-1 : ℝ) + Cd' * r ^ (-1 : ℝ)) := by
      rw [← measure_univ (μ := P), ← huniv,
        ENNReal.ofReal_add (mul_nonneg hCd (Real.rpow_nonneg hr0.le _)) (mul_nonneg hCd' (Real.rpow_nonneg hr0.le _))]
      exact (measure_union_le _ _).trans (add_le_add hbad hbad')
    exact absurd h5 (not_le.2 (ENNReal.ofReal_lt_one.2 hsmall))
  obtain ⟨w, hw⟩ := hex
  rw [Set.mem_union, not_or] at hw
  have e1 := hgood w hw.1 k
  have e2 := hgood' w hw.2 k
  set H := hermitianBM (walkMatrix (cr w) (cube a₀ ⌈r ^ 4⌉₊)) W 1 w with hH
  have hherm : H.IsHermitian := QD.Lib.M6Path.isHermitian_input _ _
  have e3 := norm_obs_sub_obs_le hDX hherm hr0 k (hK (packetFrequency k) r h1r _) E E'
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  set P1 : ℂ := (packetAverage (vStarReal E) f₀ R (massJ (inputLaw μ) sol E (lengthJ M B j)) A
    (packetFrequency k) : ℂ)
  set P2 : ℂ := (packetAverage (vStarReal E') f₀ R (massJ (inputLaw μ) sol' E' (lengthJ M B' j')) A'
    (packetFrequency k) : ℂ)
  have e4 : P1 - P2 = -(obs H r f₀ R E k - P1) + (obs H r f₀ R E k - obs H r f₀ R E' k) +
      (obs H r f₀ R E' k - P2) := by ring
  rw [e4]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith only [e1, e2, e3]

end Close

/-! ## The consecutive estimate and the limit -/

section Limit

variable {cstar v₀ lo hi R CR Cr c Cd B : ℝ} {M : ℕ} {μ : Measure Cond} {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {K E : ℝ}

/-- **(17.5)**. -/
lemma consecutive [IsProbabilityMeasure μ] (hDX : QD.DX1Claim.Stmt) (F : Facts cstar lo hi f₀ R μ M B Cr c Cd)
    (hrec : Rec cstar v₀ f₀ R CR) (hCR : 0 ≤ CR) (hCr : 0 ≤ Cr) (hc : 0 < c) (hCd : 0 ≤ Cd) (hc0 : 0 ≤ cstar)
    (hK : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3)
    (hE : E ∈ Set.Icc lo hi) (hv : 0 < vStarReal E) (hv0 : v₀ ≤ vStarReal E) (hv1 : vStarReal E ≤ 1) (j : ℕ)
    {sol sol' : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol)
    (hsol' : IsUpperSolutionChoice (timeOf (lengthJ M B (j + 1))) (auxParam E (lengthJ M B (j + 1))) sol')
    {A A' : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A)
    (hA' : IsCoeffMatrixJ (inputLaw μ) sol' E (lengthJ M B (j + 1)) A') :
    matOpNorm (A - A') + |massJ (inputLaw μ) sol E (lengthJ M B j) - massJ (inputLaw μ) sol' E (lengthJ M B (j + 1))| ≤
      CR * (2 * Cr) * lengthJ M B j ^ (-c) := by
  have hB := F.two_le_B
  have hJ := two_le_lengthJ hB F.two_le j
  have hJ1 : 1 ≤ lengthJ M B j := one_le_two.trans hJ
  have hJ0 : 0 < lengthJ M B j := two_pos.trans_le hJ
  have h200 : lengthJ M B (j + 1) ^ (200 : ℝ) = lengthJ M B j ^ (200 * B) := by
    rw [lengthJ_succ, ← Real.rpow_mul hJ0.le, mul_comm]
  have hle : lengthJ M B j ^ (200 : ℝ) ≤ lengthJ M B j ^ (200 * B) :=
    Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have hle' : lengthJ M B j ^ (200 * B) ≤ lengthJ M B (j + 1) ^ (200 * B) := by
    refine Real.rpow_le_rpow hJ0.le ?_ (by linarith)
    rw [lengthJ_succ]
    exact Real.self_le_rpow_of_one_le hJ1 (one_le_two.trans hB)
  refine (hrec.le hCR hv0 hv1 ((F.range E hE j sol hsol).2 A hA) ((F.range E hE (j + 1) sol' hsol').2 A' hA')
    (ε := 2 * Cr * lengthJ M B j ^ (-c)) fun k => ?_).trans (le_of_eq (by ring))
  have h := packet_close hDX F F hCd hCd hc0 hK hE hE hv hv hle le_rfl (h200 ▸ le_rfl) (h200 ▸ hle') hsol hsol' hA hA' k
  have hdec : lengthJ M B (j + 1) ^ (-c) ≤ lengthJ M B j ^ (-c) := by
    refine (lengthJ_succ_rpow_le hB F.two_le hc F.halving j).trans (half_le_self (Real.rpow_nonneg hJ0.le _))
  rw [sub_self, abs_zero, mul_zero, add_zero] at h
  have := mul_le_mul_of_nonneg_left hdec hCr
  linarith

/-- **The limit** `(a_M, ρ_M)` at one energy, with its rate along every choice of upper solutions. -/
lemma exists_limit [IsProbabilityMeasure μ] (hDX : QD.DX1Claim.Stmt) (F : Facts cstar lo hi f₀ R μ M B Cr c Cd)
    (hrec : Rec cstar v₀ f₀ R CR) (hCR : 0 ≤ CR) (hCr : 0 ≤ Cr) (hc : 0 < c) (hCd : 0 ≤ Cd) (hc0 : 0 ≤ cstar)
    (hK : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3)
    (hE : E ∈ Set.Icc lo hi) (hv : 0 < vStarReal E) (hv0 : v₀ ≤ vStarReal E) (hv1 : vStarReal E ≤ 1) :
    ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), InCoeffRange cstar ρM aM ∧
      (∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
        IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
        IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        matOpNorm (A - aM) + |massJ (inputLaw μ) sol E (lengthJ M B j) - ρM| ≤
          3 * (CR * (2 * Cr)) * lengthJ M B j ^ (-c)) ∧
      IsCoeffLimit μ M B E aM ρM := by
  have hB := F.two_le_B
  set sol₀ : ℕ → UpperSolMap M := fun j => solAt M (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) with hsol₀
  have hs₀ : ∀ j, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) (sol₀ j) :=
    fun j => isUpperSolutionChoice_solAt _ _ _
  have hex : ∀ j, ∃ A, IsCoeffMatrixJ (inputLaw μ) (sol₀ j) E (lengthJ M B j) A :=
    fun j => (F.range E hE j _ (hs₀ j)).1
  choose A₀ hA₀ using hex
  set ρ₀ : ℕ → ℝ := fun j => massJ (inputLaw μ) (sol₀ j) E (lengthJ M B j) with hρ₀
  have hr₀ : ∀ j, InCoeffRange cstar (ρ₀ j) (A₀ j) := fun j => (F.range E hE j _ (hs₀ j)).2 _ (hA₀ j)
  set Cc : ℝ := CR * (2 * Cr) with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg hCR (mul_nonneg zero_le_two hCr)
  set d : ℕ → ℝ := fun j => Cc * lengthJ M B j ^ (-c) with hd
  have hJ0 : ∀ j, 0 < lengthJ M B j := fun j => two_pos.trans_le (two_le_lengthJ hB F.two_le j)
  have hd0 : ∀ j, 0 ≤ d j := fun j => mul_nonneg hCc0 (Real.rpow_nonneg (hJ0 j).le _)
  have hhalf : ∀ j, d (j + 1) ≤ d j / 2 := by
    intro j
    have := mul_le_mul_of_nonneg_left (lengthJ_succ_rpow_le hB F.two_le hc F.halving j) hCc0
    rw [← mul_div_assoc] at this
    exact this
  have hgeo : ∀ n m, d (n + m) ≤ d n * (1 / 2) ^ m := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      refine (hhalf (n + m)).trans ?_
      rw [pow_succ, ← mul_assoc]
      linarith
  have hsum : ∀ n, Summable fun m => d (n + m) := fun n =>
    Summable.of_nonneg_of_le (fun m => hd0 _) (hgeo n) (summable_geometric_two.mul_left _)
  have htsum : ∀ n, ∑' m, d (n + m) ≤ 2 * d n := by
    intro n
    refine ((hsum n).tsum_le_tsum (hgeo n) (summable_geometric_two.mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  set u : ℕ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) × ℝ := fun j =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ j), ρ₀ j) with hu
  have hstep : ∀ j, dist (u j) (u j.succ) ≤ d j := by
    intro j
    have h := consecutive hDX F hrec hCR hCr hc hCd hc0 hK hE hv hv0 hv1 j (hs₀ j) (hs₀ (j + 1)) (hA₀ j)
      (hA₀ (j + 1))
    rw [Prod.dist_eq]
    refine max_le (le_trans ?_ h) (le_trans ?_ h)
    · rw [hu, dist_eq_norm, ← map_sub]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [Real.dist_eq]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hsumd : Summable d := by simpa only [zero_add] using hsum 0
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hstep hsumd)
  set aM : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).symm L.1 with haM
  have htail : ∀ j, dist (u j) L ≤ 2 * d j := fun j =>
    (dist_le_tsum_of_dist_le_of_tendsto d hstep hsumd hL j).trans (htsum j)
  have hA1 : ∀ j, matOpNorm (A₀ j - aM) ≤ 2 * d j := by
    intro j
    unfold matOpNorm
    rw [map_sub, haM, StarAlgEquiv.apply_symm_apply, ← dist_eq_norm]
    exact (le_max_left _ _).trans (Prod.dist_eq.symm.le.trans (htail j))
  have hρ1 : ∀ j, |ρ₀ j - L.2| ≤ 2 * d j := by
    intro j
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans (Prod.dist_eq.symm.le.trans (htail j))
  -- the range is closed
  have hd_lim : Tendsto (fun j => 2 * d j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_lengthJ_rpow_neg hB F.two_le hc).const_mul Cc).const_mul 2
  have hAlim : Tendsto A₀ atTop (𝓝 aM) := tendsto_of_matOpNorm hA1 hd_lim
  have hρlim : Tendsto ρ₀ atTop (𝓝 L.2) := (continuous_snd.tendsto L).comp hL
  have hent : ∀ a b, Tendsto (fun j => A₀ j a b) atTop (𝓝 (aM a b)) := fun a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hAlim a) b
  have hrange : InCoeffRange cstar L.2 aM := by
    refine ⟨ge_of_tendsto' hρlim fun j => (hr₀ j).1, le_of_tendsto' hρlim fun j => (hr₀ j).2.1, ?_, fun ξ => ?_⟩
    · refine Matrix.IsSymm.ext fun a b => ?_
      exact tendsto_nhds_unique (hent b a) ((hent a b).congr fun j => ((hr₀ j).2.2.1.apply a b).symm)
    have hq : Tendsto (fun j => dotProduct ξ (A₀ j *ᵥ ξ)) atTop (𝓝 (dotProduct ξ (aM *ᵥ ξ))) :=
      by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun a _ =>
        (tendsto_finsetSum _ fun b _ => (hent a b).mul_const (ξ b)).const_mul (ξ a)
    exact ⟨ge_of_tendsto' hq fun j => ((hr₀ j).2.2.2 ξ).1, le_of_tendsto' hq fun j => ((hr₀ j).2.2.2 ξ).2⟩
  have hrate : ∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
      matOpNorm (A - aM) + |massJ (inputLaw μ) sol E (lengthJ M B j) - L.2| ≤ 3 * Cc * lengthJ M B j ^ (-c) := by
    intro j sol A hsol hA
    have h := consecutive hDX F hrec hCR hCr hc hCd hc0 hK hE hv hv0 hv1 j hsol (hs₀ (j + 1)) hA (hA₀ (j + 1))
    have h1 := hA1 (j + 1)
    have h2 := hρ1 (j + 1)
    have h3 := hhalf j
    have h4 := matOpNorm_triangle A (A₀ (j + 1)) aM
    have h5 := abs_sub_le (massJ (inputLaw μ) sol E (lengthJ M B j)) (ρ₀ (j + 1)) L.2
    have e : 3 * Cc * lengthJ M B j ^ (-c) = 3 * d j := by rw [hd, mul_assoc]
    have h6 : matOpNorm (A - A₀ (j + 1)) + |massJ (inputLaw μ) sol E (lengthJ M B j) - ρ₀ (j + 1)| ≤ d j := h
    rw [e]
    linarith only [h1, h2, h3, h4, h5, h6]
  refine ⟨aM, L.2, hrange, hrate, fun sol hsol => ⟨fun j => (F.range E hE j _ (hsol j)).1, fun A hA => ?_⟩⟩
  have h3 : Tendsto (fun j => 3 * Cc * lengthJ M B j ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_lengthJ_rpow_neg hB F.two_le hc).const_mul (3 * Cc)
  refine ⟨tendsto_of_matOpNorm (fun j => ?_) h3, ?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hrate j (sol j) (A j) (hsol j) (hA j))
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h3)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hrate j (sol j) (A j) (hsol j) (hA j))

end Limit

end QD.PLimit
