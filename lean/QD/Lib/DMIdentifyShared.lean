module

public import QD.Defs.M11.Response
public import QD.Defs.Observables.Laws
public import QD.Defs.M12.Coefficients
public import QD.Defs.M12.Packets
public import QD.Lib.ResolventLimit
public import QD.Lib.LagPowers
public import QD.Lib.BoundaryLevels
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Library: general facts used by `DMIdentifyClaim`

* decaying solutions of `(-div a∇ + ζρ)u = ρf`: scaling `(a, ρ) ↦ (ta, tρ)`; test functions: a bound `K` exists, monotone in `K`;
* `3 × 3` matrices: positive definiteness from a Loewner lower bound and along segments, nonnegativity of the operator norm; the
  range (17.13) is closed under limits;
* the lengths `J_j`: every `r ≥ J_{j₀}^{200}` lies in a window `[J_j^{200}, J_j^{200B}]`, `j ≥ j₀`;
* `r^k e^{-c₀ r} → 0`;
* resolvents of Hermitian matrices: `X(z, z̄)_{xy} = ∑ |G(z)_{(x,o),(y,o')}|²/M`, entries at most `|Im z|⁻¹`,
  and `| |a|² - |b|² | ≤ δ(2η + δ)`;
* a set outside which a property holds, from an outer bound.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Matrix ENNReal ComplexConjugate

namespace QD.Lib.DMIdentifyShared

open QD.Lib.ResolventLimit

/-- Multiplying the equation `(-div a∇ + ζρ)u = ρf` by `t`. -/
lemma isDecayingSolution_smul {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} {ζ : ℂ} {f u : EuclideanSpace ℝ (Fin 3) → ℂ}
    (h : IsDecayingSolution a ρ ζ f u) (t : ℝ) : IsDecayingSolution (t • a) (t * ρ) ζ f u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun x => ?_, h3⟩
  have e : ∑ i : Fin 3, ∑ j : Fin 3, (((t • a) i j : ℝ) : ℂ) * secondPartial u i j x =
      (t : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3, ((a i j : ℝ) : ℂ) * secondPartial u i j x := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  rw [e]
  push_cast
  linear_combination (t : ℂ) * h2 x

/-- The scaling `(a, ρ) ↦ (ρ⁻¹a, 1)`. -/
lemma isDecayingSolution_normalize {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} {ζ : ℂ} {f u : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hρ : ρ ≠ 0) (h : IsDecayingSolution a ρ ζ f u) : IsDecayingSolution (ρ⁻¹ • a) 1 ζ f u := by
  have := isDecayingSolution_smul h ρ⁻¹
  rwa [inv_mul_cancel₀ hρ] at this

/-- A symmetric matrix with a positive lower Loewner bound is positive definite. -/
lemma posDef_of_loewner {lo hi : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} (hlo : 0 < lo) (hA : IsLoewnerBetween lo hi A)
    (hs : A.IsSymm) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · exact (Matrix.conjTranspose_eq_transpose_of_trivial A).trans hs
  · have hpos : 0 < dotProduct x x := by
      have := Matrix.dotProduct_self_star_pos_iff.2 hx
      simpa using this
    have := (hA x).1
    simp only [star_trivial]
    nlinarith

/-- Positive definiteness along a segment. -/
lemma posDef_segment {b₀ b₁ : Matrix (Fin 3) (Fin 3) ℝ} (h₀ : b₀.PosDef) (h₁ : b₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (b₀ + t • (b₁ - b₀)).PosDef := by
  obtain ⟨hh₀, hq₀⟩ := Matrix.posDef_iff_dotProduct_mulVec.1 h₀
  obtain ⟨hh₁, hq₁⟩ := Matrix.posDef_iff_dotProduct_mulVec.1 h₁
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · exact hh₀.add (IsSelfAdjoint.smul (IsSelfAdjoint.all t) (hh₁.sub hh₀))
  · have e : star x ⬝ᵥ ((b₀ + t • (b₁ - b₀)) *ᵥ x) =
        (1 - t) * (star x ⬝ᵥ (b₀ *ᵥ x)) + t * (star x ⬝ᵥ (b₁ *ᵥ x)) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_sub, smul_eq_mul]
      ring
    rw [e]
    have k0 := hq₀ hx
    have k1 := hq₁ hx
    have m0 := mul_le_mul_of_nonneg_left (min_le_left (star x ⬝ᵥ (b₀ *ᵥ x)) (star x ⬝ᵥ (b₁ *ᵥ x)))
      (sub_nonneg.2 ht.2)
    have m1 := mul_le_mul_of_nonneg_left (min_le_right (star x ⬝ᵥ (b₀ *ᵥ x)) (star x ⬝ᵥ (b₁ *ᵥ x))) ht.1
    have := lt_min k0 k1
    linarith

/-- A smooth compactly supported function is a test function for some bound. -/
lemma exists_test {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ IsTestFunctionWithin K f := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := fun k =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hs.iteratedFDeriv k)
  choose C hC using hk
  set K := |R| + ∑ k ∈ Finset.range 13, |C k| with hK
  have hsum : ∀ k ≤ 12, |C k| ≤ ∑ k ∈ Finset.range 13, |C k| := fun k hk =>
    Finset.single_le_sum (f := fun k => |C k|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have h0 : 0 ≤ ∑ k ∈ Finset.range 13, |C k| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨K, add_nonneg (abs_nonneg _) h0, hf, hR.trans (Metric.closedBall_subset_closedBall ?_), fun k hk x => ?_⟩
  · linarith [le_abs_self R]
  · exact (hC k x).trans ((le_abs_self _).trans ((hsum k hk).trans (by linarith [abs_nonneg R])))

lemma IsTestFunctionWithin.mono' {K K' : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h : IsTestFunctionWithin K f)
    (hK : K ≤ K') : IsTestFunctionWithin K' f :=
  ⟨h.1, h.2.1.trans (Metric.closedBall_subset_closedBall hK), fun k hk x => (h.2.2 k hk x).trans hK⟩

/-- The operator norm is nonnegative. -/
lemma matOpNorm_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

lemma inCoeffRange_of_tendsto {cstar : ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {ρs : ℕ → ℝ}
    {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hρ : Tendsto ρs atTop (𝓝 ρ))
    (h : ∀ j, InCoeffRange cstar (ρs j) (A j)) : InCoeffRange cstar ρ a := by
  refine ⟨ge_of_tendsto' hρ fun j => (h j).1, le_of_tendsto' hρ fun j => (h j).2.1, ?_, fun ξ => ?_⟩
  · have h1 : Tendsto (fun j => (A j)ᵀ) atTop (𝓝 aᵀ) :=
      ((continuous_id.matrix_transpose).tendsto a).comp hA
    have h2 : (fun j => (A j)ᵀ) = A := funext fun j => (h j).2.2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hA
  · have hc : Continuous fun B : Matrix (Fin 3) (Fin 3) ℝ => dotProduct ξ (B *ᵥ ξ) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have ht := (hc.tendsto a).comp hA
    exact ⟨ge_of_tendsto' ht fun j => ((h j).2.2.2 ξ).1, le_of_tendsto' ht fun j => ((h j).2.2.2 ξ).2⟩

lemma posDef_of_inCoeffRange {cstar ρ : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} (hc : 0 < cstar)
    (h : InCoeffRange cstar ρ a) : a.IsSymm ∧ a.PosDef ∧ 0 < ρ :=
  ⟨h.2.2.1, posDef_of_loewner (by positivity) h.2.2.2 h.2.2.1, by linarith [h.1]⟩

lemma exists_window {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 2 ≤ B) (j₀ : ℕ) {r : ℝ}
    (hr : lengthJ M B j₀ ^ (200 : ℝ) ≤ r) :
    ∃ j, j₀ ≤ j ∧ lengthJ M B j ^ (200 : ℝ) ≤ r ∧ r ≤ lengthJ M B j ^ (200 * B) := by
  classical
  have hB1 : 1 ≤ B := one_le_two.trans hB
  obtain ⟨hmono, h1⟩ := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1
  have hex : ∃ j, r < lengthJ M B (j + 1) ^ (200 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 200)).comp
      (QD.Lib.LagPowers.tendsto_lengthJ hM (one_lt_two.trans_le hB) 1)
    obtain ⟨j, hj⟩ := (ht.eventually_gt_atTop r).exists
    exact ⟨j, by simpa [add_comm] using hj⟩
  set j := Nat.find hex with hjdef
  have hj : r < lengthJ M B (j + 1) ^ (200 : ℝ) := Nat.find_spec hex
  have hpow : ∀ k, lengthJ M B (k + 1) ^ (200 : ℝ) = lengthJ M B k ^ (200 * B) := fun k => by
    change (lengthJ M B k ^ B) ^ (200 : ℝ) = _
    rw [← Real.rpow_mul (zero_le_one.trans (h1 k)), mul_comm]
  refine ⟨j, ?_, ?_, ?_⟩
  · by_contra k
    push Not at k
    have : lengthJ M B (j + 1) ^ (200 : ℝ) ≤ lengthJ M B j₀ ^ (200 : ℝ) :=
      Real.rpow_le_rpow (zero_le_one.trans (h1 _)) (hmono (by omega)) (by norm_num)
    linarith
  · rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
    · rw [h0]
      exact (Real.rpow_le_rpow (zero_le_one.trans (h1 _)) (hmono (Nat.zero_le j₀)) (by norm_num)).trans hr
    · have hmin := Nat.find_min hex (by omega : j.pred < j)
      push Not at hmin
      have e : j.pred + 1 = j := (Nat.succ_eq_add_one _).symm.trans hs.symm
      rwa [e] at hmin
  · rw [← hpow]
    exact hj.le

lemma tendsto_pow_mul_exp_neg_mul (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun r : ℝ => r ^ k * Real.exp (-(c₀ * r))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hc₀)
  have h2 := h.const_mul (c₀ ^ k)⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun r => ?_
  simp only [Function.comp_apply, id, mul_pow]
  field_simp

section Resolvent

variable {M : ℕ} {Λ : Finset Site}

/-- `X(z, z̄)_{xy} = ∑_{o,o'} |G(z)_{(x,o),(y,o')}|² / M` for the resolvent of a Hermitian matrix. -/
lemma twoRes_conj {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H1.IsHermitian) (z : ℂ) (x y : Λ) :
    twoRes (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ (H1 - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y =
      (((∑ o : Fin M, ∑ o' : Fin M, ‖(H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ (x, o) (y, o')‖ ^ 2) / M : ℝ) : ℂ) := by
  set G := (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ with hG
  have e : (H1 - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ = Gᴴ := by
    rw [hG, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    rfl
  rw [e]
  unfold twoRes
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
  rw [Matrix.conjTranspose_apply, ← Complex.mul_conj']
  rfl

/-- An entry of the resolvent of a Hermitian matrix is at most `|Im z|⁻¹`. -/
lemma norm_resolvent_entry_le {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H1.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (p q : Λ × Fin M) : ‖(H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ p q‖ ≤ |z.im|⁻¹ := by
  have h := (hermitian_resolvent hH hz).2 (Pi.single q 1) p
  rw [Matrix.mulVec_single_one] at h
  have hn : ‖WithLp.toLp 2 (Pi.single q (1 : ℂ) : Λ × Fin M → ℂ)‖ = 1 := by
    have := PiLp.norm_single (p := 2) (β := fun _ : Λ × Fin M => ℂ) q (1 : ℂ)
    rw [norm_one] at this
    exact this
  rw [hn, mul_one] at h
  exact h

end Resolvent

/-- `| |a|² - |b|² | ≤ δ(2|Im z|⁻¹ + δ)` for `|a - b| ≤ δ`, `|b| ≤ |Im z|⁻¹`. -/
lemma abs_sq_sub_sq_le {a b : ℂ} {δ η : ℝ} (hab : ‖a - b‖ ≤ δ) (hb : ‖b‖ ≤ η) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ δ * (2 * η + δ) := by
  have h1 := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ ≤ ‖b‖ + δ := by linarith [norm_sub_norm_le a b]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), mul_comm]
  exact mul_le_mul (h1.trans hab) (by linarith) (by positivity) ((abs_nonneg _).trans (h1.trans hab))

/-- A set outside which a property holds, from an outer bound on the set where it fails. -/
lemma exists_set_of_measure_le {α : Type*} [MeasurableSpace α] {P : Measure α} {Q : α → Prop} {b : ℝ≥0∞}
    (h : P {x | ¬ Q x} ≤ b) : ∃ S : Set α, P S ≤ b ∧ ∀ x, x ∉ S → Q x :=
  ⟨_, h, fun _ hx => not_not.1 hx⟩

end QD.Lib.DMIdentifyShared
