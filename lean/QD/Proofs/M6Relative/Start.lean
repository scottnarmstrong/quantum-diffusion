module

public import QD.Defs.M6.Stopping
public import QD.Defs.M7.Continuation
public import QD.Lib.ContinuationInverses
public import QD.Lib.Eigenbasis
public import QD.Lib.HeightLength
public import QD.Lib.SpecGapConj

/-!
# Lemma 10.7: the start of a doubling interval (Step 1)

Deterministic facts at the start `s_a` of a doubling interval and a time `s` reached in it (`h(s) ≤ 2h(s_a)`):
`(s - s_a)h(s_a)² ≤ 3/4`; the distance bound at `s_a` gives the continuation inverse of (10.26) (norm at most eight)
and, at `η = 0`, the inverse of (10.28) (norm at most two). Also the three parts of the distance `dist_τ` and the identity
averaging matrix of the singleton grid (`Δ = η` for the pair `(z, z̄)` is `QD.Lib.SpecGapConj.specGap_conj`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {n : Type*} [Fintype n] [DecidableEq n]

/-- On the singleton grid the averaging matrix is the identity. -/
lemma cellAverage_singletonGrid : cellAverage (M6.singletonGrid Λ) = 1 := by
  have hpart : ∀ x : Λ, (M6.singletonGrid Λ).part x.1 = {x.1} := fun x =>
    (M6.singletonGrid Λ).part_eq_of_mem (Finpartition.mem_bot_iff.2 ⟨x.1, x.2, rfl⟩) (Finset.mem_singleton_self _)
  ext x y
  unfold cellAverage
  rw [hpart x, hpart y]
  by_cases h : x = y
  · subst h
    simp
  · have h' : ({x.1} : Finset (Fin 3 → ℤ)) ≠ {y.1} := fun e =>
      h (Subtype.ext (Finset.singleton_injective e))
    rw [ite_eq_right h', Matrix.one_apply_ne h]

/-- The three parts of `dist_τ` are each at most a bound of the whole distance. -/
lemma distOpp_parts {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {τ : ℝ} {Δ vS : ℂ} {v v' : n → ℂ} {X X' : Matrix n n ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (h : distOpp S 𝒬 τ Δ vS v X v' X' ≤ ENNReal.ofReal ε) :
    matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬) ≤ ε ∧ (τ + ‖Δ‖) * matOpNorm (X - X') ≤ ε ∧
      relNorm (energyForm S τ ‖Δ‖) (centredC S τ X (transformT 𝒬 τ Δ vS v) -
        centredC S τ X' (transformT 𝒬 τ Δ vS v')) ≤ ENNReal.ofReal ε := by
  unfold distOpp at h
  have h1 := (le_add_right (le_add_right le_rfl)).trans h
  have h2 := (le_add_right (le_add_left le_rfl)).trans h
  have h3 := (le_add_left le_rfl).trans h
  refine ⟨?_, ?_, h3⟩
  · rcases (ENNReal.ofReal_le_ofReal_iff' (q := ε)).1 h1 with h4 | h4
    · exact h4
    · exact h4.trans hε
  · rcases (ENNReal.ofReal_le_ofReal_iff' (q := ε)).1 h2 with h4 | h4
    · exact h4
    · exact h4.trans hε

/-- The times of a doubling interval: `0 < 1 - s + η` and `(s - s_a)(1 - s_a + η)⁻¹ ≤ 3/4`. -/
lemma doubling_time {sa s η : ℝ} (hsas : sa ≤ s) (hpos : 0 < 1 - s + η)
    (hd : heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η) :
    0 < 1 - sa + η ∧ (s - sa) * (1 - sa + η)⁻¹ ≤ 3 / 4 := by
  have ha : 0 < 1 - sa + η := by linarith
  refine ⟨ha, ?_⟩
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hd 2
  change heightLength (1 - s) η ^ 2 ≤ (2 * heightLength (1 - sa) η) ^ 2 at h1
  rw [mul_pow, QD.Lib.HeightLength.heightLength_sq hpos, QD.Lib.HeightLength.heightLength_sq ha] at h1
  have h2 : 1 - sa + η ≤ 4 * (1 - s + η) := by
    rw [inv_le_comm₀ hpos (by positivity), mul_inv, inv_inv] at h1
    have e : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [e] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 by norm_num)
    rw [← mul_assoc, show (4 : ℝ) * 4⁻¹ = 1 by norm_num, one_mul] at h3
    exact h3
  rw [← div_eq_mul_inv, div_le_iff₀ ha]
  linarith

/-- The continuation from the start of a doubling interval to a time reached in it ((10.26), the first part of
Step 1): from the distance bound `(1 - s_a + η)‖X - K⁺‖ ≤ ε ≤ 1/8` at `s_a`. -/
lemma start_continuation {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {sa s η ε : ℝ} (hsa : 0 ≤ sa) (hsas : sa ≤ s)
    (hη : 0 ≤ η) (hpos : 0 < 1 - s + η) (hd : heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η) {m : ℂ}
    (hm : ‖m‖ ^ 2 * (1 + η) ≤ 1) (hm0 : m ≠ 0) {X : Matrix n n ℂ}
    (hX : (1 - sa + η) * ‖X - walkKernel S sa m (conj m)‖ ≤ ε) (hε : ε ≤ 1 / 8) :
    IsUnit (1 - ((s - sa : ℝ) : ℂ) • (X * cplx S)) ∧ ‖contFactorLeft S (s - sa) X‖ ≤ 8 ∧
      ‖contFactorRight S (s - sa) X‖ ≤ 8 ∧ ‖continuation S (s - sa) X‖ ≤ 9 * (1 - sa + η)⁻¹ := by
  obtain ⟨ha, hδH⟩ := doubling_time hsas hpos hd
  have hm' : ‖conj m‖ ^ 2 * (1 + η) ≤ 1 := by rwa [Complex.norm_conj]
  have hK := QD.Lib.ContinuationInverses.norm_walkKernel_le hS hsa ha hη hm hm'
    hm0 ((map_ne_zero _).2 hm0)
  have hX' : ‖X - walkKernel S sa m (conj m)‖ ≤ ε * (1 - sa + η)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
    exact hX
  exact QD.Lib.ContinuationInverses.continuation_bounds hS (by linarith) (inv_nonneg.2 ha.le) hδH hK hX' hε

/-- At `η = 0` the inverse of (10.28) for the continued matrix (the last part of Step 1): from the distance bound
`(1 - s_a)‖X - K⁺‖ ≤ ε ≤ 1/256` at `s_a`, with `|m| = 1`. -/
lemma start_transfer {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {sa s ε : ℝ} (hsa : 0 ≤ sa) (hsas : sa ≤ s) (hs1 : s < 1)
    (hd : heightLength (1 - s) 0 ≤ 2 * heightLength (1 - sa) 0) {m : ℂ} (hm : ‖m‖ = 1) {X : Matrix Λ Λ ℂ}
    (hX : (1 - sa + 0) * ‖X - walkKernel S sa m (conj m)‖ ≤ ε) (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) X * (1 - cplx S))) ∧
      ‖(1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) X * (1 - cplx S)))⁻¹‖ ≤ 2 := by
  have hpos : 0 < 1 - s + 0 := by linarith
  obtain ⟨ha, hδH⟩ := doubling_time hsas hpos hd
  rw [add_zero] at ha hδH hX
  have hm1 : ‖m‖ ^ 2 * (1 + 0) ≤ 1 := by rw [hm]; norm_num
  have hm1' : ‖conj m‖ ^ 2 * (1 + 0) ≤ 1 := by rw [Complex.norm_conj, hm]; norm_num
  have hm0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hm; exact zero_ne_one hm
  have hK := QD.Lib.ContinuationInverses.norm_walkKernel_le hS hsa (by linarith) le_rfl hm1 hm1' hm0
    ((map_ne_zero _).2 hm0)
  rw [QD.Lib.ContinuationInverses.walkKernel_conj_pair hm] at hK hX
  rw [add_zero] at hK
  have hX' : ‖X - walkKernel S sa 1 1‖ ≤ ε * (1 - sa)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
    exact hX
  exact QD.Lib.ContinuationInverses.transfer_inverse_bounds hS hsa hsas hs1 hδH hX' hK hε hε0

end QD.M6Relative
