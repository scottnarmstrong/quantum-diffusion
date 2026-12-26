module

public import QD.Statements.M1.M1Inverse
public import QD.Defs.M2.Ito
public import QD.Defs.M4.Setting
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.Complex.ExponentialBounds
public import QD.Defs.M4.Bounds
public import QD.Lib.HeightLength
public import QD.Proofs.Propagation.Bulk

/-!
# Proposition 11.1: the inverse trace Jacobian (11.13)

proof of Lemma 11.4 (Step 1 of the proof of Lemma 11.4): the bound
`‖(1 - τX⁺⁺_sS)⁻¹‖_{∞→∞} ≤ CR^{10}` follows from Lemma 5.4, by (11.9) (`‖τX⁺⁺S‖ ≤ 1/2`), `ϱ ≤ R⁴`
(from `R⁻² ≤ Im g ≤ R²`) and `log(n + M) ≤ R`. Here `⌈log₂(|Λ| + 1)⌉ ≤ 6R` for a cube of side `n`, and the bound is
`6R · R⁴ + 1 ≤ 7R^{10}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `⌈log₂(|Λ| + 1)⌉ ≤ 6R` for a cube of side `n ≥ 1`, when `log(n + M) ≤ R` and `M ≥ 1`. -/
lemma ceil_logb_card_le {n : ℕ} {R : ℝ} (hcube : IsCubeOfSide Λ n) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hlog : Real.log (n + M) ≤ R) : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) ≤ 6 * R := by
  have hcard : Fintype.card Λ = n ^ 3 := by
    obtain ⟨a₀, rfl⟩ := hcube
    rw [Fintype.card_coe, cube, box, Pi.card_Icc]
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (Fintype.card Λ : ℝ) + 1 ≤ ((n : ℝ) + M) ^ 3 := by
    rw [hcard]
    push_cast
    have h1 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + M) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n)]
  have hlog2 := Real.log_two_gt_d9
  have hR : Real.log 2 ≤ R := (Real.log_le_log (by norm_num) (by linarith)).trans hlog
  have hb : Real.logb 2 ((Fintype.card Λ : ℝ) + 1) ≤ 13 / 3 * R := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    calc Real.log ((Fintype.card Λ : ℝ) + 1) ≤ Real.log (((n : ℝ) + M) ^ 3) :=
          Real.log_le_log (by positivity) hle
      _ = 3 * Real.log ((n : ℝ) + M) := by rw [Real.log_pow]; norm_num
      _ ≤ 13 / 3 * R * Real.log 2 := by nlinarith
  have := Int.ceil_lt_add_one (Real.logb 2 ((Fintype.card Λ : ℝ) + 1))
  linarith

/-- **The inverse trace Jacobian** (Lemma 5.4 with `ϱ = R⁴`): if `‖τX⁺⁺S‖ ≤ 1/2`, `R⁻² ≤ Im g ≤ R²` and
`⌈log₂(|Λ| + 1)⌉ ≤ 6R`, then `1 - τX⁺⁺S` is invertible and `‖(1 - τX⁺⁺S)⁻¹‖_{∞→∞} ≤ 7R^{10}`. -/
theorem jacobian_bound [Nonempty Λ] (hinv : QD.M1Inverse.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hbr : M4.IsStabilityBranch H (walkMatrix c Λ) s z g) {R : ℝ} (hR : 1 ≤ R)
    (him : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2)
    (hlog : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) ≤ 6 * R)
    (hsmall : matOpNorm (((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g) *
        cplx (walkMatrix c Λ))) ≤ 1 / 2) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g) *
        cplx (walkMatrix c Λ))) ∧
      normInfInf (traceSolve (walkMatrix c Λ) s (shiftedResolvent H (walkMatrix c Λ) s z g)) ≤ 7 * R ^ 10 := by
  obtain ⟨E, η⟩ := z
  have hdisj : (0 < η ∧ IsUpperSolution H (walkMatrix c Λ) s ⟨E, η⟩ g) ∨
      (η = 0 ∧ IsPositiveBranch H (walkMatrix c Λ) s E g) := by
    rcases hbr with h | ⟨h0, h⟩
    · exact Or.inl ⟨h.1, h⟩
    · exact Or.inr ⟨h0, h⟩
  have hη : 0 ≤ η := by
    rcases hdisj with h | h
    · exact h.1.le
    · exact h.1.ge
  obtain ⟨hunit, -, hrows⟩ := hinv cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH s hs0 hs1 E η hη g hdisj hsmall
  refine ⟨hunit, ?_⟩
  have hR0 : 0 < R := by linarith
  have hϱ : ∀ x y, (g x).im ≤ R ^ 4 * (g y).im := by
    intro x y
    have h1 := (him x).2
    have h2 := (him y).1
    have e : R ^ 4 * (R ^ 2)⁻¹ = R ^ 2 := by field_simp
    calc (g x).im ≤ R ^ 2 := h1
      _ = R ^ 4 * (R ^ 2)⁻¹ := e.symm
      _ ≤ R ^ 4 * (g y).im := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrow := (hrows (R ^ 4) hϱ).1
  have hb : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) * R ^ 4 + 1 ≤ 7 * R ^ 10 := by
    have h5 : R ^ 5 ≤ R ^ 10 := pow_le_pow_right₀ hR (by norm_num)
    have h0 : 1 ≤ R ^ 10 := one_le_pow₀ hR
    have h4 : 0 ≤ R ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hlog h4]
  refine Finset.sup'_le _ _ fun x _ => (hrow x).trans hb

/-- **The inverse trace Jacobian clause** at a time of the stop: from the branch, the bounds of Definition 8.9
(`R⁻² ≤ Im g ≤ R²`,
`‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`), the bulk margin `c₀ ≤ (Im m)²` of the semicircle value `m` (`|m| ≤ 1`) and `τc₀⁻¹ + ε₂ ≤ 1/2`. -/
theorem jacobian_clause [Nonempty Λ] (hinv : QD.M1Inverse.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 ≤ η)
    (hpos : 0 < 1 - s + η) {z m : ℂ} {g : Λ → ℂ} (hbr : M4.IsStabilityBranch H (walkMatrix c Λ) s z g) {n : ℕ}
    {R ε₂ c₀ : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε₂)
    (hcore : M4.EvolutionCore (walkMatrix c Λ) s η m n R ε₂ (shiftedResolvent H (walkMatrix c Λ) s z g) g)
    (hm : ‖m‖ ≤ 1) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 16) (hmc : c₀ ≤ m.im ^ 2)
    (hlog : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) ≤ 6 * R) (hsmall : (1 - s) * c₀⁻¹ + ε₂ ≤ 1 / 2) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g) *
        cplx (walkMatrix c Λ))) ∧
      normInfInf (traceSolve (walkMatrix c Λ) s (shiftedResolvent H (walkMatrix c Λ) s z g)) ≤ 7 * R ^ 10 := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨B, hSB, hB, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc' hdeg
  obtain ⟨-, him, -, hXK, -, -⟩ := hcore
  have hK := (isUnit_and_norm_resolvent_le hSB hB (lam := walkLambda m m) hs0 hs1 hc₀
    (half_add_le_norm_lam hm hc₀ hc₀1 hmc)).2
  have hτh : (1 - s) * heightLength (1 - s) η ^ 2 ≤ 1 := by
    rw [QD.Lib.HeightLength.heightLength_sq hpos]
    rw [mul_inv_le_iff₀ hpos]
    linarith
  refine jacobian_bound hinv hc0 hc1 hbox hc hdeg hM hH hs0 hs1 hbr hR him hlog ?_
  exact matOpNorm_smul_mul_le_half hS (by linarith) hτh hε hK hXK hsmall

end QD.Propagation
