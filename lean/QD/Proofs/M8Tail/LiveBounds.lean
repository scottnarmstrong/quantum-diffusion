module

public import QD.Defs.M8.Stopping
public import QD.Defs.M2.Ito
public import QD.Lib.ContinuationInverses
public import QD.Lib.WalkKernelSame
public import QD.Lib.HeightLength
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.M8TailShared

/-!
# Live data along the comparison path, part 2 (proof of Lemma 13.9, §6.4)

The size bounds of the hypotheses of `QD.M3Noise.Stmt` and `QD.M3Residual.Stmt` that come from the distance clause (i) of the
stopping rule:

* `opNorm_twoRes_le`: the distance of `X⁺` from the walk of the conjugate pair `< μ ≤ 3` gives `‖X⁺‖ ≤ 4h²`
  (`‖K⁺⁻‖ ≤ (τ + η)⁻¹ = h²`, `‖Δ‖ = η`);
* `solve_bounds`: `(τ + η)‖X⁺⁺ - K⁺⁺‖ < μ ≤ 1/4` and `τ‖K⁺⁺‖ ≤ 1/4` give `τ‖X⁺⁺S‖ ≤ 1/2`, so `1 - τX⁺⁺S` is invertible
  with inverse of norm `≤ 2` ((6.17), Neumann series);
* `initial_clauses`: the initial clauses hold for the trace field `g₀ j` of the reached condition (uniqueness of the upper
  solution, `QD.Lib.UpperUniqueHermitian.upperSolution_unique`).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open QD.Lib.BranchRegularity (matOpNorm_eq_norm)

/-- The operator-norm part of the distance from the walk: `(τ + η)‖X - K⁺⁻‖ < μ`. -/
lemma opNorm_sub_lt_of_distFromWalk {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {t μ : ℝ} {z : ℂ} (hz : 0 ≤ z.im)
    {g g' : Λ → ℂ} {X : Matrix Λ Λ ℂ}
    (h : distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g g' X < ENNReal.ofReal μ) :
    (1 - t + z.im) * ‖X - walkKernel S t (scStieltjes z) (scStieltjes (conj z))‖ < μ := by
  rw [distFromWalk, distOpp] at h
  have h1 := lt_of_le_of_lt (le_add_right (le_add_left le_rfl)) h
  rw [ENNReal.ofReal_lt_ofReal_iff'] at h1
  rw [← matOpNorm_eq_norm, ← QD.Lib.M8TailShared.norm_specGap_conj hz]
  exact h1.1

/-- `‖X⁺‖ ≤ 4h²` from the distance clause: `‖K⁺⁻‖ ≤ h²` and `‖X⁺ - K⁺⁻‖ < μh² ≤ 3h²`. -/
lemma opNorm_twoRes_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {𝒬 : Matrix Λ Λ ℂ} {A t μ : ℝ} {z : ℂ} (hA : A < 2)
    (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hμ : μ ≤ 3) {g g' : Λ → ℂ}
    {X : Matrix Λ Λ ℂ}
    (h : distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g g' X < ENNReal.ofReal μ) :
    matOpNorm X ≤ 4 * heightLength (1 - t) z.im ^ 2 := by
  have hd := opNorm_sub_lt_of_distFromWalk him.le h
  obtain ⟨-, hm2, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA hre him.le him1
    (m := scStieltjes z) (by rw [ite_eq_left_iff.2 (fun h => absurd him h), Complex.eta])
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hc : 0 < (4 - A ^ 2) / 64 := by nlinarith
  have hm0 : scStieltjes z ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_im] at hmim
    exact absurd hmim (not_le.2 (Real.sqrt_pos.2 hc))
  have hpos : 0 < 1 - t + z.im := by linarith
  have hK := QD.Lib.ContinuationInverses.norm_walkKernel_le (m₁ := scStieltjes z) (m₂ := scStieltjes (conj z)) hS ht
    hpos him.le hm2
    (by rwa [QD.Lib.Semicircle.scStieltjes_conj, Complex.norm_conj]) hm0
    (by rw [QD.Lib.Semicircle.scStieltjes_conj]; exact (map_ne_zero _).2 hm0)
  set K := walkKernel S t (scStieltjes z) (scStieltjes (conj z))
  have hsq := QD.Lib.HeightLength.heightLength_sq hpos
  have hXK : ‖X - K‖ ≤ 3 * (1 - t + z.im)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    linarith
  rw [hsq, matOpNorm_eq_norm]
  have h := norm_add_le (X - K) K
  rw [sub_add_cancel] at h
  linarith

/-- (6.17): `(τ + η)‖X - K‖ < μ ≤ 1/4`, `τ‖K‖ ≤ 1/4` give that `1 - τXS` is invertible with inverse of norm `≤ 2`. -/
lemma solve_bounds {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ η μ Ck : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    {X K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ Ck) (hτK : τ * Ck ≤ 1 / 4) (hμ : μ ≤ 1 / 4) (h : distSame τ η X K < μ) :
    IsUnit (1 - ((τ : ℝ) : ℂ) • (X * cplx S)) ∧ ‖(1 - ((τ : ℝ) : ℂ) • (X * cplx S))⁻¹‖ ≤ 2 := by
  rw [distSame, matOpNorm_eq_norm] at h
  set d : ℝ := ‖X - K‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : τ * d ≤ (τ + η) * d := mul_le_mul_of_nonneg_right (by linarith) hd0
  have h3 : ‖X‖ ≤ d + Ck := by
    have h7 : ‖X‖ ≤ ‖X - K‖ + ‖K‖ := norm_le_norm_sub_add X K
    linarith
  have h2 : τ * ‖X‖ ≤ 1 / 2 := by
    have h4 : τ * ‖X‖ ≤ τ * (d + Ck) := mul_le_mul_of_nonneg_left h3 hτ
    linarith
  have hXS : ‖X * cplx S‖ ≤ ‖X‖ :=
    (norm_mul_le X (cplx S)).trans (mul_le_of_le_one_right (norm_nonneg _) hS)
  have h5 : ‖((τ : ℝ) : ℂ) • (X * cplx S)‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    exact (mul_le_mul_of_nonneg_left hXS hτ).trans h2
  obtain ⟨h6, h7⟩ := QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le h5 (by norm_num)
  refine ⟨h6, h7.trans_eq ?_⟩
  norm_num

/-- The hypotheses `IsUnit (1 - τX⁺⁺S)` and `‖𝓘‖ ≤ 2` of `QD.M3Noise.Stmt` from the clause `distSame < μ` at a bulk
parameter, once `τ ≤ (4 - A²)/1024`. -/
lemma traceSolve_bounds {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {A s μ : ℝ}
    (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1)
    (hτ : (1 - s) * (256 / (4 - A ^ 2)) ≤ 1 / 4) (hμ : μ ≤ 1 / 4) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : distSame (1 - s) z.im (twoRes G G) (walkKernel (walkMatrix cf Λ) s (scStieltjes z) (scStieltjes z)) < μ) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) ∧
      matOpNorm (traceSolve (walkMatrix cf Λ) s G) ≤ 2 := by
  have hS : ‖cplx (walkMatrix cf Λ)‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm
      (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg) QD.Lib.Walk.walkMatrix_row_sum
  have hK := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA hre him him1 hcf hdeg hs hs1
  have h1 := solve_bounds hS (by linarith) him.le hK hτ hμ h
  rw [traceSolve, matOpNorm_eq_norm]
  exact h1

/-- The initial clauses hold for the trace field `g₀ j` of the reached condition. -/
lemma initial_clauses (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : H₀.IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin) (hs1 : M8.startTime ℓin ≤ 1) {g₀ : ℕ → Λ → ℂ}
    (hIE : M8.InitialEstimate (walkMatrix cf Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀)
    (hg₀ : ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution H₀ (walkMatrix cf Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) :
    M8.InitialClauses (walkMatrix cf Λ) 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ j) H₀ (g₀ j) := by
  obtain ⟨g, hg, hcl⟩ := hIE.2 j hj
  rwa [QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf hdeg hs0 hs1 hg (hg₀ j hj)] at hcl

end QD.M8Tail
