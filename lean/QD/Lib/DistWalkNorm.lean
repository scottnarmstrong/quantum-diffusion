module

public import QD.Defs.M8.Stopping
public import QD.Lib.ContinuationInverses
public import QD.Lib.HeightLength
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.M8TailShared

/-!
# `‖X⁺‖ ≤ 4h²` from the distance of the conjugate pair to the walk

* `opNorm_sub_lt_of_distFromWalk`: the operator-norm part of the distance, `(τ + η)‖X - K⁺⁻‖ < μ`;
* `opNorm_twoRes_le`: the distance of `X⁺` from the walk of the conjugate pair `< μ ≤ 3` gives `‖X⁺‖ ≤ 4h²`
  (`‖K⁺⁻‖ ≤ (τ + η)⁻¹ = h²`, `‖Δ‖ = η`).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.DistWalkNorm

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

end QD.Lib.DistWalkNorm
