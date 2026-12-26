module

public import QD.Proofs.DMIdentifyClaim.Cube
public import QD.Defs.M12.Packets
public import QD.Lib.ExtendCube
public import QD.Lib.DMIdentifyShared

/-!
# `DMIdentifyClaim`: replacing the cube resolvents by the infinite-volume ones

proof of Proposition 17.2 (Step 2: "Apply (15.1) at `η = r^{-2}` to each resolvent on a vector at one of these sites.
Bounding the other factor by `r²` …"), used. With `z₂ = z̄₁` the matrix `X_1(z₁, z₂)` has the entries
`‖G_1(z₁)_{xy}‖²_HS / M`; if every column `e_{y,o'}` of the infinite-volume resolvent, `y` in the support of `f₁(·/r)`, is within
`δ` of the extended cube column, the two pairings differ by at most `r^{-5} |Λ|² B₂ M² δ(2/η + δ) B₁`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.DMIdentifyClaim

open QD.Lib.ResolventLimit QD.Lib.DMIdentifyShared

variable {M : ℕ} {Λ : Finset Site}

/-- The entries of the infinite-volume and of the cube resolvent in the column `(y, o')` differ by at most the norm of the
difference of the columns. -/
lemma norm_res_sub_entry_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (o o' : Fin M) :
    ‖res z (x.1, o) (y.1, o') h - G (x, o) (y, o')‖ ≤
      ‖Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o') - extendCubeVec (G *ᵥ restrictToCube Λ (basisVec y.1 o'))‖ := by
  classical
  have e1 : res z (x.1, o) (y.1, o') h = (Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o') : Site × Fin M → ℂ) (x.1, o) := by
    rw [res_eq g hΦ hz, QD.Lib.ColumnParseval.inner_basisVec_left]
  have e2 : (extendCubeVec (G *ᵥ restrictToCube Λ (basisVec y.1 o')) : Site × Fin M → ℂ) (x.1, o) = G (x, o) (y, o') := by
    rw [QD.Lib.ExtendCube.extendCubeVec_apply, dite_eq_left x.2]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (y, o')]
    · simp [restrictToCube, basisVec, lp.single_apply]
    · intro q _ hq
      have hne : (q.1.1, q.2) ≠ (y.1, o') := by
        intro e
        apply hq
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact Prod.ext (Subtype.ext e1) e2
      simp [restrictToCube, basisVec, lp.single_apply, hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [e1, ← e2]
  have := lp.norm_apply_le_norm two_ne_zero (Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o') -
    extendCubeVec (G *ᵥ restrictToCube Λ (basisVec y.1 o'))) (x.1, o)
  rwa [lp.coeFn_sub, Pi.sub_apply] at this

/-- **The cut estimate for the pairings**: if every column `e_{y,o'}`, `f₁(y/r) ≠ 0`, of the infinite-volume resolvent is within
`δ` of the extended cube column, the infinite-volume pairing and the pairing with `X(z, z̄)` differ by at most
`r^{-5} |Λ|² B₂ M² δ(2η⁻¹ + δ) B₁`, `η = Im z`. -/
lemma norm_pairingOf_sub_le {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H1.IsHermitian) {h : Mat M}
    (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : 0 < z.im) (hM : 1 ≤ M) {r : ℝ}
    (hr : 0 < r) {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {B₁ B₂ δ : ℝ} (hB₁ : ∀ y, ‖sampleScaled r f₁ y‖ ≤ B₁)
    (hB₂ : ∀ x, ‖sampleScaled r f₂ x‖ ≤ B₂) (hδ : 0 ≤ δ)
    (hcol : ∀ y : Λ, sampleScaled r f₁ y.1 ≠ 0 → ∀ o', ‖Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o') -
      extendCubeVec ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ restrictToCube Λ (basisVec y.1 o'))‖ ≤ δ) :
    ‖pairingOf Λ z r f₁ f₂ h - testPairing r f₂ (twoRes (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
        (H1 - conj z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹) f₁‖ ≤
      (r ^ 5)⁻¹ * ((Λ.card : ℝ) ^ 2 * (B₂ * ((M : ℝ) ^ 2 * (δ * (2 * z.im⁻¹ + δ))) * B₁)) := by
  set G := (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ with hG
  set D := (M : ℝ) ^ 2 * (δ * (2 * z.im⁻¹ + δ)) with hD
  have hz' : z.im ≠ 0 := hz.ne'
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hD0 : 0 ≤ D := by
    have := inv_pos.2 hz
    positivity
  have hent : ∀ x y : Λ, sampleScaled r f₁ y.1 ≠ 0 →
      |(∑ o : Fin M, ∑ o' : Fin M, ‖res z (x.1, o) (y.1, o') h‖ ^ 2) - ∑ o : Fin M, ∑ o' : Fin M, ‖G (x, o) (y, o')‖ ^ 2| ≤
        D := by
    intro x y hy
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ o o' : Fin M, |‖res z (x.1, o) (y.1, o') h‖ ^ 2 - ‖G (x, o) (y, o')‖ ^ 2| ≤
        δ * (2 * z.im⁻¹ + δ) := by
      intro o o'
      refine abs_sq_sub_sq_le ((norm_res_sub_entry_le g hΦ hz' G x y o o').trans (hcol y hy o')) ?_
      have := norm_resolvent_entry_le hH hz' (x, o) (y, o')
      rwa [abs_of_pos hz] at this
    calc ∑ o : Fin M, |∑ o' : Fin M, (‖res z (x.1, o) (y.1, o') h‖ ^ 2 - ‖G (x, o) (y, o')‖ ^ 2)|
        ≤ ∑ _o : Fin M, ∑ _o' : Fin M, δ * (2 * z.im⁻¹ + δ) :=
          Finset.sum_le_sum fun o _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o' _ => hterm o o')
      _ = D := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
          ring
  have hc : ((r ^ (-5 : ℤ) : ℝ) : ℂ) = ((r ^ 5 : ℝ) : ℂ)⁻¹ := by
    rw [zpow_neg, Complex.ofReal_inv]
    norm_num
  unfold pairingOf testPairing
  rw [hc, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  have hcard : ∑ _x : Λ, ∑ _y : Λ, B₂ * D * B₁ = (Λ.card : ℝ) ^ 2 * (B₂ * D * B₁) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [← hcard]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [twoRes_conj hH z x y]
  rw [show sampleScaled r f₂ x.1 *
        (((∑ o : Fin M, ∑ o' : Fin M, ‖res z (x.1, o) (y.1, o') h‖ ^ 2) / M : ℝ) : ℂ) * sampleScaled r f₁ y.1 -
      sampleScaled r f₂ x.1 * (((∑ o : Fin M, ∑ o' : Fin M, ‖G (x, o) (y, o')‖ ^ 2) / M : ℝ) : ℂ) *
        sampleScaled r f₁ y.1 =
      sampleScaled r f₂ x.1 * ((((∑ o : Fin M, ∑ o' : Fin M, ‖res z (x.1, o) (y.1, o') h‖ ^ 2) -
        ∑ o : Fin M, ∑ o' : Fin M, ‖G (x, o) (y, o')‖ ^ 2) / M : ℝ) : ℂ) * sampleScaled r f₁ y.1 by
    push_cast
    ring]
  by_cases hy : sampleScaled r f₁ y.1 = 0
  · rw [hy, mul_zero, norm_zero]
    positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : |(∑ o : Fin M, ∑ o' : Fin M, ‖res z (x.1, o) (y.1, o') h‖ ^ 2) -
      ∑ o : Fin M, ∑ o' : Fin M, ‖G (x, o) (y, o')‖ ^ 2| / M ≤ D :=
    (div_le_self (abs_nonneg _) hM').trans (hent x y hy)
  exact mul_le_mul (mul_le_mul (hB₂ x.1) h3 (by positivity) hB₂0) (hB₁ y.1) (norm_nonneg _) (by positivity)

end QD.DMIdentifyClaim
