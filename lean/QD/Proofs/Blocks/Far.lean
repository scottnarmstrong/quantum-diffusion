module

public import QD.Proofs.Blocks.Step2

/-!
# Proposition 21.1, step 2: the far part of the phase

The symbol `(1 - ζ(z/(rρ))) e^{iq·z/r}` vanishes for `|z| ≤ rρ/2`; when `|x|, |y| ≤ C_supp r` and
`R + C_supp r ≤ rρ/2`, it vanishes unless `|z - x|, |z - y| > R`, so (20.2) (`m = 0`, distance `R = r^{1+ε}`) and
`Cutoff.norm_inner_mult_le` bound its form by `S = δ' r^{-N}`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral QD.Lib.LorentzPhase
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ}

lemma toE_sub (z x : Site) : Site.toE (z - x) = Site.toE z - Site.toE x := by
  ext i
  simp [Site.toE]

lemma far_of_zs_ne {ρ r R Csupp : ℝ} (hρ : 0 < ρ) (hr : 0 < r) {x z : Site} (hx : Site.norm x ≤ Csupp * r)
    (hR : R + Csupp * r ≤ r * ρ / 2) (hz : zs ρ r z ≠ 1) : R < Site.norm (z - x) := by
  have hbig : r * ρ / 2 < ‖Site.toE z‖ := by
    by_contra h
    push Not at h
    apply hz
    apply zeta_eq_one
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hρ, abs_of_pos hr]
    calc ρ⁻¹ * (r⁻¹ * ‖Site.toE z‖) ≤ ρ⁻¹ * (r⁻¹ * (r * ρ / 2)) := by gcongr
      _ = 1 / 2 := by field_simp
  have h1 : ‖Site.toE z‖ - ‖Site.toE x‖ ≤ Site.norm (z - x) := by
    rw [Site.norm, toE_sub]
    exact norm_sub_norm_le _ _
  have h2 : ‖Site.toE x‖ ≤ Csupp * r := hx
  linarith

/-- The far part of the phase is small. -/
lemma far_bound (A : Hil M →L[ℂ] Hil M) {x y : Site} (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {ρ r R : ℝ} (q : R3)
    (hfar : ∀ z, zs ρ r z ≠ 1 → R < Site.norm (z - x) ∧ R < Site.norm (z - y)) {S : ℝ} (hS : 0 ≤ S)
    (hsx : Summable fun z => if R < Site.norm (z - x) then hsNorm (siteBlock M A z x) ^ 2 else 0)
    (hsy : Summable fun z => if R < Site.norm (z - y) then hsNorm (siteBlock M A z y) ^ 2 else 0)
    (htx : ∑' z, (if R < Site.norm (z - x) then hsNorm (siteBlock M A z x) ^ 2 else 0) ≤ S)
    (hty : ∑' z, (if R < Site.norm (z - y) then hsNorm (siteBlock M A z y) ^ 2 else 0) ≤ S) :
    ‖⟪A (vecAt x u.ofLp), siteMultiplier M (fun z => ((1 - zs ρ r z : ℝ) : ℂ) * es q r z)
      (A (vecAt y v.ofLp))⟫_ℂ‖ ≤ S := by
  have h := norm_inner_mult_le A x y u.ofLp v.ofLp (sum_sq_ofLp u hu) (sum_sq_ofLp v hv)
    (fun z => ((1 - zs ρ r z : ℝ) : ℂ) * es q r z) (norm_out_le ρ r q) R (fun z hz => hfar z (fun h1 => hz (by
      rw [h1]
      simp))) hsx htx hsy hty
  refine h.trans ?_
  rw [← Real.sqrt_mul hS, Real.sqrt_mul_self hS]

end QD.Blocks
