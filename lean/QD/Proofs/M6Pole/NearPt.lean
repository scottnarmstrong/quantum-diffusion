module

public import QD.Proofs.M6Pole.FarPt

/-!
# Lemma 10.10, Step 3: the Itô drift of the level at one near time

At a time of the near interval, with the near bounds `‖∑ B B^*‖, ‖∑ B^* B‖ ≤ C_B C_op^{3/2} h`, the tests `≤ W' h`
(`W' = C_B C_op⁴ C_q'/M`, from `f*f ≤ C_q' h`), the drift `‖D‖ ≤ C_q/M² h^{3/2}`, the moment `M^{-1/8}‖Z‖₁₆² ≤ C_mom f`, `c² f = 1`
and `c' = -d c` with `d ≥ 0`: the Itô drift of the level `λ = F(cZ)` itself is at most `X (c² h + c h^{3/2})`,
`X = C_q/M² + 96 C_B √C_op + 192 C_B C_op³ C_q'/M + 384·32⁸ C_B C_q' C_mom⁴/C_op⁵` (`near_point_drift`), since
`-d(λ - C_op/16) ≤ 0`.
-/

@[expose] public section

open Matrix QD.Lib QD.Lib.BlockRun
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {κ : Type*} [Fintype κ] {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The remainder of `point_drift` with the near bounds, in closed form. -/
lemma near_rest_eq {Cop CB Cq' Cm Mr h c : ℝ} (hCop : 0 < Cop) (hM : 0 < Mr) :
    (3 / 2) * ((2 / (Cop / 16)) * (2 * (c ^ 2 * (CB * (Cop * √Cop) * h)) + 2 * (2 * (c ^ 2 * (CB * Cop ^ 4 * Cq' / Mr * h)))) +
      4 * (2 * (c ^ 2 * (CB * Cop ^ 4 * Cq' / Mr * h))) * (2 * Mr * Cm ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) =
      c ^ 2 * h * (96 * CB * √Cop + 192 * CB * Cop ^ 3 * Cq' / Mr + 384 * 32 ^ 8 * CB * Cq' * Cm ^ 4 / Cop ^ 5) := by
  field_simp
  ring

lemma deriv_id_eq : deriv (id : ℝ → ℝ) = fun _ => 1 := funext deriv_id

lemma deriv_deriv_id (r : ℝ) : deriv (deriv (id : ℝ → ℝ)) r = 0 := by
  rw [deriv_id_eq, deriv_const]

variable {c : ℝ → ℝ} {e t d CB Cq' Cq Cm h f : ℝ}

/-- **The near drift of the level at one time.** -/
theorem near_point_drift (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFs : ContDiff ℝ 2 F)
    (hlow : ∀ B, Cop / 16 ≤ F B) (hCop : 16 < Cop)
    (hc : ∀ s, s < e → ContDiffAt ℝ 2 c s) (ht : t < e) (hc' : HasDerivAt c (-(d * c t)) t) (hc0 : 0 ≤ c t)
    (hcf : c t ^ 2 * f = 1) (hd : 0 ≤ d) (hh : 0 ≤ h) (hCB : 0 ≤ CB) (hCq' : 0 ≤ Cq') (hCq : 0 ≤ Cq)
    (hMr : (0 : ℝ) < M) (Z DZ : Fin M → Fin M → ℂ) (B : κ → Matrix (Fin M) (Fin M) ℂ)
    (h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ CB * Cop ^ (3 / 2 : ℝ) * h) (h1' : ‖∑ i, (B i)ᴴ * B i‖ ≤ CB * Cop ^ (3 / 2 : ℝ) * h)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ CB * Cop ^ 4 * Cq' / M * h)
    (hnD : ‖Matrix.of DZ‖ ≤ Cq / (M : ℝ) ^ 2 * h ^ (3 / 2 : ℝ))
    (hmom : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of Z) ^ 2 ≤ Cm * f) :
    fderiv ℝ (id ∘ lev F c) (t, Z) (1, DZ) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (id ∘ lev F c)) (t, Z) (0, (B i : Fin M → Fin M → ℂ))
          (0, (B i : Fin M → Fin M → ℂ)) ≤
      (Cq / (M : ℝ) ^ 2 + 96 * CB * √Cop + 192 * CB * Cop ^ 3 * Cq' / M + 384 * 32 ^ 8 * CB * Cq' * Cm ^ 4 / Cop ^ 5) *
        (c t ^ 2 * h + c t * h ^ (3 / 2 : ℝ)) := by
  have hCop0 : 0 < Cop := by linarith
  have hS0 : 0 ≤ CB * Cop ^ 4 * Cq' / M * h := by positivity
  rw [drift_comp_lev contDiff_id hFs hc ht hc' Z DZ (fun i => (B i : Fin M → Fin M → ℂ)), deriv_deriv_id, deriv_id,
    one_mul, mul_zero, zero_mul, add_zero]
  rw [rpow_three_halves hCop0.le] at h1 h1'
  have hpd := point_drift hM hF hFs hCop (Matrix.of Z) (Matrix.of DZ) B hc0 hd hS0 (hlow _) h1 h1' htest
    (moment_scaled (by omega) hc0 hcf _ hmom)
  rw [near_rest_eq hCop0 hMr] at hpd
  have hlam : 0 ≤ d * (F (c t • Matrix.of Z) - Cop / 16) := mul_nonneg hd (by linarith [hlow (c t • Matrix.of Z)])
  have hcD : c t * ‖Matrix.of DZ‖ ≤ Cq / (M : ℝ) ^ 2 * (c t * h ^ (3 / 2 : ℝ)) := by
    calc c t * ‖Matrix.of DZ‖ ≤ c t * (Cq / (M : ℝ) ^ 2 * h ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hnD hc0
      _ = _ := by ring
  have hu : 0 ≤ c t ^ 2 * h := by positivity
  have hw : 0 ≤ c t * h ^ (3 / 2 : ℝ) := mul_nonneg hc0 (Real.rpow_nonneg hh _)
  have hA : 0 ≤ 96 * CB * √Cop + 192 * CB * Cop ^ 3 * Cq' / M + 384 * 32 ^ 8 * CB * Cq' * Cm ^ 4 / Cop ^ 5 := by
    positivity
  refine hpd.trans ?_
  have hp1 : 0 ≤ Cq / (M : ℝ) ^ 2 * (c t ^ 2 * h) := by positivity
  have hp2 := mul_nonneg hA hw
  linarith

end QD.M6Pole
