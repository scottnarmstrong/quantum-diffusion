module

public import QD.Proofs.ContinuationLocal.Noise
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Lemma 11.3, Step 1: the acceleration of the state along a line of inputs

proof of Lemma 11.3: along `H + tV_ι`, the velocity of `(v, 𝒴)` near `t = 0` and its derivative at `t = 0`
(the second derivatives that enter the root drift).
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexConjugate
open QD.Lib.TraceCalculus QD.Lib.ContinuationMap

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The velocity of the state along the line `x₀ + t w` at the parameter `t`. -/
noncomputable def pairVel (S : Matrix Λ Λ ℝ) (s s' : ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ)
    (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x₀ w : State Λ M) (t : ℝ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ (x₀ + t • w) w - star (fderiv ℝ φ₂ (x₀ + t • w) w)),
    fderiv ℝ (contMap S s') (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w)))
      (0, pairConjL (Ψ₁ (x₀ + t • w)) (fderiv ℝ Ψ₂ (x₀ + t • w) w) +
        pairConjL (fderiv ℝ Ψ₁ (x₀ + t • w) w) (Ψ₂ (x₀ + t • w))))

/-- The acceleration of the state along the line `x₀ + t w` at `t = 0`. -/
noncomputable def pairAcc (S : Matrix Λ Λ ℝ) (s s' : ℝ) (φ₁ φ₂ : State Λ M → Λ → ℂ)
    (Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ) (x₀ w : State Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  ((2 * Complex.I)⁻¹ • (fderiv ℝ (fderiv ℝ φ₁) x₀ w w - star (fderiv ℝ (fderiv ℝ φ₂) x₀ w w)),
    fderiv ℝ (fderiv ℝ (contMap S s')) (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀))
        (0, pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ w) + pairConjL (fderiv ℝ Ψ₁ x₀ w) (Ψ₂ x₀))
        (0, pairConjL (Ψ₁ x₀) (fderiv ℝ Ψ₂ x₀ w) + pairConjL (fderiv ℝ Ψ₁ x₀ w) (Ψ₂ x₀)) +
      fderiv ℝ (contMap S s') (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀))
        (0, pairConjL (Ψ₁ x₀) (fderiv ℝ (fderiv ℝ Ψ₂) x₀ w w) + pairConjL (fderiv ℝ Ψ₁ x₀ w) (fderiv ℝ Ψ₂ x₀ w) +
          (pairConjL (fderiv ℝ Ψ₁ x₀ w) (fderiv ℝ Ψ₂ x₀ w) + pairConjL (fderiv ℝ (fderiv ℝ Ψ₁) x₀ w w) (Ψ₂ x₀))))

/-- The first and second derivatives of the state along a line. -/
theorem second_pairState (S : Matrix Λ Λ ℝ) (s s' : ℝ) {U₁ U₂ : Set (State Λ M)} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) {φ₁ φ₂ : State Λ M → Λ → ℂ} {Ψ₁ Ψ₂ : State Λ M → Λ × Fin M → Λ × Fin M → ℂ}
    (hφ₁ : ContDiffOn ℝ 2 φ₁ U₁) (hφ₂ : ContDiffOn ℝ 2 φ₂ U₂) (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ U₁)
    (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ U₂) (x₀ w : State Λ M) (hx₁ : x₀ ∈ U₁) (hx₂ : x₀ ∈ U₂)
    (hev : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • w ∈ U₁ ∧ x₀ + t • w ∈ U₂ ∧
      (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w))) ∈ contSet S s') :
    (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t => pairState S s s' φ₁ φ₂ Ψ₁ Ψ₂ (x₀ + t • w))
      (pairVel S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ w t) t) ∧
    HasDerivAt (pairVel S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ w) (pairAcc S s s' φ₁ φ₂ Ψ₁ Ψ₂ x₀ w) 0 := by
  set p₀ : ℝ × (Λ → Λ → ℂ) := (s, pairConjL (Ψ₁ x₀) (Ψ₂ x₀)) with hp₀
  have h0 : x₀ + (0 : ℝ) • w = x₀ := by rw [zero_smul, add_zero]
  have hmem0 : p₀ ∈ contSet S s' := by
    have := hev.self_of_nhds
    rw [h0] at this
    exact this.2.2
  have hCo := isOpen_contSet S s'
  refine ⟨hev.mono fun t ⟨ht₁, ht₂, htC⟩ => ?_, ?_⟩
  · have hl := hasDerivAt_line x₀ w t
    have d₁ := ((hφ₁.contDiffAt (hU₁.mem_nhds ht₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
    have d₂ := ((hφ₂.contDiffAt (hU₂.mem_nhds ht₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
    have e₁ : HasDerivAt (fun t : ℝ => Ψ₁ (x₀ + t • w)) (fderiv ℝ Ψ₁ (x₀ + t • w) w) t :=
      ((hΨ₁.contDiffAt (hU₁.mem_nhds ht₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
    have e₂ : HasDerivAt (fun t : ℝ => Ψ₂ (x₀ + t • w)) (fderiv ℝ Ψ₂ (x₀ + t • w) w) t :=
      ((hΨ₂.contDiffAt (hU₂.mem_nhds ht₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
    have hv := (d₁.sub d₂.star).const_smul (2 * Complex.I)⁻¹
    have hfun : (fun t : ℝ => traceGap (φ₁ (x₀ + t • w)) (star (φ₂ (x₀ + t • w)))) =
        (2 * Complex.I)⁻¹ • ((fun t : ℝ => φ₁ (x₀ + t • w)) - fun t => star (φ₂ (x₀ + t • w))) :=
      funext fun t => by rw [traceGap_eq_smul]; rfl
    have hv' : HasDerivAt (fun t : ℝ => traceGap (φ₁ (x₀ + t • w)) (star (φ₂ (x₀ + t • w))))
        ((2 * Complex.I)⁻¹ • (fderiv ℝ φ₁ (x₀ + t • w) w - star (fderiv ℝ φ₂ (x₀ + t • w) w))) t := by
      rw [hfun]
      exact hv
    have hb := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => e₁) (fun _ => e₂)
    have hP := (hasDerivAt_const t s).prodMk hb
    have hC := ((contDiffOn_contMap S s').contDiffAt (hCo.mem_nhds htC)).differentiableAt two_ne_zero
    have hY : HasDerivAt (fun t : ℝ => contMap S s' (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w))))
        (fderiv ℝ (contMap S s') (s, pairConjL (Ψ₁ (x₀ + t • w)) (Ψ₂ (x₀ + t • w)))
          (0, pairConjL (Ψ₁ (x₀ + t • w)) (fderiv ℝ Ψ₂ (x₀ + t • w) w) +
            pairConjL (fderiv ℝ Ψ₁ (x₀ + t • w) w) (Ψ₂ (x₀ + t • w)))) t :=
      hC.hasFDerivAt.comp_hasDerivAt_of_eq t hP rfl
    exact hv'.prodMk hY
  · have hl := hasDerivAt_line x₀ w 0
    have hφ₁' := QD.Lib.LineCurve.hasDerivAt_fderiv_line (f := φ₁) hU₁ hφ₁ hx₁ w
    have hφ₂' := QD.Lib.LineCurve.hasDerivAt_fderiv_line (f := φ₂) hU₂ hφ₂ hx₂ w
    have hΨ₁' := QD.Lib.LineCurve.hasDerivAt_fderiv_line (f := Ψ₁) hU₁ hΨ₁ hx₁ w
    have hΨ₂' := QD.Lib.LineCurve.hasDerivAt_fderiv_line (f := Ψ₂) hU₂ hΨ₂ hx₂ w
    have e₁ : HasDerivAt (fun t : ℝ => Ψ₁ (x₀ + t • w)) (fderiv ℝ Ψ₁ x₀ w) 0 :=
      ((hΨ₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    have e₂ : HasDerivAt (fun t : ℝ => Ψ₂ (x₀ + t • w)) (fderiv ℝ Ψ₂ x₀ w) 0 :=
      ((hΨ₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    have hv := (hφ₁'.sub hφ₂'.star).const_smul (2 * Complex.I)⁻¹
    have hb := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => e₁) (fun _ => e₂)
    have hP := (hasDerivAt_const (0 : ℝ) s).prodMk hb
    beta_reduce at hP
    rw [h0] at hP
    have hC1 : ContDiffAt ℝ 1 (fderiv ℝ (contMap S s')) p₀ :=
      ((contDiffOn_contMap S s').contDiffAt (hCo.mem_nhds hmem0)).fderiv_right (by norm_num)
    have hA := (hC1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hP (by rw [h0])
    have hr₁ := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => e₁) (fun _ => hΨ₂')
    have hr₂ := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairConjL) (fun _ => hΨ₁') (fun _ => e₂)
    have hr := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hr₁.add hr₂)
    have hY := hA.clm_apply hr
    simp only [Pi.add_apply, Function.comp_apply] at hY
    rw [h0] at hY
    refine (hv.prodMk hY).congr_deriv ?_
    rfl

end QD.ContinuationLocal
