module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Polarization of matrix elements and of the form `Im T = (T - T*)/(2i)`

For a bounded operator `T`, `⟪φ, T ψ⟫` is a combination of the four quadratic forms `⟪v, T v⟫`, `v = φ ± ψ, φ ± iψ`; the
real and imaginary parts of `(⟪φ, T ψ⟫ - conj ⟪ψ, T φ⟫)/(2i)` are combinations of the imaginary parts `Im ⟪v, T v⟫`.
-/

@[expose] public section

open Complex
open scoped InnerProductSpace

namespace UnboundedSpectral.StoneFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Polarization, with the operator on the right. -/
theorem inner_apply_right_polarization (T : E →L[ℂ] E) (φ ψ : E) :
    ⟪φ, T ψ⟫_ℂ = (⟪φ + ψ, T (φ + ψ)⟫_ℂ - ⟪φ - ψ, T (φ - ψ)⟫_ℂ - I * ⟪φ + I • ψ, T (φ + I • ψ)⟫_ℂ +
      I * ⟪φ - I • ψ, T (φ - I • ψ)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_I]
  ring_nf
  rw [I_sq]
  ring

theorem re_div_two_I (w : ℂ) : (w / (2 * I)).re = w.im / 2 := by
  simp [div_re, normSq]
  ring

theorem im_div_two_I (w : ℂ) : (w / (2 * I)).im = -w.re / 2 := by
  simp [div_im, normSq]
  ring

/-- The real part of `(⟪φ, T ψ⟫ - conj ⟪ψ, T φ⟫)/(2i)`. -/
theorem re_imPart_eq (T : E →L[ℂ] E) (φ ψ : E) :
    ((⟪φ, T ψ⟫_ℂ - starRingEnd ℂ ⟪ψ, T φ⟫_ℂ) / (2 * I)).re =
      ((⟪φ + ψ, T (φ + ψ)⟫_ℂ).im - (⟪φ - ψ, T (φ - ψ)⟫_ℂ).im) / 4 := by
  rw [re_div_two_I]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, sub_im, add_im,
    conj_im]
  ring

/-- The imaginary part of `(⟪φ, T ψ⟫ - conj ⟪ψ, T φ⟫)/(2i)`. -/
theorem im_imPart_eq (T : E →L[ℂ] E) (φ ψ : E) :
    ((⟪φ, T ψ⟫_ℂ - starRingEnd ℂ ⟪ψ, T φ⟫_ℂ) / (2 * I)).im =
      ((⟪φ - I • ψ, T (φ - I • ψ)⟫_ℂ).im - (⟪φ + I • ψ, T (φ + I • ψ)⟫_ℂ).im) / 4 := by
  rw [im_div_two_I]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_I, sub_im, add_im, sub_re, conj_re, mul_im, neg_im, neg_re, I_re, I_im,
    mul_re]
  simp only [add_re, mul_re, neg_re, neg_im, I_re, I_im]
  ring

end UnboundedSpectral.StoneFormula
