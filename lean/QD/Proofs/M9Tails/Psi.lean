module

public import QD.Proofs.M9Tails.Range
public import QD.Proofs.M9Tails.Comp
public import QD.Lib.M9RemovalSupport
public import QD.Lib.ContinuationInverses
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lemma 14.18: the inverse on the support expanded between components

With `G̃ = Ã⁻¹`, `G' = (Ã + V)⁻¹` and `Ψ = V - VG'V` ((14.29), `G' = G̃ - G̃ΨG̃`), `V` range one and supported on
`𝒜`, `P = P_𝒜`. Write `G̃_𝒜 = PG̃P = G̃₀ + Υ'` where `G̃₀` keeps the blocks inside the components (`QD.M9Tails.compLabel`) and
`Υ'` the blocks between components. Then `X = 1 + VG̃P` satisfies `XΨ = V`; with `X₀ = 1 + VG̃₀ = X(1 - ΨΥ')` and `Ψ₀ = X₀⁻¹V`:
"`Ψ₀ = (Id - ΨΥ')⁻¹Ψ`, `‖Ψ₀‖ ≤ 2‖Ψ‖`, `Ψ = (Id + Ψ₀Υ')⁻¹Ψ₀`. Expand the last inverse": `Ψ = Ψ₀ - Ψ₀Υ'Ψ`, so
`Ψ = ∑_{k<K} (-Ψ₀Υ')^k Ψ₀ + (-Ψ₀Υ')^K Ψ`. `Ψ₀` is block diagonal in the components, so its blocks have range below `|𝒜|ρ`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The expansion of a solution of `Ψ = Ψ₀ + TΨ`. -/
lemma eq_series_of_eq {R : Type*} [Ring R] {Ψ Ψ₀ T : R} (h : Ψ = Ψ₀ + T * Ψ) (K : ℕ) :
    Ψ = ∑ k ∈ range K, T ^ k * Ψ₀ + T ^ K * Ψ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : T ^ K * Ψ = T ^ K * Ψ₀ + T ^ (K + 1) * Ψ := by
      conv_lhs => rw [h]
      rw [mul_add, pow_succ, mul_assoc]
    rw [sum_range_succ, add_assoc, ← e]
    exact ih

section Support

variable {At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} (ρ : ℕ)

/-- `Ψ = V - VG'V`. -/
noncomputable def psiOf (At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  V - V * (At + V)⁻¹ * V

/-- `G̃₀`: the blocks of `P_𝒜 G̃ P_𝒜` inside the components. -/
noncomputable def gInside (A : Finset (Fin 3 → ℤ)) (At : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  labelMask (compLabel A ρ) (orbProjSet M A * At⁻¹ * orbProjSet M A)

/-- `Υ'`: the blocks of `P_𝒜 G̃ P_𝒜` between components. -/
noncomputable def gBetween (A : Finset (Fin 3 → ℤ)) (At : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbProjSet M A * At⁻¹ * orbProjSet M A - gInside ρ A At

/-- `Ψ₀ = (1 + VG̃₀)⁻¹ V`. -/
noncomputable def psiInside (A : Finset (Fin 3 → ℤ)) (At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (1 + V * gInside ρ A At)⁻¹ * V

variable (hAt : IsUnit At) (hA' : IsUnit (At + V)) (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A)

include hVA in
lemma proj_psiOf : orbProjSet M A * psiOf At V = psiOf At V ∧ psiOf At V * orbProjSet M A = psiOf At V := by
  obtain ⟨h1, h2⟩ := QD.Lib.M9RemovalSupport.proj_mul_of_support (M := M) hVA
  constructor
  · rw [psiOf, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
  · rw [psiOf, Matrix.sub_mul, Matrix.mul_assoc, h2]

include hAt hA' hVA in
/-- `X Ψ = V` for `X = 1 + VG̃P`. -/
lemma mulX_psiOf : (1 + V * At⁻¹ * orbProjSet M A) * psiOf At V = V := by
  have h := QD.Lib.M9RemovalSupport.mul_inv_mul_psi hAt hA'
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, (proj_psiOf hVA).1]
  rw [← psiOf] at h
  rw [h]
  abel

include hAt hA' hVA in
lemma isUnit_X : IsUnit (1 + V * At⁻¹ * orbProjSet M A) := by
  obtain ⟨h1, -⟩ := QD.Lib.M9RemovalSupport.proj_mul_of_support (M := M) hVA
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, h1]
  have e : 1 + V * At⁻¹ = (At + V) * At⁻¹ := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAt)]
  rw [e, ← Matrix.isUnit_iff_isUnit_det]
  exact hA'.mul (Matrix.isUnit_nonsing_inv_iff.2 hAt)

include hAt hA' hVA in
lemma psiOf_eq_inv : psiOf At V = (1 + V * At⁻¹ * orbProjSet M A)⁻¹ * V := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_X hAt hA' hVA)
  calc psiOf At V = ((1 + V * At⁻¹ * orbProjSet M A)⁻¹ * (1 + V * At⁻¹ * orbProjSet M A)) * psiOf At V := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = (1 + V * At⁻¹ * orbProjSet M A)⁻¹ * V := by rw [Matrix.mul_assoc, mulX_psiOf hAt hA' hVA]

include hVA in
lemma X_eq : 1 + V * At⁻¹ * orbProjSet M A = (1 + V * gInside ρ A At) + V * gBetween ρ A At := by
  obtain ⟨-, h2⟩ := QD.Lib.M9RemovalSupport.proj_mul_of_support (M := M) hVA
  rw [gBetween, add_assoc, ← Matrix.mul_add, add_sub_cancel]
  conv_lhs => rw [← h2]
  simp only [Matrix.mul_assoc]

section Small

variable {ρ}
variable {ψ υ : ℝ} (hψ : ‖psiOf At V‖ ≤ ψ) (hυ : ‖gBetween ρ A At‖ ≤ υ) (hψυ : ψ * υ ≤ 1 / 4)

include hψ hυ hψυ in
lemma norm_psi_mul_le : ‖psiOf At V * gBetween ρ A At‖ ≤ 1 / 4 :=
  (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hψ hυ (norm_nonneg _) ((norm_nonneg _).trans hψ)).trans hψυ)

include hAt hA' hVA hψ hυ hψυ in
/-- `X₀ = X(1 - ΨΥ')` and `Ψ₀ = (1 - ΨΥ')⁻¹Ψ`. -/
lemma psiInside_eq : IsUnit (1 + V * gInside ρ A At) ∧
    psiInside ρ A At V = (1 - psiOf At V * gBetween ρ A At)⁻¹ * psiOf At V := by
  obtain ⟨hu, -⟩ := QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le (norm_psi_mul_le hψ hυ hψυ)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hX := isUnit_X hAt hA' hVA
  have e : 1 + V * gInside ρ A At = (1 + V * At⁻¹ * orbProjSet M A) * (1 - psiOf At V * gBetween ρ A At) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mulX_psiOf hAt hA' hVA, X_eq ρ hVA]
    abel
  refine ⟨e ▸ hX.mul hu, ?_⟩
  rw [psiInside, e, Matrix.mul_inv_rev, Matrix.mul_assoc, ← psiOf_eq_inv hAt hA' hVA]

include hAt hA' hVA hψ hυ hψυ in
lemma norm_psiInside_le : ‖psiInside ρ A At V‖ ≤ 2 * ψ := by
  obtain ⟨-, hn⟩ := QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le (norm_psi_mul_le hψ hυ hψυ)
    (by norm_num : (1 / 4 : ℝ) < 1)
  rw [(psiInside_eq hAt hA' hVA hψ hυ hψυ).2]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  calc ‖(1 - psiOf At V * gBetween ρ A At)⁻¹‖ * ‖psiOf At V‖ ≤ (1 - 1 / 4)⁻¹ * ψ :=
        mul_le_mul hn hψ (norm_nonneg _) (by norm_num)
    _ ≤ 2 * ψ := by nlinarith

include hAt hA' hVA hψ hυ hψυ in
/-- **`Ψ = Ψ₀ - Ψ₀Υ'Ψ`**, hence the expansion with `K` terms. -/
lemma psiOf_series (K : ℕ) :
    psiOf At V = ∑ k ∈ range K, (-(psiInside ρ A At V * gBetween ρ A At)) ^ k * psiInside ρ A At V +
      (-(psiInside ρ A At V * gBetween ρ A At)) ^ K * psiOf At V := by
  refine eq_series_of_eq ?_ K
  obtain ⟨hX0, -⟩ := psiInside_eq hAt hA' hVA hψ hυ hψυ
  have hX := isUnit_X hAt hA' hVA
  have h := QD.Lib.M9RemovalWard.inv_sub_inv_eq hX0 hX
  have e1 := psiOf_eq_inv hAt hA' hVA
  have e2 : (1 + V * At⁻¹ * orbProjSet M A)⁻¹ = (1 + V * gInside ρ A At)⁻¹ +
      (1 + V * gInside ρ A At)⁻¹ * ((1 + V * gInside ρ A At) - (1 + V * At⁻¹ * orbProjSet M A)) *
        (1 + V * At⁻¹ * orbProjSet M A)⁻¹ := by
    rw [← h]; abel
  have e3 : (1 + V * gInside ρ A At) - (1 + V * At⁻¹ * orbProjSet M A) = -(V * gBetween ρ A At) := by
    rw [X_eq ρ hVA]; abel
  calc psiOf At V = (1 + V * At⁻¹ * orbProjSet M A)⁻¹ * V := e1
    _ = ((1 + V * gInside ρ A At)⁻¹ + (1 + V * gInside ρ A At)⁻¹ * (-(V * gBetween ρ A At)) *
          (1 + V * At⁻¹ * orbProjSet M A)⁻¹) * V := by
        conv_lhs => rw [e2]
        rw [e3]
    _ = psiInside ρ A At V + -(psiInside ρ A At V * gBetween ρ A At) * psiOf At V := by
        rw [e1, psiInside]
        noncomm_ring

end Small

end Support

end QD.M9Tails
