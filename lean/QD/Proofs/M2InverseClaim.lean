module

public import QD.Statements.M2.M2InverseClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Ito
public import QD.Proofs.M2InverseClaim.Paths

/-!
# Proof of `M2InverseClaim`: the differential of the inverse shifted resolvent

`G⁻¹ = H' - z - τ diag(S g)`, so only the product `τ g` with `τ = 1 - s` needs a computation. Itô's formula for
`φ(s, x) = (1 - s) x` at the state `(s, N^g_s)` gives the integral of `τ β_g`; linearity of the Itô integral adds `N^H`; and the
finite-variation part of `g` is integrated by parts pathwise. The tools for the Itô integral are in `QD.Lib.Ito`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M2InverseClaim

open QD.Lib.Ito

theorem proof : QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.M2InverseClaim.Stmt := by
  intro hIto hEx Ω mΩ P ℱ κ _ W hW Λ M S z s₀ σ _ H NH DH BH g Ng Dg βg hNH hNg hint hdec A drift
  obtain ⟨C, hC, hCae⟩ := exists_itoIntegral_one_sub hIto hW hNg
  let toPi : Matrix (Λ × Fin M) (Λ × Fin M) ℂ ≃ₗ[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) := (Matrix.ofLinearEquiv ℝ).symm
  let Lc : (Λ → ℂ) →ₗ[ℂ] Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    { toFun := fun x => orbDiag (cplx S *ᵥ x)
      map_add' := fun x y => by
        ext p q
        simp only [orbDiag, Matrix.mulVec_add, Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a x => by
        ext p q
        simp [orbDiag, Matrix.mulVec_smul, Matrix.diagonal_apply] }
  have hLc : ∀ x, orbDiag (cplx S *ᵥ x) = Lc x := fun _ => rfl
  have hsm : ∀ (s : ℝ) (x : Λ → ℂ), ((1 - s : ℝ) : ℂ) • orbDiag (M := M) (cplx S *ᵥ x) = Lc ((1 - s) • x) := by
    intro s x
    rw [hLc, ← map_smul, Complex.coe_smul]
  let L : (Λ → ℂ) →ₗ[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) := toPi.toLinearMap ∘ₗ Lc.restrictScalars ℝ
  obtain ⟨-, -, -, hlin, -⟩ := hEx Ω mΩ P ℱ κ W hW (Λ × Fin M → Λ × Fin M → ℂ)
  have hsum := hlin _ _ _ _ 1 (-1) (isItoIntegral_linearMap hNH toPi.toLinearMap) (isItoIntegral_linearMap hC L)
  have hNA := isItoIntegral_linearMap hsum toPi.symm.toLinearMap
  let NA : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => NH t ω - Lc (C t ω)
  have hNAeq : ∀ t ω, toPi.symm ((1 : ℝ) • toPi (NH t ω) + (-1 : ℝ) • L (C t ω)) = NA t ω := by
    intro t ω
    simp [L, NA, sub_eq_add_neg]
  have hBeq : ∀ i (s : ℝ≥0) ω, toPi.symm ((1 : ℝ) • toPi (BH i s ω) + (-1 : ℝ) • L ((1 - (s : ℝ)) • βg i s ω))
      = BH i s ω - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ βg i s ω) := by
    intro i s ω
    rw [hsm]
    simp [L, sub_eq_add_neg]
  refine ⟨NA, ?_, ?_⟩
  · simp only [LinearEquiv.coe_coe, hNAeq, hBeq] at hNA
    exact hNA
  filter_upwards [hint, hdec, hCae] with ω hint hdec hCω
  intro t hst htσ
  have hle : ∀ u : ℝ≥0, u ≤ t → (u : WithTop ℝ≥0) ≤ σ ω := fun u hu => (WithTop.coe_le_coe.2 hu).trans htσ
  obtain ⟨hDH, hDg⟩ := hint t hst htσ
  obtain ⟨hNc, hCt⟩ := hCω
  obtain ⟨hg, hprod⟩ := one_sub_smul_path (g := fun u => g u ω) (N := fun u => Ng u ω) (D := fun u => Dg u ω)
    (C := fun u => C u ω) hst hNc hDg (fun u hu hut => (hdec u hu (hle u hut)).2) hCt
  have hDg' : IntervalIntegrable (fun s : ℝ => (1 - (s.toNNReal : ℝ)) • Dg s.toNNReal ω) volume s₀ t := by
    refine IntervalIntegrable.continuousOn_smul hDg (Continuous.continuousOn ?_)
    exact continuous_const.sub (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hv := hg.sub hDg'
  let Lcl : (Λ → ℂ) →L[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) := LinearMap.toContinuousLinearMap L
  have hLv : IntervalIntegrable (fun s : ℝ => L (g s.toNNReal ω - (1 - (s.toNNReal : ℝ)) • Dg s.toNNReal ω))
      volume s₀ t := ⟨Lcl.integrable_comp hv.1, Lcl.integrable_comp hv.2⟩
  have hdrift : (fun s => drift s ω) = fun s => toPi (DH s ω) + L (g s ω - (1 - (s : ℝ)) • Dg s ω) := by
    funext s
    change toPi (DH s ω + orbDiag (cplx S *ᵥ g s ω) - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ Dg s ω)) = _
    rw [hsm, hLc, add_sub_assoc, ← map_sub, map_add]
    rfl
  have hdint : IntervalIntegrable (fun s : ℝ => drift s.toNNReal ω) volume s₀ t := by
    have h := hDH.add hLv
    rw [show (fun s : ℝ => drift s.toNNReal ω) = _ from
      funext fun s => congrFun hdrift s.toNNReal]
    exact h
  refine ⟨hdint, ?_⟩
  have hTI : Matrix.of (timeIntegral (fun s => drift s ω) s₀ t) =
      Matrix.of (timeIntegral (fun s => toPi (DH s ω)) s₀ t) +
        Lc (timeIntegral (fun s => g s ω - (1 - (s : ℝ)) • Dg s ω) s₀ t) := by
    have h : timeIntegral (fun s => drift s ω) s₀ t = timeIntegral (fun s => toPi (DH s ω)) s₀ t +
        L (timeIntegral (fun s => g s ω - (1 - (s : ℝ)) • Dg s ω) s₀ t) := by
      have hL := Lcl.intervalIntegral_comp_comm hv
      rw [hdrift]
      unfold timeIntegral
      refine (intervalIntegral.integral_add hDH hLv).trans ?_
      exact congrArg _ hL
    rw [h]
    rfl
  have hH : H t ω = H s₀ ω + (NH t ω - NH s₀ ω) + Matrix.of (timeIntegral (fun s => toPi (DH s ω)) s₀ t) :=
    (hdec t hst htσ).1
  have hA : ∀ u : ℝ≥0, A u ω = H u ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - Lc ((1 - (u : ℝ)) • g u ω) := by
    intro u
    rw [← hsm]
    rfl
  have hZ := congrArg Lc hprod
  simp only [map_sub] at hZ
  rw [hTI, hA t, hA s₀, hH, sub_eq_iff_eq_add.1 hZ]
  simp only [NA]
  abel

end QD.M2InverseClaim
