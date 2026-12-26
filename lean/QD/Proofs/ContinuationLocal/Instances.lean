module

public import QD.Proofs.ContinuationLocal.Generic
public import QD.Proofs.ContinuationLocal.CompSmooth
public import QD.Proofs.ContinuationLocal.Comparison
public import QD.Lib.CellAverage

/-!
# Lemma 11.3, Step 1: the zero sums of the coefficients of `C°_{τ'}` and `𝒞_{τ'}`

proof of Lemma 11.3: by (5.22) and Lemma 5.8 the sums of `C°_{τ'}` vanish along the curves of
Step 1, and at a real parameter so do those of `𝒞_{τ'}` ((5.34)); hence the cancellations.
-/

@[expose] public section

open scoped Matrix ComplexConjugate
open QD.Lib.TraceCalculus

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Step 1** for `C°_{τ'}`: its noise coefficients and root drifts have zero row and column sums. -/
theorem zeroSums_centred (hRes : QD.ResidualClaim.Stmt) (hSums : QD.M1Sums.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hbox : IsBox Λ) (c : Cond)
    (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) (hM : 0 < M) (s s' : ℝ)
    (hs0 : 0 ≤ s') (hs1 : s' ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (z₁ z₂ : ℂ) (hz1 : z₁.im = η)
    (hz2 : z₂.im = η) (hre1 : z₁.re ∈ Set.Icc a b) (hre2 : z₂.re ∈ Set.Icc a b)
    (hpos : 0 < ‖specGap z₁ (conj z₂)‖ + (1 - s')) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (g₁ g₂ : Λ → ℂ) (hA₁ : IsUnit (shiftedArg H (walkMatrix c Λ) s z₁ g₁))
    (hg₁ : ∀ x, g₁ x = siteTrace (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁) x)
    (hJ₁ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁)
      (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁) * cplx (walkMatrix c Λ))))
    (hA₂ : IsUnit (shiftedArg H (walkMatrix c Λ) s z₂ g₂))
    (hg₂ : ∀ x, g₂ x = siteTrace (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂) x)
    (hJ₂ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂)
      (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂) * cplx (walkMatrix c Λ))))
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁)
      (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂)ᴴ * cplx (walkMatrix c Λ)))) :
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
    let S := walkMatrix c Λ
    let G₁ := shiftedResolvent H S s z₁ g₁
    let G₂ := (shiftedResolvent H S s z₂ g₂)ᴴ
    let Δ := specGap z₁ (conj z₂)
    let vs := vStarPair (msc z₁) (mscLow z₂)
    let ZS : Matrix Λ Λ ℂ → Prop := fun K => (∀ x, ∑ y, K x y = 0) ∧ ∀ y, ∑ x, K x y = 0
    (∀ ι : CubeDirection Λ M, ZS (M7.centredCircNoise S (cellAverage 𝒢) Δ vs s s' G₁ G₂ ι)) ∧
    ∀ r : Root Λ, ZS (M7.centredCircRootDrift S (cellAverage 𝒢) Δ vs s s' G₁ G₂ r) := by
  intro msc mscLow S G₁ G₂ Δ vs ZS
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hcl x j)) hcd
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  refine zeroSums_generic S hS hsymm s s' z₁ z₂ H hH g₁ g₂ hA₁ hg₁ hJ₁ hA₂ hg₂ hJ₂ hX
    (M7.centredCircMap S (cellAverage 𝒢) (1 - s') Δ vs) Set.univ isOpen_univ (Set.mem_univ _)
    (contDiff_centredCircMap S (cellAverage 𝒢) (1 - s') Δ vs).contDiffOn ?_
  intro P hP φ₁ φ₂ Ψ₁ Ψ₂ x hHx hs₁ hs₂ hF₁ hF₂ hC _
  exact zeroSums_of_ward hSums hc0 hc1 ha hab hb hbox c hcl hcd 𝒢 s' hs0 hs1 η hη0 hη1 z₁ z₂ hz1 hz2 hre1 hre2 _ _
    (wardPair_alongU hRes hc0 hc1 hbox c hcl hcd hM s s' z₁ z₂ P hP φ₁ φ₂ Ψ₁ Ψ₂ x hHx hs₁ hs₂ hF₁ hF₂ hC) hpos

/-- **Step 1** for `𝒞_{τ'}` at a real parameter (`Δ = 0`): its noise coefficients and root drifts have zero row and
column sums. -/
theorem zeroSums_comparison (hRes : QD.ResidualClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) (c : Cond) (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    (hM : 0 < M) (s s' : ℝ) (hτ : 1 - s' ≠ 0) (z₁ z₂ : ℂ) (hΔ : specGap z₁ (conj z₂) = 0) (vs : ℂ) (hvs : vs ≠ 0)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (g₁ g₂ : Λ → ℂ) (hA₁ : IsUnit (shiftedArg H (walkMatrix c Λ) s z₁ g₁))
    (hg₁ : ∀ x, g₁ x = siteTrace (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁) x)
    (hJ₁ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁)
      (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁) * cplx (walkMatrix c Λ))))
    (hA₂ : IsUnit (shiftedArg H (walkMatrix c Λ) s z₂ g₂))
    (hg₂ : ∀ x, g₂ x = siteTrace (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂) x)
    (hJ₂ : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂)
      (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂) * cplx (walkMatrix c Λ))))
    (hX : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁)
      (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂)ᴴ * cplx (walkMatrix c Λ))))
    (hT : IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation (walkMatrix c Λ) (s' - s)
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s z₁ g₁) (shiftedResolvent H (walkMatrix c Λ) s z₂ g₂)ᴴ) *
        (1 - cplx (walkMatrix c Λ))))) :
    let S := walkMatrix c Λ
    let G₁ := shiftedResolvent H S s z₁ g₁
    let G₂ := (shiftedResolvent H S s z₂ g₂)ᴴ
    let ZS : Matrix Λ Λ ℂ → Prop := fun K => (∀ x, ∑ y, K x y = 0) ∧ ∀ y, ∑ x, K x y = 0
    (∀ ι : CubeDirection Λ M, ZS (M7.comparisonNoise S (cellAverage 𝒢) 0 vs s s' G₁ G₂ ι)) ∧
    ∀ r : Root Λ, ZS (M7.comparisonRootDrift S (cellAverage 𝒢) 0 vs s s' G₁ G₂ r) := by
  intro S G₁ G₂ ZS
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hcl x j)) hcd
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSt : Sᵀ = S := Matrix.ext fun i j => hsymm j i
  refine zeroSums_generic S hS hsymm s s' z₁ z₂ H hH g₁ g₂ hA₁ hg₁ hJ₁ hA₂ hg₂ hJ₂ hX
    (M7.comparisonMap S (cellAverage 𝒢) (1 - s') 0 vs) (compSet S (1 - s')) (isOpen_compSet S (1 - s')) hT
    (contDiffOn_comparisonMap S (cellAverage 𝒢) (1 - s') 0 vs) ?_
  intro P hP φ₁ φ₂ Ψ₁ Ψ₂ x hHx hs₁ hs₂ hF₁ hF₂ hC hWm
  have hW := wardPair_alongU hRes hc0 hc1 hbox c hcl hcd hM s s' z₁ z₂ P hP φ₁ φ₂ Ψ₁ Ψ₂ x hHx hs₁ hs₂ hF₁ hF₂ hC
  rw [hΔ] at hW
  exact comparison_zeroSums S hSt (cellAverage 𝒢) (QD.Lib.cellAverage_mulVec_one 𝒢) hτ hvs _ _ hW hWm

end QD.ContinuationLocal
