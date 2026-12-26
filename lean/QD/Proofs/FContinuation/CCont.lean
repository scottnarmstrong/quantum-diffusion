module

public import QD.Lib.CoeffContinuity
public import QD.Lib.ModDirection
public import QD.Lib.ResidualAlgebra
public import QD.Defs.M4.Setting
public import QD.Lib.FContinuationShared

/-!
# Proposition 11.5, part (c): continuity of the displaced drift along a path

Source: (integration by parts needs the drift of (7.47) continuous in time). Along a path on which
the resolvent `G` is continuous and `1 - τ X⁺⁺ S` is invertible, the displaced residual drift of `X⁺ = 𝒳(G, G^*)` is continuous
(`continuousOn_displacedDrift`): it is the sum of the root drifts (`QD.Lib.ResidualAlgebra.sum_pairRootDrift`), whose continuity is
`QD.Lib.CoeffContinuity`; the inverse at `G^*` is the conjugate of the one at `G` (`isUnit_conj`). The resolvent of a branch
solution is defined (`QD.Lib.FContinuationShared.isUnit_of_branch`).
-/

@[expose] public section

open Set
open scoped NNReal Matrix

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma isUnit_conj {S : Matrix Λ Λ ℝ} {c : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : IsUnit (1 - (c : ℂ) • (twoRes G G * cplx S))) : IsUnit (1 - (c : ℂ) • (twoRes Gᴴ Gᴴ * cplx S)) := by
  rw [QD.Lib.twoRes_conjTranspose, ← QD.Lib.one_sub_map_star]
  exact h.map (starRingEnd ℂ).mapMatrix

lemma continuous_siteDisplace (k : Fin 3 → ℕ) : Continuous (siteDisplace (Λ := Λ) k) := by
  unfold siteDisplace
  exact continuous_pi fun x => continuous_pi fun y => continuous_const.mul ((continuous_apply y).comp (continuous_apply x))

/-- **The displaced drift is continuous along the path.** -/
theorem continuousOn_displacedDrift {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    {η : ℝ} {I : Set ℝ≥0} (hpos : ∀ t ∈ I, 0 < 1 - (t : ℝ) + η) {G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : ContinuousOn G I)
    (hu : ∀ t ∈ I, IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (G t) (G t) * cplx S))) (i : Fin 3) :
    ContinuousOn (fun t : ℝ≥0 => (((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
      siteDisplace (Pi.single i 200) (M3.residualDrift S t (G t) (G t)ᴴ Finset.univ)) I := by
  have hs : ContinuousOn (fun t : ℝ≥0 => (t : ℝ)) I := NNReal.continuous_coe.continuousOn
  have hGc : ContinuousOn (fun t => (G t)ᴴ) I := QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG
  have hres : ContinuousOn (fun t : ℝ≥0 => M3.residualDrift S t (G t) (G t)ᴴ Finset.univ) I := by
    have e : (fun t : ℝ≥0 => M3.residualDrift S t (G t) (G t)ᴴ Finset.univ) =
        fun t : ℝ≥0 => ∑ b : Root Λ, pairRootDrift S t (G t) (G t)ᴴ b := by
      funext t
      exact (QD.Lib.ResidualAlgebra.sum_pairRootDrift S hS hsymm t (G t) (G t)ᴴ Finset.univ).symm
    rw [e]
    exact continuousOn_finsetSum _ fun b _ =>
      QD.Lib.CoeffContinuity.continuousOn_pairRootDrift hs hG hGc hu (fun t ht => isUnit_conj (hu t ht)) b
  have hh : ContinuousOn (fun t : ℝ≥0 => heightLength (1 - (t : ℝ)) η) I := by
    unfold heightLength
    exact ((continuousOn_const.sub hs).add continuousOn_const).rpow_const fun t ht => Or.inl (hpos t ht).ne'
  have hinv : ContinuousOn (fun t : ℝ≥0 => (heightLength (1 - (t : ℝ)) η ^ 202)⁻¹) I :=
    (hh.pow 202).inv₀ fun t ht => pow_ne_zero _ (Real.rpow_pos_of_pos (hpos t ht) _).ne'
  exact (Complex.continuous_ofReal.comp_continuousOn hinv).smul ((continuous_siteDisplace _).comp_continuousOn hres)

end QD.FContinuation
