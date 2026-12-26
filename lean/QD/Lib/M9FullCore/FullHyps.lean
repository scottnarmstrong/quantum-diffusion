module

public import QD.Lib.M9FullCore.FullZ0
public import QD.Lib.M9FullCore.Disp
public import QD.Lib.M9FullCore.SubStep
public import QD.Lib.M9RemovalProfile

/-!
# Lemma 14.20: the hypotheses of Lemma 14.19 on the full cube at `z₀ = E + iJ^{-10}` (Step 2)

proof of Lemma 14.20: "… so Lemma 14.19 applies on the full cube with old parameter `E + iJ^{-10}`".
`change_hyps_full` turns the conclusions of `full_z0` (block bounds `B + η`, imaginary floor `c - η`, tails, both errors in
operator norm, the weighted displacement error), the cell root mean squares and the numerical conditions (`η` below half of the
smallest profile bound and of the floor, the normalized errors at most `ε`) into the hypotheses of Lemma 14.19 at `z₀`, with
`C₁ = 2C₂`, written with its `mOf`. `profile_ge`: the profile at distance `≤ D` is at least `(1 + D)^{-(1+q)/2}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A lower bound of the profile at distance at most `D` (from `M9RemovalProfile.rpow_le_profile`). -/
lemma profile_ge {Cpr q J D : ℝ} (hL : 1 ≤ Cpr * q * J) (hq : 0 ≤ q) {x y : Fin 3 → ℤ} (hxy : (supDist x y : ℝ) ≤ D) :
    (1 + D) ^ (-((q + 1) / 2)) ≤ profile Cpr q J x y := by
  refine le_trans ?_ (QD.Lib.M9RemovalProfile.rpow_le_profile hq hL x y)
  exact Real.rpow_le_rpow_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) (supDist x y); linarith) (by linarith)
    (by linarith)

/-- **The hypotheses of Lemma 14.19 on the full cube at `z₀`**, `C₁ = 2C₂`. -/
theorem change_hyps_full {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s τ J Cpr qMid γ₁ C₂ η ε
    e₀ r₁ tl₁ : ℝ} {z₀ : ℂ} {g₀ : Λ → ℂ} {𝒢 : Finpartition Λ} {disp : Fin 3 → ℝ}
    (hz₀ : 0 < z₀.im) (hup : IsUpperSolution H S s z₀ g₀) (hJ : 0 < J) (hτ : 0 ≤ τ)
    (hblk : ∀ y w : Λ, matOpNorm (block (shiftedResolvent H S s z₀ g₀) y w) ≤
      C₂ * J ^ γ₁ * profile Cpr qMid J y.1 w.1 + η)
    (him : ∀ y : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H S s z₀ g₀) y y) -
      ((C₂⁻¹ * J ^ (-γ₁) - η : ℝ) : ℂ) • 1))
    (hηp : ∀ y w : Λ, η ≤ C₂ * J ^ γ₁ * profile Cpr qMid J y.1 w.1) (hηc : η ≤ (2 * C₂)⁻¹ * J ^ (-γ₁))
    (hX : ∀ σ, ‖twoRes (shiftedResolvent H S s z₀ g₀) (sg σ (shiftedResolvent H S s z₀ g₀)) -
      (if σ then walkKernel S s (scStieltjes z₀) (scStieltjes z₀)
        else walkKernel S s (scStieltjes z₀) (conj (scStieltjes z₀)))‖ ≤ e₀)
    (hτe : τ * e₀ ≤ ε)
    (hrms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₀ (scStieltjes z₀) ≤ ε)
    (hdisp : ∀ k, displacementError τ z₀.im k (twoRes (shiftedResolvent H S s z₀ g₀) (shiftedResolvent H S s z₀ g₀)ᴴ)
      (walkKernel S s (scStieltjes z₀) (conj (scStieltjes z₀))) ≤ disp k) (hdC : ∀ k, disp k ≤ 2 * C₂)
    (htail : BlockTailsAtMost r₁ tl₁ (shiftedResolvent H S s z₀ g₀)) :
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let G₀ := shiftedResolvent H S s z₀ g₀
    M4.IsStabilityBranch H S s z₀ g₀ ∧
    (∀ x y : Λ, matOpNorm (block G₀ x y) ≤ (2 * C₂) * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
    (∀ x : Λ, Matrix.PosSemidef (matImPart (block G₀ x x) - ((((2 * C₂)⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
    τ * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel S s (mOf z₀) (conj (mOf z₀))) ≤ ε ∧
    τ * matOpNorm (twoRes G₀ G₀ - walkKernel S s (mOf z₀) (mOf z₀)) ≤ ε ∧
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g₀ (mOf z₀) ≤ ε) ∧
    (∀ k, displacementError τ z₀.im k (twoRes G₀ G₀ᴴ) (walkKernel S s (mOf z₀) (conj (mOf z₀))) ≤ 2 * C₂) ∧
    BlockTailsAtMost r₁ tl₁ G₀ := by
  intro mOf G₀
  have hm : mOf z₀ = scStieltjes z₀ := by
    change (if z₀.im = 0 then mscBoundary z₀.re else scStieltjes z₀) = scStieltjes z₀
    rw [ite_eq_right_iff.2 (fun h => absurd h hz₀.ne')]
  rw [hm]
  have hJγ : 0 < J ^ (-γ₁) := Real.rpow_pos_of_pos hJ _
  have hb : ∀ x y : Λ, matOpNorm (block G₀ x y) ≤ (2 * C₂) * J ^ γ₁ * profile Cpr qMid J x.1 y.1 := fun x y => by
    have := hblk x y
    have := hηp x y
    linarith
  have hi : ∀ x : Λ, Matrix.PosSemidef (matImPart (block G₀ x x) - ((((2 * C₂)⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1) := by
    intro x
    have hle : (2 * C₂)⁻¹ * J ^ (-γ₁) ≤ C₂⁻¹ * J ^ (-γ₁) - η := by
      have : (2 * C₂)⁻¹ = C₂⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
      rw [this] at hηc ⊢
      nlinarith
    have hsplit : matImPart (block G₀ x x) - ((((2 * C₂)⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1 =
        (matImPart (block G₀ x x) - ((C₂⁻¹ * J ^ (-γ₁) - η : ℝ) : ℂ) • 1) +
          ((C₂⁻¹ * J ^ (-γ₁) - η - (2 * C₂)⁻¹ * J ^ (-γ₁) : ℝ) : ℂ) • 1 := by
      push_cast
      module
    rw [hsplit]
    refine (him x).add (Matrix.PosSemidef.one.smul ?_)
    exact_mod_cast sub_nonneg.2 hle
  have hXp : τ * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel S s (scStieltjes z₀) (conj (scStieltjes z₀))) ≤ ε := by
    have := hX false
    simp only [sg, Bool.false_eq_true, ite_false] at this
    rw [QD.Lib.Moment.matOpNorm_eq_norm]
    nlinarith
  have hXpp : τ * matOpNorm (twoRes G₀ G₀ - walkKernel S s (scStieltjes z₀) (scStieltjes z₀)) ≤ ε := by
    have := hX true
    simp only [sg, ite_true] at this
    rw [QD.Lib.Moment.matOpNorm_eq_norm]
    nlinarith
  exact ⟨Or.inl hup, hb, hi, hXp, hXpp, hrms, fun k => (hdisp k).trans (hdC k), htail⟩

end QD.Lib.M9FullCore
