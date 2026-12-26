module

public import QD.Lib.M9FullCore.Full0
public import QD.Lib.M9FullCore.StepF

/-!
# Lemma 14.20: the operator-norm errors of the cube at the common parameter (Step 2)

proof of Lemma 14.20: "Thus the normalized conjugate error in operator norm … [is] `o_M(1)`, and the normalized
repeated error is at most …". `norm_wt_full_le` with the constant weight `1` (`wt_one`): the error `‖𝒳(G, G or Gᴴ) - K‖` of the
cube from those of subcubes, their row agreement near each site, the kernel locality and the tails.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ₁ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The error of the cube in operator norm** from those of subcubes. -/
theorem norm_twoRes_full_le (hM : 1 ≤ M) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {r : ℝ} (hrL : r ≤ L) (σ : Bool)
    (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (K₁ : Matrix Λ₁ Λ₁ ℂ) {e₀ η ηK tl₁ tl₂ kf Gb : ℝ} (he₀ : 0 ≤ e₀)
    (hη : 0 ≤ η) (hηK : 0 ≤ ηK) (htl₁0 : 0 ≤ tl₁) (htl₂0 : 0 ≤ tl₂) (hkf : 0 ≤ kf) (hGb : 0 ≤ Gb)
    (htl₁ : BlockTailsAtMost r tl₁ G₁) (hK₁ : ∀ y w : Λ₁, r < (supDist y.1 w.1 : ℝ) → ‖K₁ y w‖ ≤ kf)
    (hloc : ∀ x : Λ₁, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
      (K₂ : Matrix Λ₂ Λ₂ ℂ), ‖twoRes G₂ (sg σ G₂) - K₂‖ ≤ e₀ ∧ BlockTailsAtMost r tl₂ G₂ ∧
      (∀ y w : Λ₂, r < (supDist y.1 w.1 : ℝ) → ‖K₂ y w‖ ≤ kf) ∧ ‖G₂‖ ≤ Gb ∧
      ∀ y : Λ₁, (supDist y.1 x.1 : ℝ) ≤ L →
        ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η ∧ ‖(G₁ - extendByZero G₂) * siteProj M y‖ ≤ η ∧
        ∀ w : Λ₁, (supDist y.1 w.1 : ℝ) ≤ r → ‖K₁ y w - ext h K₂ y w‖ ≤ ηK) :
    ‖twoRes G₁ (sg σ G₁) - K₁‖ ≤
      √27 * ((e₀ + 1 * (Gb * tl₂ + Λ₁.card * kf)) + Λ₁.card * (1 * (η * (2 * ‖G₁‖ + η) + ηK))) +
        1 * (‖G₁‖ * tl₁ + Λ₁.card * kf) := by
  have h := norm_wt_full_le hM a hL hrL (fun _ => 1) zero_le_one (fun _ _ => by rw [norm_one]) σ G₁ K₁ he₀ hη hηK
    htl₁0 htl₂0 hkf hGb htl₁ hK₁ fun x => by
      obtain ⟨Λ₂, h, G₂, K₂, he, rest⟩ := hloc x
      exact ⟨Λ₂, h, G₂, K₂, by rwa [wt_one], rest⟩
  rwa [wt_one] at h

end QD.Lib.M9FullCore
