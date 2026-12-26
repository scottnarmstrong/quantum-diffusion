module

public import QD.Proofs.M9Cells.Convert
public import QD.Lib.Semicircle

/-!
# The auxiliary estimates for long cell sides, from Lemma 14.3

§14.3: for `ℓ ≥ J₀^{b₃}`, "use Lemma 14.3 at the level of `M9PrecedingClaim`". At time one
the length is `h = k ≥ J_i^{40}`, so the profile clause of (11.17) applies, and the conjugate distance on the grid of
level `i` is at most `ε`.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace QD.M9Cells

variable {Λa : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clauses of Lemma 14.3 at time one give `AuxGood`. -/
lemma auxGood_of_earlier {Sa : Matrix Λa Λa ℝ} {H : Matrix (Λa × Fin M) (Λa × Fin M) ℂ} {E c₀ Ji Cpr q₁ : ℝ} {k r : ℕ}
    {𝒬 : Matrix Λa Λa ℂ} (hk : 0 < k) (hc₀ : 0 ≤ c₀) (hJk : Ji ^ (40 : ℝ) ≤ k)
    (hfar : ∀ x y : Fin 3 → ℤ, r ≤ supDist x y → Ji ^ (25 : ℝ) * profile Cpr q₁ k x y ≤ (k : ℝ) ^ (-100 : ℝ))
    (hex : ∃ g : Λa → ℂ, IsUpperSolution H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g)
    (hall : ∀ g : Λa → ℂ, IsUpperSolution H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g →
      distFromWalk Sa 𝒬 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ (conj (⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ : ℂ))
          (scStieltjes ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩) (scStieltjes (conj (⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ : ℂ))) g
          (fun x => conj (g x))
          (twoRes (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g)
            (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g)ᴴ) ≤ ENNReal.ofReal c₀ ∧
      (Ji ^ (40 : ℝ) ≤ heightLength (1 - 1) ((k : ℝ) ^ (-2 : ℝ)) → ∀ x y : Λa,
        matOpNorm (block (shiftedResolvent H Sa 1 ⟨E, (k : ℝ) ^ (-2 : ℝ)⟩ g) x y) ≤
          Ji ^ (25 : ℝ) * profile Cpr q₁ (heightLength (1 - 1) ((k : ℝ) ^ (-2 : ℝ))) x.1 y.1)) :
    AuxGood Sa H E k c₀ r := by
  obtain ⟨g, hg⟩ := hex
  obtain ⟨hd, hb⟩ := hall g hg
  rw [QD.Lib.Semicircle.scStieltjes_conj] at hd
  rw [heightLength_one hk] at hb
  exact auxGood_of_bounds hk hc₀ hd fun x y hxy => (hb hJk x y).trans (hfar x.1 y.1 hxy)

end QD.M9Cells
