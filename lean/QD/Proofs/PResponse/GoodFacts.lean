module

public import QD.Proofs.PResponse.Facts
public import QD.Proofs.PResponse.Triples
public import QD.Proofs.PResponse.EqualKernel

/-!
# Proposition 17.1, Steps 3 and 5: facts read off `Good` at a net triple

* `g5_fact`: (G5) for the datum `[E₁+iη, E₂+iη]` gives, for every choice of the upper solutions (unique by Proposition 5.1),
  the
  same-sign error `≤ C_G M^{-0.43}` against the kernel `K_{s_J}(z₁, z₂)`, whose norm is bounded by `kernel_fact`.
* `kernel_fact`: `‖K_{s_J}(E₁+iη, E₂+iη)‖ ≤ 256/(4-A²) + ½` (`EqualKernel.norm_walkKernel_two_le`).
* `upsilon_fact`: "`‖υ‖_∞ ≤ CJ^{ν₀/2}` by (G1)": `|υ_x| ≤ J^{ν₀/2}/v_*` for the positive branch (unique by Proposition 5.1).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **(G5) at a net triple** for every choice of the upper solutions. -/
lemma g5_fact {Cpr ν₀ Cemp q₀ B γ₃ CG a e E k : ℝ} {c : Cond} {j : ℕ} {𝒢 : Finpartition Λ} {t : ℝ × ℝ × ℝ}
    {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hU : ∀ z : ℂ, ∀ g g' : Λ → ℂ, IsUpperSolution Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) z g →
      IsUpperSolution Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) z g' → g = g')
    (hK : ‖walkKernel (walkMatrix c Λ) (timeOf (lengthJ M B j)) (scStieltjes (up₁ t)) (scStieltjes (up₂ t))‖ ≤ k)
    (hG : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 [up₁ t, up₂ t] a e Hs) :
    ∀ ga : ℂ → Λ → ℂ, (∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) z (ga z)) →
      ∃ K : Matrix Λ Λ ℂ, sameSignError (tauOf (lengthJ M B j)) t.2.2
        (twoRes (shiftedResolvent Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) (up₁ t) (ga (up₁ t)))
          (shiftedResolvent Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) (up₂ t) (ga (up₂ t)))) K ≤
          CG * (M : ℝ) ^ (-Numbers.sameSignExp) ∧ ‖K‖ ≤ k := by
  intro ga hga
  unfold GoodAtLevel Good at hG
  obtain ⟨-, -, -, -, -, gZ, hsol, -, -, hds, -⟩ := hG
  have m1 : up₁ t ∈ [up₁ t, up₂ t] := by simp
  have m2 : up₂ t ∈ [up₁ t, up₂ t] := by simp
  have e1 : ga (up₁ t) = gZ (up₁ t) := hU _ _ _ (hga _ m1) (hsol _ m1)
  have e2 : ga (up₂ t) = gZ (up₂ t) := hU _ _ _ (hga _ m2) (hsol _ m2)
  obtain ⟨-, hs⟩ := hds _ m1 _ m2
  refine ⟨_, ?_, hK⟩
  rw [e1, e2]
  simpa using hs

/-- **The kernel bound at a net triple.** -/
lemma kernel_fact {A : ℝ} (hA : A < 2) {t : ℝ × ℝ × ℝ} (h₁ : |t.1| ≤ A) (h₂ : |t.2.1| ≤ A) (hη : 0 < t.2.2)
    (hη1 : t.2.2 ≤ 1) (hηA : t.2.2 ≤ √((4 - A ^ 2) / 64)) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s < 1)
    (hsmall : 16 * (|t.1 - t.2.1| / (2 * √((4 - A ^ 2) / 64))) * (1 - s)⁻¹ * (256 / (4 - A ^ 2)) ≤ 1 / 2) :
    ‖walkKernel (walkMatrix cf Λ) s (scStieltjes (up₁ t)) (scStieltjes (up₂ t))‖ ≤ 256 / (4 - A ^ 2) + 1 / 2 := by
  have e1 : up₁ t = ⟨t.1, t.2.2⟩ := Complex.ext (by simp) (by simp)
  have e2 : up₂ t = ⟨t.2.1, t.2.2⟩ := Complex.ext (by simp) (by simp)
  rw [e1, e2]
  exact norm_walkKernel_two_le hA h₁ h₂ hη hη1 hηA hcf hdeg hs hs1 hsmall

/-- **`|υ| ≤ J^{ν₀/2}/v_*` from (G1)** (proof of Proposition 17.1). -/
lemma upsilon_fact {Cpr ν₀ Cemp q₀ B γ₃ CG a e E v : ℝ} {c : Cond} {j : ℕ} {𝒢 : Finpartition Λ} {Z : List ℂ}
    {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hv : 0 < v)
    (hP : ∀ g g' : Λ → ℂ, IsPositiveBranch Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) E g →
      IsPositiveBranch Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) E g' → g' = g)
    (hG : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 Z a e Hs) :
    ∀ g : Λ → ℂ, IsPositiveBranch Hs (walkMatrix c Λ) (timeOf (lengthJ M B j)) E g →
      ∀ x, |massRatio g v x| ≤ lengthJ M B j ^ (ν₀ / 2) / v := by
  intro g hg x
  unfold GoodAtLevel Good at hG
  obtain ⟨-, -, g₀, hg₀, hreg, -⟩ := hG
  obtain rfl : g = g₀ := hP g₀ g hg₀ hg
  exact abs_massRatio_le hg.2.1.2 hv hreg.1.1.2.2 x

end QD.PResponse
