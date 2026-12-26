module

public import QD.Proofs.M8Tail.LiveOf
public import QD.Proofs.M8Tail.LiveBounds

/-!
# An unstopped time-side is in the live set (§13.2, Step 1 of Lemma 13.9)

"At every reached `s'` under consideration ..." — before the stop every clause of the stopping rule holds strictly, so the state
`(t, H, Ĥ_{s₀})` of the comparison path lies in the closed set `liveSet` of `stretch_ito` (reference: the initial data, `ε₂ = μ`,
`υ = ℓ_in^{-0.04}`, `b = ℓ_in^{-0.01}`, `R = M8.radius ℓ_in`).

`mem_liveSet_of_stop`: `M8.StopClausesAt` at `(t, H)` with the initial estimate of `H₀` and the upper solutions `g₀` give
`(t, H, H₀) ∈ liveSet` at the parameter `z_j`, for `t ∈ [t₀, t₁]` (the numerical side conditions are those of
`liveAt_of_clauses`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The strict stop clauses put the state in the live set.** -/
theorem mem_liveSet_of_stop (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A B t t₀ t₁ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar qm : ℕ}
    {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hA : A < 2) (hre : |(M8.param E ℓ j).re| ≤ A) (him1 : (M8.param E ℓ j).im ≤ 1) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hs00 : 0 ≤ M8.startTime ℓin) (hs01 : M8.startTime ℓin ≤ 1)
    (hτ : (1 - t) * (256 / (4 - A ^ 2)) ≤ 1 / 4) (hμ : μ ≤ 1 / 4) (hR : 1 ≤ M8.radius ℓin)
    (hb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hb' : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin)⁻¹ - (M8.radius ℓin ^ 2)⁻¹) (hL : 0 < ℓin) (hq : 0 ≤ qin) (hC : 0 ≤ Cpr)
    (hB : (M8.param E ℓ j).im⁻¹ ≤ B) (hBR : M8.radius ℓin ^ 2 ≤ B) (hBK : 256 / (4 - A ^ 2) ≤ B)
    (hH₀ : H₀.IsHermitian) (hIE : M8.InitialEstimate (walkMatrix cf Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀)
    (hg₀ : ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution H₀ (walkMatrix cf Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    (hH : H.IsHermitian) (hstop : M8.StopClausesAt (walkMatrix cf Λ) 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H qm)
    (htt : t ∈ Set.Icc t₀ t₁) :
    (t, H, H₀) ∈ liveSet (walkMatrix cf Λ) (M8.param E ℓ j) (scStieltjes (M8.param E ℓ j)) (M8.startTime ℓin)
      (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ))) (ℓin ^ (-0.01 : ℝ)) B t₀ t₁ := by
  obtain ⟨g, hg, hd1, hd2, hd3, -, hJ, -, -⟩ := hstop j hj
  have hcl := initial_clauses hM hcf hdeg hH₀ hs00 hs01 hIE hg₀ hj
  have hlive := liveAt_of_clauses hM hcf hdeg hA hre him1 ht ht1 hs01 hτ hμ le_rfl hR hb hb' hL hq hH hH₀ hg
    (hg₀ j hj) hcl.1 hC hd1 hd2 hd3 hJ hB hBR hBK
  rw [← frozenLen_eq (t₁ := t₁) htt.2] at hlive
  exact ⟨htt, _, _, _, _, _, _, hlive⟩

end QD.M8Tail
