module

public import QD.Proofs.ContinuationLocal.Final

/-!
# Lemma 11.3: all coefficients at one level

The six families of coefficients of Lemma 11.3 (the noise and root drift of `C°_{τ'}`, of `𝒞_{τ'}` at a real
parameter, and `N_ι`, `Ψ_b`) have small entries far from the root, at one level of approximation
(proof of Lemma 11.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U U₂ w C : ℝ} {u k : ℕ} {S : Matrix Λ Λ ℝ} {s s' : ℝ}
  {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒬 : Matrix Λ Λ ℂ} {wQ : ℝ} {Δ vs : ℂ}

/-- Every coefficient of Lemma 11.3 has entries at most `B` farther than `D` from its root; those of `𝒞_{τ'}`
(with `Δ = 0`) when `Q` holds. -/
def Good (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vs : ℂ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Q : Prop) (D B : ℝ) : Prop :=
  ∀ r : Root Λ,
    (∀ ι : CubeDirection Λ M, ι.root = r →
      FarSmall r.site D B (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι) ∧ FarSmall r.site D B (pairNoise S s G₁ G₂ ι) ∧
        (Q → FarSmall r.site D B (M7.comparisonNoise S 𝒬 0 vs s s' G₁ G₂ ι))) ∧
    FarSmall r.site D B (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) ∧ FarSmall r.site D B (pairRootDrift S s G₁ G₂ r) ∧
      (Q → FarSmall r.site D B (M7.comparisonRootDrift S 𝒬 0 vs s s' G₁ G₂ r))

lemma FarSmall.mono {x0 : Λ} {D D' B B' : ℝ} {K : Matrix Λ Λ ℂ} (h : FarSmall x0 D B K) (hD : D ≤ D') (hB : B ≤ B') :
    FarSmall x0 D' B' K := fun x y hxy =>
  (h x y (hxy.imp (fun h => lt_of_le_of_lt hD h) (fun h => lt_of_le_of_lt hD h))).trans hB

lemma Good.mono {Q : Prop} {D D' B B' : ℝ} (h : Good S 𝒬 Δ vs s s' G₁ G₂ Q D B) (hD : D ≤ D') (hB : B ≤ B') :
    Good S 𝒬 Δ vs s s' G₁ G₂ Q D' B' := fun r =>
  ⟨fun ι hι => ⟨((h r).1 ι hι).1.mono hD hB, ((h r).1 ι hι).2.1.mono hD hB,
    fun hq => (((h r).1 ι hι).2.2 hq).mono hD hB⟩, (h r).2.1.mono hD hB, (h r).2.2.1.mono hD hB,
    fun hq => ((h r).2.2.2 hq).mono hD hB⟩

/-- All coefficients at one level. -/
theorem good_of_level (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hSs : (cplx S)ᵀ = cplx S)
    (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s) (hss1 : s' - s ≤ 1) (hτ0 : 0 ≤ 1 - s') (hτ1 : 1 - s' ≤ 1)
    (hG₁ : Ap W δ opn (Rng Prod.fst w) u G₁) (hG₂ : Ap W δ opn (Rng Prod.fst w) u G₂)
    (hI₁ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (hI₂ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hL : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (hR : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂)))
    (hQs : 𝒬ᵀ = 𝒬) (hQr : Rng id wQ 𝒬) (hQn : ‖𝒬‖ ≤ 1) (hwQ0 : 0 ≤ wQ) (hwQ : wQ ≤ U₂)
    (hc : ‖((1 - s' : ℝ) : ℂ) / (Δ + (1 - s' : ℝ) * vs)‖ ≤ W) (hα : ‖alphaTau (1 - s') Δ vs‖ ≤ W)
    (hv : ∀ x, ‖traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ W ^ (u + 1)) {Q : Prop} (hQ0 : Q → Δ = 0)
    (hF : Q → InvBound C (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S)))) :
    Good S 𝒬 Δ vs s s' G₁ G₂ Q (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) := by
  intro r
  obtain ⟨h1, h2, h3⟩ := farSmall_centred h hS hSs hs0 hs1 hss hss1 hτ0 hτ1 hG₁ hG₂ hI₁ hI₂ hL hR hQs hQr hQn hwQ0 hwQ
    hc hα hv r
  have hcomp : Q → (∀ ι : CubeDirection Λ M, ι.root = r →
      FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.comparisonNoise S 𝒬 0 vs s s' G₁ G₂ ι)) ∧
      FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.comparisonRootDrift S 𝒬 0 vs s s' G₁ G₂ r) := by
    intro hq
    have e := hQ0 hq
    subst e
    exact farSmall_comparison h hS hSs hs0 hs1 hss hss1 hτ0 hτ1 hG₁ hG₂ hI₁ hI₂ hL hR hQs hQr hQn hwQ0 hwQ hc hα hv
      (hF hq) r
  exact ⟨fun ι hι => ⟨(h1 ι hι).1, (h1 ι hι).2, fun hq => (hcomp hq).1 ι hι⟩, h2, h3, fun hq => (hcomp hq).2⟩

end QD.ContinuationLocal
