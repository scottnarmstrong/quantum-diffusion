module

public import QD.Proofs.ContinuationLocal.Build

/-!
# Lemma 11.3: the entry bounds at one level of approximation

From a `Level` (`QD.ContinuationLocal.Level`), band approximations of `G₁`, `G₂` and the bounds of Step 2, the entries of the
coefficients of `C°_{τ'}`, `𝒞_{τ'}`, `N_ι` and `Ψ_b` farther than `12U + 5U₂` from the root are at most `W^{2200u}δ`
(proof of Lemma 11.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U U₂ w C : ℝ} {u k : ℕ} {S : Matrix Λ Λ ℝ} {s s' : ℝ}
  {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒬 : Matrix Λ Λ ℂ} {wQ : ℝ} {Δ vs : ℂ}

/-- The entries of `K` farther than `D` from `x0` are at most `B`. -/
def FarSmall (x0 : Λ) (D B : ℝ) (K : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ, D < (supDist x.1 x0.1 : ℝ) ∨ D < (supDist y.1 x0.1 : ℝ) → ‖K x y‖ ≤ B

/-- The coefficients of `C°_{τ'}`, `N_ι` and `Ψ_b` at one level. -/
theorem farSmall_centred (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hSs : (cplx S)ᵀ = cplx S)
    (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s) (hss1 : s' - s ≤ 1) (hτ0 : 0 ≤ 1 - s') (hτ1 : 1 - s' ≤ 1)
    (hG₁ : Ap W δ opn (Rng Prod.fst w) u G₁) (hG₂ : Ap W δ opn (Rng Prod.fst w) u G₂)
    (hI₁ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (hI₂ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hL : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (hR : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂)))
    (hQs : 𝒬ᵀ = 𝒬) (hQr : Rng id wQ 𝒬) (hQn : ‖𝒬‖ ≤ 1) (hwQ0 : 0 ≤ wQ) (hwQ : wQ ≤ U₂)
    (hc : ‖((1 - s' : ℝ) : ℂ) / (Δ + (1 - s' : ℝ) * vs)‖ ≤ W) (hα : ‖alphaTau (1 - s') Δ vs‖ ≤ W)
    (hv : ∀ x, ‖traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ W ^ (u + 1)) (r : Root Λ) :
    (∀ ι : CubeDirection Λ M, ι.root = r →
      FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι) ∧
      FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (pairNoise S s G₁ G₂ ι)) ∧
    FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) ∧
    FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (pairRootDrift S s G₁ G₂ r) := by
  have hP := pairOK_of h hS hs0 hs1 hss hss1 hG₁ hG₂ hI₁ hI₂ hL hR
  have hT := stateAp_of h hS hSs hP hQs hQr hQn hwQ0 hwQ hτ0 hτ1 hc hα hv (s := s) (s' := s')
  have hU : U ≤ U₂ := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := h.sc.hU
    have : (1 : ℝ) * (3 * U + 1) ≤ (2 * (k : ℝ) + 1) * (3 * U + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [h.hU₂]
  obtain ⟨h1, h2, h3⟩ := ap_centred h.sc hS hs0 hs1 hss hss1 hP hU hT r
  exact ⟨fun ι hι => ⟨fun x y hxy => norm_entry_le_of_ap (h1 ι hι).1 hxy,
    fun x y hxy => norm_entry_le_of_ap (h1 ι hι).2 hxy⟩, fun x y hxy => norm_entry_le_of_ap h2 hxy,
    fun x y hxy => norm_entry_le_of_ap h3 hxy⟩

/-- The coefficients of `𝒞_{τ'}` at one level. -/
theorem farSmall_comparison (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hSs : (cplx S)ᵀ = cplx S)
    (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s) (hss1 : s' - s ≤ 1) (hτ0 : 0 ≤ 1 - s') (hτ1 : 1 - s' ≤ 1)
    (hG₁ : Ap W δ opn (Rng Prod.fst w) u G₁) (hG₂ : Ap W δ opn (Rng Prod.fst w) u G₂)
    (hI₁ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (hI₂ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hL : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (hR : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂)))
    (hQs : 𝒬ᵀ = 𝒬) (hQr : Rng id wQ 𝒬) (hQn : ‖𝒬‖ ≤ 1) (hwQ0 : 0 ≤ wQ) (hwQ : wQ ≤ U₂)
    (hc : ‖((1 - s' : ℝ) : ℂ) / (Δ + (1 - s' : ℝ) * vs)‖ ≤ W) (hα : ‖alphaTau (1 - s') Δ vs‖ ≤ W)
    (hv : ∀ x, ‖traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ W ^ (u + 1))
    (hF : InvBound C (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S))))
    (r : Root Λ) :
    (∀ ι : CubeDirection Λ M, ι.root = r →
      FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.comparisonNoise S 𝒬 Δ vs s s' G₁ G₂ ι)) ∧
    FarSmall r.site (12 * U + 5 * U₂) (W ^ (2200 * u) * δ) (M7.comparisonRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) := by
  have hP := pairOK_of h hS hs0 hs1 hss hss1 hG₁ hG₂ hI₁ hI₂ hL hR
  have hT := stateAp_of h hS hSs hP hQs hQr hQn hwQ0 hwQ hτ0 hτ1 hc hα hv (s := s) (s' := s')
  have hRi := ap_transfer_inv h hS hP hτ0 hτ1 hF
  obtain ⟨h1, h2⟩ := ap_comparison h.sc hS hs0 hs1 hss hss1 hP hT hRi hF.1 r
  exact ⟨fun ι hι x y hxy => norm_entry_le_of_ap (h1 ι hι) hxy, fun x y hxy => norm_entry_le_of_ap h2 hxy⟩

end QD.ContinuationLocal
