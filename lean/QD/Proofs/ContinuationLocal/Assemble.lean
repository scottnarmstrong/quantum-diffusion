module

public import QD.Proofs.ContinuationLocal.ApTransform
public import QD.Proofs.ContinuationLocal.ApInverse

/-!
# Lemma 11.3: the six coefficients are localized, given band approximations of the state

Step 4 (proof of Lemma 11.3), assembled: from band approximations of the resolvents and of the continuation factors
(`QD.Lib.Approx.PairOK`) and of the undifferentiated factors of the transforms (`StateAp`), the noise and root drift of
`C°_{τ'}`, `𝒞_{τ'}` and of `X` (`N_ι`, `Ψ_b`) have approximations supported near the root, hence small entries far from it.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U U₂ : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {s s' : ℝ}
  {Δ vs : ℂ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The noise of the state `(v, 𝒴)` in a direction of the root is localized. -/
lemma dirAp_noise (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hP : PairOK W δ U u S s s' G₁ G₂) (r : Root Λ) (ι : CubeDirection Λ M) (hι : ι.root = r) :
    DirAp W δ (12 * U) (71 * u) r.site (M7.contPointNoise S s s' G₁ G₂ ι) := by
  obtain ⟨-, h2, h3⟩ := ap_pairNoise h hS hs0 hs1 hP r ι hι
  have hU := h.hU
  refine ⟨(h3.imp fun _ hz => hz.mono (by linarith)).mono h.hW h.hδ (by omega), ?_⟩
  simp only [M7.contPointNoise, Equiv.apply_symm_apply]
  exact Ap.upS h2 h.hW h.hδ (by linarith) (by omega)

/-- The root drift of the state `(v, 𝒴)` is localized. -/
lemma dirAp_drift (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s)
    (hss1 : s' - s ≤ 1) (hP : PairOK W δ U u S s s' G₁ G₂) (r : Root Λ) :
    DirAp W δ (12 * U) (71 * u) r.site (M7.contPointRootDrift S s s' G₁ G₂ r) := by
  obtain ⟨-, h2, h3⟩ := ap_pairDrift h hS hs0 hs1 hss hss1 hP r
  have hU := h.hU
  refine ⟨(h3.imp fun _ hz => hz.mono (by linarith)).mono h.hW h.hδ (by omega), ?_⟩
  simp only [M7.contPointRootDrift, Equiv.apply_symm_apply]
  exact h2

/-- The coefficients of `C°_{τ'}`, `N_ι` and `Ψ_b` at the root `r` are localized. -/
theorem ap_centred (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s)
    (hss1 : s' - s ≤ 1) (hP : PairOK W δ U u S s s' G₁ G₂) (hU : U ≤ U₂)
    (hT : StateAp W δ U₂ (71 * u) S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂)) (r : Root Λ) :
    (∀ ι : CubeDirection Λ M, ι.root = r →
      Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι) ∧
      Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (pairNoise S s G₁ G₂ ι)) ∧
    Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) ∧
    Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (pairRootDrift S s G₁ G₂ r) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU1 := h.hU
  have hu := h.hu
  refine ⟨fun ι hι => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := ap_circFirst hT (dirAp_noise h hS hs0 hs1 hP r ι hι)
    have e : M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι =
        circFirst S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointNoise S s s' G₁ G₂ ι) := by
      simp only [M7.centredCircNoise, M7.itoNoise, centredCircMap_derivs]
      rfl
    rw [e]
    exact Ap.upS h1 hW hδ le_rfl (by omega)
  · exact Ap.upS (ap_pairNoise h hS hs0 hs1 hP r ι hι).1 hW hδ (by linarith) (by omega)
  · have h1 := ap_circDrift hT (dirAp_drift h hS hs0 hs1 hss hss1 hP r)
      (fun ι hι => dirAp_noise h hS hs0 hs1 hP r ι (Finset.mem_filter.1 hι).2)
      (card_directionSet_le_pow r hW hu h.hM)
    have e : M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r =
        circFirst S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointRootDrift S s s' G₁ G₂ r) +
          (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet r,
            circSecond S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointNoise S s s' G₁ G₂ ι) := by
      simp only [M7.centredCircRootDrift, M7.itoRootDrift, centredCircMap_derivs]
      rfl
    rw [e]
    exact Ap.upS h1 hW hδ le_rfl (by omega)
  · exact Ap.upS (ap_pairDrift h hS hs0 hs1 hss hss1 hP r).1 hW hδ (by linarith) (by omega)

/-- The coefficients of `𝒞_{τ'}` at the root `r` are localized. -/
theorem ap_comparison (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hss : 0 ≤ s' - s)
    (hss1 : s' - s ≤ 1) (hP : PairOK W δ U u S s s' G₁ G₂)
    (hT : StateAp W δ U₂ (71 * u) S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂))
    (hR : Ap W δ opn (Rng id U₂) (71 * u) (transferArg S (1 - s') (continuation S (s' - s) (twoRes G₁ G₂)))⁻¹)
    (hu : IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S)))) (r : Root Λ) :
    (∀ ι : CubeDirection Λ M, ι.root = r →
      Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (M7.comparisonNoise S 𝒬 Δ vs s s' G₁ G₂ ι)) ∧
    Ap W δ opn (Supp id r.site (12 * U + 5 * U₂)) (2200 * u) (M7.comparisonRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) := by
  have hW := h.hW
  have hδ := h.hδ
  have hu3 := h.hu
  have hp : M7.contPoint S s s' G₁ G₂ ∈ compSet S (1 - s') := by
    change IsUnit (transferArg S (1 - s') (Matrix.of (Matrix.of.symm (continuation S (s' - s) (twoRes G₁ G₂)))))
    rw [Equiv.apply_symm_apply]
    exact hu
  have hR' : Ap W δ opn (Rng id U₂) (71 * u) (transferArg S (1 - s') (Matrix.of (M7.contPoint S s s' G₁ G₂).2))⁻¹ := by
    simp only [M7.contPoint, Equiv.apply_symm_apply]
    exact hR
  refine ⟨fun ι hι => ?_, ?_⟩
  · have h1 := ap_compFirst hT hR' (dirAp_noise h hS hs0 hs1 hP r ι hι)
    have e : M7.comparisonNoise S 𝒬 Δ vs s s' G₁ G₂ ι =
        compFirst S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointNoise S s s' G₁ G₂ ι) := by
      simp only [M7.comparisonNoise, M7.itoNoise, comparisonMap_derivs S 𝒬 (1 - s') Δ vs _ _ hp]
      rfl
    rw [e]
    exact Ap.upS h1 hW hδ le_rfl (by omega)
  · have h1 := ap_compDrift hT hR' (dirAp_drift h hS hs0 hs1 hss hss1 hP r)
      (fun ι hι => dirAp_noise h hS hs0 hs1 hP r ι (Finset.mem_filter.1 hι).2)
      (card_directionSet_le_pow r hW hu3 h.hM)
    have e : M7.comparisonRootDrift S 𝒬 Δ vs s s' G₁ G₂ r =
        compFirst S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointRootDrift S s s' G₁ G₂ r) +
          (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet r,
            compSecond S 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂) (M7.contPointNoise S s s' G₁ G₂ ι) := by
      simp only [M7.comparisonRootDrift, M7.itoRootDrift, comparisonMap_derivs S 𝒬 (1 - s') Δ vs _ _ hp]
      rfl
    rw [e]
    exact Ap.upS h1 hW hδ le_rfl (by omega)

end QD.ContinuationLocal
