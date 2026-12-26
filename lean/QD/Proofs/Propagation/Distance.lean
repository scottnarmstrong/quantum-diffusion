module

public import QD.Proofs.Propagation.Region
public import QD.Defs.M1.Transforms

/-!
# Proposition 11.1: the equal-sign distance bound of the common stop is closed

proof of Proposition 11.1 (the common stop includes the distance bounds; Definition 8.10). For two upper
parameters the walk kernel `K_s(m(z₁), m(z₂))` is continuous in `s ∈ [0, 1]`; at a real parameter the list has one element and the
library gives the continuity. Hence `dist_τ(X_s(z₁, z₂), K_s) ≤ ε` passes to limits.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The walk kernel of two upper parameters is continuous in the time on `[0, 1]`. -/
lemma continuousAt_walkKernel_upper {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {z₁ z₂ : ℂ}
    (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (mscOf z₁) (mscOf z₂)) t := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  obtain ⟨hm0₁, hm1₁⟩ := scStieltjes_mem h₁
  obtain ⟨hm0₂, hm1₂⟩ := scStieltjes_mem h₂
  have e₁ : mscOf z₁ = scStieltjes z₁ := ite_eq_left h₁
  have e₂ : mscOf z₂ = scStieltjes z₂ := ite_eq_left h₂
  unfold walkKernel walkLambda
  rw [e₁, e₂]
  refine continuousAt_walkKernel (isUnit_lam_sub hSB hB ht0 ht1 (half_lt_norm_inv_sub (mul_ne_zero hm0₁ hm0₂) ?_))
  rw [norm_mul]
  nlinarith [norm_nonneg (scStieltjes z₁), norm_nonneg (scStieltjes z₂)]

/-- **The equal-sign distances pass to limits** (one parameter at `η = 0`). -/
lemma limitClosed_distSame {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {U : List ℂ}
    {η δ : ℝ} {n : ℕ} {R ε₂ sJ sF ε : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hU1 : η = 0 → ∀ z₁ ∈ U, ∀ z₂ ∈ U, z₁ = z₂) (hsJ : 0 ≤ sJ) (hsF : sF ≤ 1) (hsF1 : η = 0 → sF < 1) :
    LimitClosed (M := M) (Λ := Λ) c U η n R ε₂ sJ sF fun t H _ g _ => ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      distSame (1 - t) η (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ (g z₁))
          (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂)))
        (walkKernel (walkMatrix c Λ) t (mscOf z₁) (mscOf z₂)) ≤ ε := by
  intro tk t Hk H₀k H H₀ gk g₀k g g₀ ht _ _ h1 h2 hconv _ _ _ _ _ hQ z₁ hz₁ z₂ hz₂
  have hK : ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (mscOf z₁) (mscOf z₂)) t := by
    rcases hη.lt_or_eq with hpos | h0
    · have p₁ : 0 < z₁.im := by rw [(hU z₁ hz₁).1]; exact hpos
      have p₂ : 0 < z₂.im := by rw [(hU z₂ hz₂).1]; exact hpos
      exact continuousAt_walkKernel_upper hc hdeg p₁ p₂ (hsJ.trans h1) (h2.trans hsF)
    · obtain rfl := hU1 h0.symm z₁ hz₁ z₂ hz₂
      obtain ⟨hzη, hzE, hzlam⟩ := hU z₁ hz₁
      have hlam : 1 / 2 < ‖(mscBoundary z₁.re * mscBoundary z₁.re)⁻¹ - 1 / 2‖ := by linarith
      obtain ⟨hK, -⟩ := continuousAt_walkKernels (Λ := Λ) hc hdeg hη hzE hlam (hsJ.trans h1) (h2.trans hsF)
        (fun h0' => h2.trans_lt (hsF1 h0'))
      rwa [← mscOf_eq hzη] at hK
  have hc₁ := (hconv z₁ hz₁).2.2.1
  have hc₂ := (hconv z₂ hz₂).2.2.1
  have hX := ((continuous_twoRes₂ (Λ := Λ) (M := M)).tendsto _).comp (hc₁.prodMk_nhds hc₂)
  have hK' : Tendsto (fun k => walkKernel (walkMatrix c Λ) (tk k) (mscOf z₁) (mscOf z₂)) atTop
      (𝓝 (walkKernel (walkMatrix c Λ) t (mscOf z₁) (mscOf z₂))) := hK.tendsto.comp ht
  have hN : Tendsto (fun k => matOpNorm (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) z₁ (gk k z₁))
      (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) z₂ (gk k z₂)) - walkKernel (walkMatrix c Λ) (tk k) (mscOf z₁) (mscOf z₂))) atTop
      (𝓝 (matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ (g z₁)) (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂)) -
        walkKernel (walkMatrix c Λ) t (mscOf z₁) (mscOf z₂)))) :=
    (continuous_matOpNorm.tendsto _).comp (hX.sub hK')
  have hτ : Tendsto (fun k => 1 - tk k + η) atTop (𝓝 (1 - t + η)) := (tendsto_const_nhds.sub ht).add tendsto_const_nhds
  refine le_of_tendsto' (hτ.mul hN) fun k => ?_
  exact hQ k z₁ hz₁ z₂ hz₂

end QD.Propagation
