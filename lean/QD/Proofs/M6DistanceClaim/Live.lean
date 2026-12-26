module

public import QD.Proofs.M6DistanceClaim.Core
public import QD.Proofs.M6DistanceClaim.Steps
public import QD.Proofs.M6DistanceClaim.Start
public import QD.Proofs.M6DistanceClaim.Second
public import QD.Defs.M7.Continuation
public import QD.Defs.Setting.Inputs
public import QD.Lib.VStarConj
public import QD.Lib.ConjStart

/-!
# `M6DistanceClaim`: the bounds at a time up to the stopping time

Along one path, with the comparisons of Lemma 10.7 at the doubling times, the Ward identities of `M6ToStopClaim`, the bounds
`M^{-0.49}` of the stopping time and the data at zero `g = m𝟙`, `G = m Id`: the distance ((10.32)) and, at `η = 0`, the
relative error at the given time (§10.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `X⁺_u = 𝒳(G_u, G_u^*)` along the path `H`, `g`. -/
noncomputable def xPlus (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (gp : ℝ≥0 → Λ → ℂ)
    (u : ℝ≥0) : Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent (H u) S u z (gp u)) (shiftedResolvent (H u) S u z (gp u))ᴴ

/-- `v_u = (g_u - ḡ_u)/(2i)`. -/
noncomputable def vGap (gp : ℝ≥0 → Λ → ℂ) (u : ℝ≥0) : Λ → ℂ :=
  traceGap (gp u) (fun x => conj (gp u x))

/-- The first term of the distance bounds `‖diag(v - v') 𝒬‖`. -/
lemma diag_le_of_distOpp {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : Λ → ℂ}
    {X X' : Matrix Λ Λ ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal δ) :
    matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬) ≤ δ := by
  unfold distOpp at h
  exact (ENNReal.ofReal_le_ofReal_iff hδ).1 ((le_add_right (le_add_right le_rfl)).trans h)

/-- The distance at the given time. -/
lemma dist_live {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E η : ℝ} {m : ℂ} {R₀ C δ ε : ℝ} (hM : 0 < M) (hη0 : 0 ≤ η)
    (hm0 : m ≠ 0)
    (hC : ChainProp S 𝒬 (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (fun t => walkKernel S t m (conj m)) R₀ C)
    (hC0 : 0 ≤ C) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hR : δ + ε ≤ R₀)
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0) (K : ℕ)
    (hKs : ndt η K ≤ s) (hsK : s ≤ ndt η (K + 1)) (hs1 : (s : ℝ) ≤ 1) (hpos : 0 < 1 - s + η)
    (hg0 : gp 0 = fun _ => m) (hG0 : shiftedResolvent (H 0) S ((0 : ℝ≥0) : ℝ) ⟨E, η⟩ (gp 0) = m • 1)
    (hW : ∀ u ≤ s, WardPair S (1 - u) (η : ℂ) (fun x => ((gp u x).im : ℂ)) (xPlus S H ⟨E, η⟩ gp u))
    (hd : ∀ u ≤ s, distFromWalk S 𝒬 u ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp u) (fun x => conj (gp u x))
      (xPlus S H ⟨E, η⟩ gp u) ≤ ENNReal.ofReal δ)
    (hcmp : ∀ j ≤ K, ∀ u, ndt η j ≤ u → u ≤ s → u ≤ ndt η (j + 1) →
      IsUnit (1 - ((u - ndt η j : ℝ) : ℂ) • (xPlus S H ⟨E, η⟩ gp (ndt η j) * cplx S)) ∧
      M7.contErrorOpp S 𝒬 u (ndt η j) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (vGap gp u)
        (xPlus S H ⟨E, η⟩ gp u) (vGap gp (ndt η j)) (xPlus S H ⟨E, η⟩ gp (ndt η j)) ≤ ENNReal.ofReal ε) :
    distFromWalk S 𝒬 s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp s) (fun x => conj (gp s x)) (xPlus S H ⟨E, η⟩ gp s) ≤
      ENNReal.ofReal (C * ((K + 1) * ε)) := by
  have hΔ : ‖specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩)‖ = η := by
    rw [QD.Lib.SpecGapConj.specGap_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  have h := dist_core hC hC0 (vGap gp) (xPlus S H ⟨E, η⟩ gp) (ndt η) K s hδ hε hR ndt_zero (ndt_mono hη0) hKs hsK hs1
    (by rw [hΔ]; linarith)
    (fun u hu => ⟨by
      rw [QD.Lib.SpecGapConj.specGap_conj]
      unfold vGap
      rw [traceGap_conj]
      exact hW u hu, hd u hu⟩) hcmp
  have hX0 : xPlus S H ⟨E, η⟩ gp 0 = (m * conj m) • (1 : Matrix Λ Λ ℂ) := by
    unfold xPlus
    rw [hG0]
    exact QD.Lib.ConjStart.twoRes_smul_one_conj hM m
  have hv0 : vGap gp 0 = fun _ => vStarPair m (conj m) := by
    unfold vGap
    rw [hg0]
    rfl
  rw [hX0, hv0] at h
  obtain ⟨hU, hb⟩ := h
  rw [continuation_smul_one S s hm0 hU] at hb
  exact hb

end QD.M6DistanceClaim
