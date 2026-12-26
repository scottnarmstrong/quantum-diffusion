module

public import QD.Proofs.M6DistanceClaim.Live
public import QD.Lib.TwoResNonneg

/-!
# `M6DistanceClaim`: the relative error at a time up to the stopping time (`η = 0`)

At `η = 0` the data `(Im g, X⁺)` are real conjugate pairs: `X⁺ = 𝒳(G, G^*)` has nonnegative real entries and `Im g > 0` near
`Im m = v_*(E)`. Corollary 5.12 at the doubling times and the given time bounds the relative error (§10.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

open QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `𝒳(G, G^*)` is the complex form of the real matrix of its real parts. -/
lemma cplx_re_twoRes (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    cplx (Matrix.of fun x y => (twoRes G Gᴴ x y).re) = twoRes G Gᴴ := by
  ext x y
  simp only [cplx, Matrix.map_apply, Matrix.of_apply]
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]

/-- The transform of the statements at `η = 0` in the form of Corollary 5.12. -/
lemma pairT_real (𝒬 : Matrix Λ Λ ℂ) (u E : ℝ) (m : ℂ) (g : Λ → ℂ) :
    pairT 𝒬 u ⟨E, 0⟩ (conj ⟨E, 0⟩) m (conj m) g (fun x => conj (g x)) =
      transformT 𝒬 (1 - u) 0 (m.im : ℂ) fun x => ((g x).im : ℂ) := by
  unfold pairT
  rw [QD.Lib.SpecGapConj.specGap_conj, Complex.ofReal_zero, traceGap_conj, vStarPair_conj]

/-- The relative error at the given time. -/
lemma rel_live {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E κ c₀ C δ ε : ℝ} {m : ℂ}
    (hRC : RealChainProp S 𝒬 (m.im : ℂ) c₀ C) (hE : EProp S 𝒬 (m.im : ℂ)) (hC0 : 0 ≤ C) (hκ : 0 < κ)
    (hvr : κ ≤ m.im) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hc₀ : δ + δ / κ ≤ c₀) (hδκ : δ < κ)
    (hmm : m * conj m = 1) (hM : 0 < M) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0)
    (K : ℕ) (hKs : ndt 0 K ≤ s) (hsK : s ≤ ndt 0 (K + 1)) (hs1 : (s : ℝ) < 1) (hg0 : gp 0 = fun _ => m)
    (hG0 : shiftedResolvent (H 0) S ((0 : ℝ≥0) : ℝ) ⟨E, 0⟩ (gp 0) = m • 1)
    (hW : ∀ u ≤ s, WardPair S (1 - u) ((0 : ℝ) : ℂ) (fun x => ((gp u x).im : ℂ)) (xPlus S H ⟨E, 0⟩ gp u))
    (hgm : ∀ u ≤ s, ∀ x, ‖gp u x - m‖ ≤ δ)
    (hd : ∀ u ≤ s, distFromWalk S 𝒬 u ⟨E, 0⟩ (conj ⟨E, 0⟩) m (conj m) (gp u) (fun x => conj (gp u x))
      (xPlus S H ⟨E, 0⟩ gp u) ≤ ENNReal.ofReal δ)
    (hrel : ∀ u ≤ s, IsUnit (1 + ((1 - u : ℝ) : ℂ) • (xPlus S H ⟨E, 0⟩ gp u * (1 - cplx S))) ∧
      relError S (1 - u) (pairT 𝒬 u ⟨E, 0⟩ (conj ⟨E, 0⟩) m (conj m) (gp u) (fun x => conj (gp u x)))
        (xPlus S H ⟨E, 0⟩ gp u) ≤ ENNReal.ofReal δ)
    (hcmp : ∀ j ≤ K, ∀ u, ndt 0 j ≤ u → u ≤ s → u ≤ ndt 0 (j + 1) →
      M7.contErrorOpp S 𝒬 u (ndt 0 j) (specGap ⟨E, 0⟩ (conj ⟨E, 0⟩)) (vStarPair m (conj m)) (vGap gp u)
        (xPlus S H ⟨E, 0⟩ gp u) (vGap gp (ndt 0 j)) (xPlus S H ⟨E, 0⟩ gp (ndt 0 j)) ≤ ENNReal.ofReal ε ∧
      relNorm (energyForm S (1 - u) 0)
          (comparisonC (transformT 𝒬 (1 - u) 0 (vStarPair m (conj m)) (vGap gp u)) (transfer S (1 - u) (xPlus S H ⟨E, 0⟩ gp u)) -
            comparisonC (transformT 𝒬 (1 - u) 0 (vStarPair m (conj m)) (vGap gp (ndt 0 j)))
              (transfer S (1 - u) (continuation S (u - ndt 0 j) (xPlus S H ⟨E, 0⟩ gp (ndt 0 j))))) ≤
        ENNReal.ofReal ε) :
    relError S (1 - s) (transformT 𝒬 (1 - s) 0 (m.im : ℂ) fun x => ((gp s x).im : ℂ)) (xPlus S H ⟨E, 0⟩ gp s) ≤
      ENNReal.ofReal (C * ((K + 1) * (ε + ε / κ))) := by
  set XR : ℝ≥0 → Matrix Λ Λ ℝ := fun u => Matrix.of fun x y => (xPlus S H ⟨E, 0⟩ gp u x y).re with hXR
  have hc : ∀ u, cplx (XR u) = xPlus S H ⟨E, 0⟩ gp u := fun u => cplx_re_twoRes _
  have hvg : ∀ u, vGap gp u = fun x => ((gp u x).im : ℂ) := fun u => traceGap_conj _
  have hvs := vStarPair_conj m
  have h := real_core hRC hE hC0 hκ hvr hδ0 hδ1 hε hc₀ (fun u x => (gp u x).im) XR (ndt 0) K s ndt_zero
    (ndt_mono le_rfl) hKs hsK hs1 ?_ ?_ ?_ ?_
  · rwa [hc] at h
  · funext x
    simp [hg0]
  · ext x y
    simp only [hXR, Matrix.of_apply]
    unfold xPlus
    rw [hG0, QD.Lib.ConjStart.twoRes_smul_one_conj hM, hmm, one_smul, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro u hu
    refine ⟨⟨fun x => ?_, fun x y => QD.Lib.re_twoRes_nonneg _ x y, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := Complex.abs_im_le_norm (gp u x - m)
      rw [Complex.sub_im] at h1
      have h2 := hgm u hu x
      have h3 := (abs_le.1 h1).1
      linarith
    · rw [hc]
      have := hW u hu
      rwa [Complex.ofReal_zero] at this
    · rw [hc]
      exact (hrel u hu).1
    · rw [hc]
      have := (hrel u hu).2
      rwa [pairT_real] at this
    · have h' := hd u hu
      unfold distFromWalk at h'
      have := diag_le_of_distOpp hδ0 h'
      rwa [traceGap_conj, vStarPair_conj] at this
  · intro j hj u h1 h2 h3
    obtain ⟨hc1, hc2⟩ := hcmp j hj u h1 h2 h3
    refine ⟨?_, ?_⟩
    · simp only [hc]
      rw [hvs, hvg, hvg] at hc2
      exact hc2
    · unfold M7.contErrorOpp at hc1
      have := diag_le_of_distOpp hε hc1
      rwa [hvg, hvg] at this

end QD.M6DistanceClaim
