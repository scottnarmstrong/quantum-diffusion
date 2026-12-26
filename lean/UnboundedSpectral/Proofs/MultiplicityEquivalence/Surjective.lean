module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Intertwine

/-!
# Rank form ⇒ standard form: `W` is onto

The range of `W` is closed (`W` is isometric on `Ran 1_I(A)` and `W = W ∘ 1_I(A)`). A `g ⊥ Ran W` satisfies
`∫_B ⟪x n, g⟫ = ⟪W (1_B(A) b n), g⟫ = 0` for every Borel `B`, so `g(s) ⊥ x n s` for all `n`, a.e.; at a point with infinitely many
pivots the fibre vectors are total, so `g = 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.MultiplicityEquivalence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace CoreHyp

variable {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} {b : ℕ → E} {I : Set ℝ} {ρ : ℕ → ℕ → ℝ → ℂ}
  (H : CoreHyp A Φ b I ρ)
include H

theorem proj_proj (v : E) : Φ (I.indicator 1) (Φ (I.indicator 1) v) = Φ (I.indicator 1) v :=
  congrArg (fun T : E →L[ℂ] E => T v) (H.hP I H.hI).isIdempotentElem.eq

theorem W_proj (v : E) : H.W (Φ (I.indicator 1) v) = H.W v := by
  have h : ‖H.W (v - Φ (I.indicator 1) v)‖ = 0 := by
    rw [H.norm_W, map_sub, H.proj_proj, sub_self, norm_zero]
  rw [map_sub, norm_eq_zero, sub_eq_zero] at h
  exact h.symm

theorem isClosed_range : IsClosed (Set.range H.W) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose v hv using hw
  have hWu : ∀ k, H.W (Φ (I.indicator 1) (v k)) = w k := fun k => by rw [H.W_proj, hv]
  have hcw : CauchySeq w := hlim.cauchySeq
  have hcu : CauchySeq fun k => Φ (I.indicator 1) (v k) := by
    rw [Metric.cauchySeq_iff] at hcw ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcw ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd : dist (Φ (I.indicator 1) (v m)) (Φ (I.indicator 1) (v n)) = dist (w m) (w n) := by
      rw [dist_eq_norm, dist_eq_norm, ← hWu, ← hWu, ← map_sub H.W, H.norm_W, map_sub, H.proj_proj, H.proj_proj]
    rw [hd]
    exact hN m hm n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
  have hWx : Tendsto (fun k => H.W (Φ (I.indicator 1) (v k))) atTop (𝓝 (H.W x)) :=
    (H.W.continuous.tendsto x).comp hx
  simp_rw [hWu] at hWx
  exact ⟨x, tendsto_nhds_unique hWx hlim⟩

theorem eq_zero_of_orth {g : L2I I} (hg : ∀ v, ⟪H.W v, g⟫_ℂ = 0) : g = 0 := by
  have hint : ∀ n, ∀ᵐ s ∂(volume.restrict I), ⟪fib (fun i j => ρ i j s) n, (g : ℝ → L2N) s⟫_ℂ = 0 := by
    intro n
    have hin : Integrable (fun s => ⟪(H.X n : ℝ → L2N) s, (g : ℝ → L2N) s⟫_ℂ) (volume.restrict I) :=
      L2.integrable_inner _ _
    have hzero : (fun s => ⟪(H.X n : ℝ → L2N) s, (g : ℝ → L2N) s⟫_ℂ) =ᵐ[volume.restrict I] 0 := by
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun B _ _ => hin.integrableOn) fun B hB _ => ?_
      have hBm : Measurable (B.indicator (1 : ℝ → ℂ)) := measurable_const.indicator hB
      have hBb := BorelCalculusMeasures.bounded_indicator B
      have h0 := hg (Φ (B.indicator 1) (b n))
      rw [H.W_calc_b n hBm hBb, L2.inner_def] at h0
      rw [← integral_indicator hB]
      refine (integral_congr_ae ?_).trans h0
      filter_upwards [H.coeFn_gX n hBm hBb, H.coeFn_X n] with s h1 h2
      by_cases hs : s ∈ B
      · rw [Set.indicator_of_mem hs, h1, h2, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
      · rw [Set.indicator_of_notMem hs, h1, Set.indicator_of_notMem hs, zero_smul, inner_zero_left]
    filter_upwards [hzero, H.coeFn_X n] with s h1 h2
    rw [← h2]
    exact h1
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_all_iff.2 hint, H.ae_good] with s hs1 hs2
  rw [Pi.zero_apply]
  have hpiv := pivots_infinite (a := fun i j => ρ i j s) hs2.1 hs2.2
  refine eq_zero_of_inner_fib (fun i j => ρ i j s) hpiv fun n => ?_
  rw [← inner_conj_symm, hs1 n, map_zero]

/-- **`W` is onto.** -/
theorem surjective : Function.Surjective H.W := by
  have hS : IsClosed ((LinearMap.range (H.W : E →ₗ[ℂ] L2I I)) : Set (L2I I)) := by
    rw [LinearMap.coe_range]
    exact H.isClosed_range
  have : CompleteSpace (LinearMap.range (H.W : E →ₗ[ℂ] L2I I)) := hS.completeSpace_coe
  have hperp : (LinearMap.range (H.W : E →ₗ[ℂ] L2I I))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    exact H.eq_zero_of_orth fun v => (Submodule.mem_orthogonal _ _).1 hg _ ⟨v, rfl⟩
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 hperp)

/-- **Rank form ⇒ standard form**, index set `ℕ`. -/
theorem standard : ∃ W : E →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 (volume.restrict I),
    Function.Surjective W ∧ (∀ v : E, ‖W v‖ = ‖Φ (I.indicator 1) v‖) ∧
      ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
        ∀ v : E, (W (Φ f v) : ℝ → lp (fun _ : ℕ => ℂ) 2) =ᵐ[volume.restrict I]
          fun s => f s • (W v : ℝ → lp (fun _ : ℕ => ℂ) 2) s :=
  ⟨H.W, H.surjective, H.norm_W, fun _ hf hfb v => H.W_calc hf hfb v⟩

end CoreHyp

end UnboundedSpectral.MultiplicityEquivalence
