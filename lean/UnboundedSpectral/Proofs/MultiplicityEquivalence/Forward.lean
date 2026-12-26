module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.FibreRank
public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Construct
public import UnboundedSpectral.Proofs.BorelCalculusMeasures
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Standard form ⇒ rank form

`ρ i j s = ⟪(W b i)(s), (W b j)(s)⟫` is a matrix of spectral densities on `I`: `⟪b i, 1_B(A) b j⟫ = ⟪W b i, W (1_B(A) b j)⟫ =
∫_B ρ i j`. Any other density matrix agrees with it a.e. `W` is onto and `b` total, so `W(span b)` is dense in `L²(I; ℓ²)`;
approximating `1_{[-R,R]} e n` and passing to an a.e. convergent subsequence puts every `e n` in the closed span of the fibre
vectors at a.e. `s`, and `exists_rank_ge` gives the unbounded ranks.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.MultiplicityEquivalence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {I : Set ℝ}

omit [CompleteSpace E] in
theorem span_ae {ι : Type} (b : ι → E) (W : E →L[ℂ] L2I I) {v : E} (hv : v ∈ Submodule.span ℂ (Set.range b)) :
    ∀ᵐ s ∂(volume.restrict I),
      (W v : ℝ → L2N) s ∈ Submodule.span ℂ (Set.range fun i => (W (b i) : ℝ → L2N) s) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ae_of_all _ fun s => Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (E := L2N) (p := 2) (μ := volume.restrict I)] with s hs
    rw [hs]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    filter_upwards [Lp.coeFn_add (W x) (W y), hx, hy] with s h1 h2 h3
    rw [h1, Pi.add_apply]
    exact Submodule.add_mem _ h2 h3
  | smul a x _ hx =>
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (W x), hx] with s h1 h2
    rw [h1, Pi.smul_apply]
    exact Submodule.smul_mem _ _ h2

omit [CompleteSpace E] in
/-- The fibre vectors of an onto `W` are total at a.e. point of `I`. -/
theorem ae_total {ι : Type} (b : ι → E) (hb : Dense (Submodule.span ℂ (Set.range b) : Set E)) (W : E →L[ℂ] L2I I)
    (hsurj : Function.Surjective W) :
    ∀ᵐ s ∂(volume.restrict I), ∀ n,
      e n ∈ closure (Submodule.span ℂ (Set.range fun i => (W (b i) : ℝ → L2N) s) : Set L2N) := by
  have hdense : Dense (W '' (Submodule.span ℂ (Set.range b) : Set E)) :=
    hsurj.denseRange.dense_image W.continuous hb
  have hnR : ∀ n R : ℕ, ∀ᵐ s ∂(volume.restrict I), s ∈ Set.Icc (-(R : ℝ)) R →
      e n ∈ closure (Submodule.span ℂ (Set.range fun i => (W (b i) : ℝ → L2N) s) : Set L2N) := by
    intro n R
    have hμ : volume.restrict I (Set.Icc (-(R : ℝ)) R) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne
    set G := indicatorConstLp 2 measurableSet_Icc hμ (e n)
    have hG : G ∈ closure (W '' (Submodule.span ℂ (Set.range b) : Set E)) := by
      rw [hdense.closure_eq]
      trivial
    obtain ⟨h, hh, hlim⟩ := mem_closure_iff_seq_limit.1 hG
    choose v hv hWv using hh
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.2 fun k => span_ae b W (hv k), indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Icc) (hμs := hμ) (c := e n)] with s hs1 hs2 hs3 hsR
    rw [hs3, Set.indicator_of_mem hsR] at hs1
    refine mem_closure_of_tendsto hs1 (Eventually.of_forall fun k => ?_)
    rw [← hWv (ns k)]
    exact hs2 (ns k)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hnR n)] with s hs n
  refine hs n ⌈|s|⌉₊ ?_
  have h := Nat.le_ceil |s|
  exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩

variable {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- **Standard form ⇒ rank form.** -/
theorem rank_of_standard (hAlg : BorelCalculusAlgebra.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ι : Type} [Countable ι] (b : ι → E) (hb : Dense (Submodule.span ℂ (Set.range b) : Set E))
    (hI : MeasurableSet I) (W : E →L[ℂ] L2I I) (hsurj : Function.Surjective W)
    (hnorm : ∀ v, ‖W v‖ = ‖Φ (I.indicator 1) v‖)
    (hcalc : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
      ∀ v : E, (W (Φ f v) : ℝ → L2N) =ᵐ[volume.restrict I] fun s => f s • (W v : ℝ → L2N) s) :
    HasInfiniteMultiplicityAE Φ b I := by
  have hP := (hMeas E A Φ hΦ).2.1
  set ρ : ι → ι → ℝ → ℂ := fun i j s => ⟪(W (b i) : ℝ → L2N) s, (W (b j) : ℝ → L2N) s⟫_ℂ with hρdef
  have hden : IsSpectralDensityOn Φ b I ρ := by
    intro i j
    refine ⟨L2.integrable_inner _ _, fun B hBI hB => ?_⟩
    have hBm : Measurable (B.indicator (1 : ℝ → ℂ)) := measurable_const.indicator hB
    have hBb := BorelCalculusMeasures.bounded_indicator B
    have hIm : Measurable (I.indicator (1 : ℝ → ℂ)) := measurable_const.indicator hI
    have hIb := BorelCalculusMeasures.bounded_indicator I
    have hmul := ((hAlg E A Φ hΦ).2 _ _ hIm hIb hBm hBb).2.2.1
    have hfun : I.indicator (1 : ℝ → ℂ) * B.indicator 1 = B.indicator 1 := by
      funext s
      by_cases hs : s ∈ B
      · simp [hs, hBI hs]
      · simp [hs]
    rw [hfun] at hmul
    have hPB : Φ (I.indicator 1) (Φ (B.indicator 1) (b j)) = Φ (B.indicator 1) (b j) :=
      calc Φ (I.indicator 1) (Φ (B.indicator 1) (b j)) = (Φ (I.indicator 1) * Φ (B.indicator 1)) (b j) := rfl
        _ = Φ (B.indicator 1) (b j) := by rw [← hmul]
    have hR : ∫ s in B, ρ i j s = ∫ s, B.indicator (ρ i j) s ∂(volume.restrict I) := by
      rw [integral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.2 hBI]
    rw [← hPB, ← inner_map_eq_inner_proj (hP I hI) hnorm, L2.inner_def, hR]
    refine integral_congr_ae ?_
    filter_upwards [hcalc _ hBm hBb (b j)] with s hs
    rw [hs]
    by_cases hsB : s ∈ B
    · rw [Set.indicator_of_mem hsB, Set.indicator_of_mem hsB, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem hsB, Set.indicator_of_notMem hsB, zero_smul, inner_zero_right]
  refine ⟨⟨ρ, hden⟩, fun ρ' hρ' => ?_⟩
  have huniq : ∀ᵐ s ∂(volume.restrict I), ∀ i j, ρ' i j s = ρ i j s := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact ae_eq_of_setIntegral hI (hρ' i j).1 (hden i j).1 fun B hBI hB => by
      rw [← (hρ' i j).2 B hBI hB, (hden i j).2 B hBI hB]
  filter_upwards [huniq, ae_total b hb W hsurj] with s h1 h2 k
  obtain ⟨F, hF⟩ := exists_rank_ge (fun i => (W (b i) : ℝ → L2N) s) h2 k
  refine ⟨F, ?_⟩
  have hM : (Matrix.of fun i j : F => ρ' i j s) = Matrix.of fun i j : F =>
      ⟪(W (b i) : ℝ → L2N) s, (W (b j) : ℝ → L2N) s⟫_ℂ := by
    ext i j
    exact h1 i j
  rw [hM]
  exact hF

end UnboundedSpectral.MultiplicityEquivalence
