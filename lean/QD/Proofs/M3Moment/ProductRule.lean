module

public import QD.Lib.Ito

/-!
# Itô's product rule with a deterministic `C²` factor

For an Itô integral `N = ∫ β dW` and a deterministic `f ∈ C²`, `f(t) N_t = f(0) N_0 + ∫₀ᵗ f β dW + ∫₀ᵗ f' N ds`. This is Itô's
formula (`QD.ItoFormula.Stmt`, taken as a hypothesis) for `(t, N_t) ↦ f(t) N_t`, applied to a strongly progressive version of
`N` (`QD.Lib.Ito.exists_progressive_version`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M3Moment

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

omit [FiniteDimensional ℝ V] in
/-- The first derivative of `(r, v) ↦ f(r) v`. -/
lemma fderiv_scaleMap {f : ℝ → ℝ} (hf : Differentiable ℝ f) (p q : ℝ × V) :
    fderiv ℝ (fun x : ℝ × V => f x.1 • x.2) p q = f p.1 • q.2 + (deriv f p.1 * q.1) • p.2 := by
  have hc : HasFDerivAt (fun x : ℝ × V => f x.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f p.1)).comp (ContinuousLinearMap.fst ℝ ℝ V)) p :=
    (hf p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h := hc.smul (hasFDerivAt_snd (p := p))
  rw [show (fun x : ℝ × V => f x.1 • x.2) = (fun x : ℝ × V => f x.1) • Prod.snd from rfl, h.fderiv]
  simp [mul_comm]

omit [FiniteDimensional ℝ V] in
/-- The second derivative of `(r, v) ↦ f(r) v` vanishes in pairs of directions `(0, v)`. -/
lemma fderiv_fderiv_scaleMap {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × V) (v : V) :
    fderiv ℝ (fderiv ℝ (fun x : ℝ × V => f x.1 • x.2)) p (0, v) (0, v) = 0 := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hφ : ContDiff ℝ 2 (fun x : ℝ × V => f x.1 • x.2) := (hf.comp contDiff_fst).smul contDiff_snd
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun x : ℝ × V => f x.1 • x.2)) p :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) p)).fderiv
  have h2 : (fun x : ℝ × V => fderiv ℝ (fun x : ℝ × V => f x.1 • x.2) x (0, v)) = fun x => f x.1 • v := by
    funext x
    rw [fderiv_scaleMap hd1]
    simp
  have h3 : HasFDerivAt (fun x : ℝ × V => f x.1 • v)
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ V)).smulRight v) p :=
    ((hd1 p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).smul_const v
  rw [h2, h3.fderiv] at h1
  have h4 := DFunLike.congr_fun h1 ((0 : ℝ), v)
  simpa using h4.symm

/-- **Itô's product rule with a deterministic factor**: `∫ f β dW = f(t) N_t - f(0) N_0 - ∫₀ᵗ f' N ds`. -/
lemma exists_itoIntegral_scale (hIto : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {β : κ → ℝ≥0 → Ω → V} {N : ℝ≥0 → Ω → V} (hN : IsItoIntegral P ℱ W β N) :
    ∃ C : ℝ≥0 → Ω → V, IsItoIntegral P ℱ W (fun i s ω => f s • β i s ω) C ∧
      ∀ᵐ ω ∂P, (Continuous fun t => N t ω) ∧
        ∀ t : ℝ≥0, f t • N t ω = f 0 • N 0 ω + C t ω + timeIntegral (fun s => deriv f s • N s ω) 0 t := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨Nv, hprog, hNv⟩ := QD.Lib.Ito.exists_progressive_version (QD.Lib.Ito.stronglyAdapted_of_isItoIntegral hN)
  set X : ℝ≥0 → Ω → ℝ × V := fun t ω => ((t : ℝ), Nv t ω) with hXdef
  have hX : IsStronglyProgressive ℱ X := fun i =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hprog i)
  have hφ : ContDiff ℝ 2 (fun x : ℝ × V => f x.1 • x.2) := (hf.comp contDiff_fst).smul contDiff_snd
  have hτ : IsStoppingTime ℱ fun _ : Ω => (⊤ : WithTop ℝ≥0) := fun t => by simp
  have hN' : IsItoIntegral P ℱ W (fun i s ω => ((0 : ℝ), β i s ω)) (fun t ω => ((0 : ℝ), N t ω)) :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inr ℝ ℝ V)
  have hcont := QD.Lib.Ito.ae_continuous_of_isItoIntegral hN
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → (t : WithTop ℝ≥0) ≤ ⊤ →
      X t ω = X 0 ω + (((0 : ℝ), N t ω) - ((0 : ℝ), N 0 ω)) +
        timeIntegral (fun _ => ((1 : ℝ), (0 : V))) 0 t ∧ X t ω ∈ Set.univ := by
    filter_upwards [hcont] with ω hω t _ _
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    refine ⟨?_, Set.mem_univ _⟩
    simp [hXdef, timeIntegral, hNv ω hω]
  obtain ⟨C, hC, hform⟩ := hIto Ω mΩ P ℱ κ W hW (ℝ × V) V Set.univ (fun x : ℝ × V => f x.1 • x.2) isOpen_univ
    hφ.contDiffOn 0 _ hτ X _ _ (fun _ _ => ((1 : ℝ), (0 : V))) hX hN'
    (ae_of_all _ fun _ _ => intervalIntegrable_const) hdec
  refine ⟨C, ?_, ?_⟩
  · have hint : (fun i (s : ℝ≥0) ω => {ω' : Ω | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ ⊤}.indicator
        (fun ω' => fderiv ℝ (fun x : ℝ × V => f x.1 • x.2) (X s ω') ((0 : ℝ), β i s ω')) ω) =
        fun i (s : ℝ≥0) ω => f s • β i s ω := by
      funext i s ω
      rw [Set.indicator_of_mem (by exact ⟨zero_le, le_top⟩), fderiv_scaleMap hd1]
      simp [hXdef]
    rw [hint] at hC
    exact hC
  · filter_upwards [hcont, hform] with ω hω hf'
    refine ⟨hω, fun t => ?_⟩
    have h := hf' t zero_le le_top
    have hdr : (fun s : ℝ≥0 => fderiv ℝ (fun x : ℝ × V => f x.1 • x.2) (X s ω) ((1 : ℝ), (0 : V)) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (fun x : ℝ × V => f x.1 • x.2)) (X s ω) ((0 : ℝ), β i s ω)
          ((0 : ℝ), β i s ω)) = fun s : ℝ≥0 => deriv f s • N s ω := by
      funext s
      simp [fderiv_fderiv_scaleMap hf, fderiv_scaleMap hd1, hXdef, hNv ω hω]
    rw [hdr] at h
    simpa [hXdef, hNv ω hω] using h

end QD.M3Moment
