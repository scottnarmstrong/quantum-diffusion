module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactly supported cutoffs and the second-order Taylor bound

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.exists_cutoff`: a function of class `C²` on an open set `U` agrees, on an open neighbourhood of a compact
  `K ⊆ U`, with a compactly supported function of class `C²` on the whole space (product with a smooth Urysohn function).
* `QD.ItoFormula.taylor_two`: for a compactly supported `C²` function `f`, uniformly in `x`,
  `|f y - f x - Df(x)(y-x) - ½ D²f(x)(y-x)(y-x)| ≤ ε ‖y-x‖²` once `‖y-x‖ ≤ δ` (mean value inequality twice along the segment,
  with `D²f` uniformly continuous).
-/

@[expose] public section

open Set Filter Topology Metric

namespace QD.ItoFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_cutoff [FiniteDimensional ℝ E] {U K : Set E} {ψ : E → ℝ} (hU : IsOpen U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ψ' : E → ℝ, ContDiff ℝ 2 ψ' ∧ HasCompactSupport ψ' ∧ ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ EqOn ψ' ψ V := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hsub : cthickening (δ / 3) K ⊆ thickening (2 * δ / 3) K :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) isOpen_thickening
    isClosed_cthickening hsub
  have hcl : closure (thickening (2 * δ / 3) K) ⊆ cthickening (2 * δ / 3) K := closure_thickening_subset_cthickening _ _
  have hcU : cthickening (2 * δ / 3) K ⊆ U := (cthickening_mono (by linarith) K).trans hδU
  have hχc : HasCompactSupport χ := by
    refine (hK.cthickening (r := 2 * δ / 3)).of_isClosed_subset isClosed_closure ?_
    rw [tsupport, hχs]
    exact hcl
  refine ⟨fun x => χ x * ψ x, ?_, hχc.mul_right, thickening (δ / 3) K, isOpen_thickening,
    self_subset_thickening (by positivity) K, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hψ.contDiffAt (hU.mem_nhds hx))
    · have hxc : x ∉ cthickening (2 * δ / 3) K := fun h => hx (hcU h)
      have hev : (fun x => χ x * ψ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hxc] with y hy
        have : χ y = 0 := by
          by_contra h
          exact hy (hcl (subset_closure (hχs ▸ (Function.mem_support.2 h))))
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have : χ x = 1 := (hχ1 x).1 (thickening_subset_cthickening _ _ hx)
    simp only [this, one_mul]

theorem taylor_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : E, ‖y - x‖ ≤ δ →
      |f y - f x - fderiv ℝ f x (y - x) - (1 / 2) * fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) := h1.continuous_fderiv (by norm_num)
  have hD2u : UniformContinuous (fderiv ℝ (fderiv ℝ f)) := ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hD2c
  obtain ⟨δ, hδ, hδu⟩ := (Metric.uniformContinuous_iff (α := E) (β := E →L[ℝ] E →L[ℝ] ℝ)).1 hD2u ε hε
  refine ⟨δ / 2, by positivity, fun x y hxy => ?_⟩
  set h := y - x with hh
  have hdf : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p => (hf.differentiable (by norm_num) p).hasFDerivAt
  have hd2 : ∀ p, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := fun p =>
    (h1.differentiable (by norm_num) p).hasFDerivAt
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • h) h s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  set a := fderiv ℝ f x h
  set b := fderiv ℝ (fderiv ℝ f) x h h
  let v : ℝ → ℝ := fun s => fderiv ℝ f (x + s • h) h - a - s * b
  let u : ℝ → ℝ := fun s => f (x + s • h) - f x - s * a - s ^ 2 / 2 * b
  have hv : ∀ s, HasDerivAt v (fderiv ℝ (fderiv ℝ f) (x + s • h) h h - b) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • h)) (fderiv ℝ (fderiv ℝ f) (x + s • h) h) s :=
      (hd2 _).comp_hasDerivAt s (hpath s)
    have h3 := h2.clm_apply (hasDerivAt_const s h)
    simp only [map_zero, add_zero] at h3
    have h4 := (h3.sub_const a).sub ((hasDerivAt_id s).mul_const b)
    convert h4 using 1
    · funext r; simp only [v, Pi.sub_apply, id]
    · simp
  have hu : ∀ s, HasDerivAt u (v s) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + s • h) h) s :=
      (hdf _).comp_hasDerivAt s (hpath s)
    have h4 := ((h2.sub_const (f x)).sub ((hasDerivAt_id s).mul_const a)).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const b)
    convert h4 using 1
    · funext r; simp only [u, Pi.sub_apply, id]
    · simp only [v, Nat.cast_ofNat]
      ring
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • h‖ < δ := by
    intro s hs
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ δ / 2 := by rw [one_mul]; exact hxy
      _ < δ := by linarith
  have hvb : ∀ s ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + s • h) h h - b‖ ≤ ε * ‖h‖ ^ 2 := by
    intro s hs
    have hd : dist (x + s • h) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hseg s (Ico_subset_Icc_self hs)
    have hlt : ‖fderiv ℝ (fderiv ℝ f) (x + s • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
      have h' := (hδu hd).le
      calc _ = dist (fderiv ℝ (fderiv ℝ f) (x + s • h)) (fderiv ℝ (fderiv ℝ f) x) := (dist_eq_norm (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).symm
        _ ≤ ε := by exact h'
    calc ‖fderiv ℝ (fderiv ℝ f) (x + s • h) h h - b‖
        = ‖(fderiv ℝ (fderiv ℝ f) (x + s • h) - fderiv ℝ (fderiv ℝ f) x) h h‖ := by
          simp [b]
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x + s • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr
      _ = ε * ‖h‖ ^ 2 := by ring
  have hv0 : v 0 = 0 := by simp [v, a]
  have hvle : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s‖ ≤ ε * ‖h‖ ^ 2 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hv s).hasDerivWithinAt) hvb s hs
    rw [hv0, sub_zero, sub_zero] at this
    calc ‖v s‖ ≤ ε * ‖h‖ ^ 2 * s := this
      _ ≤ ε * ‖h‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = ε * ‖h‖ ^ 2 := mul_one _
  have hu1 := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hu s).hasDerivWithinAt)
    (fun s hs => hvle s (Ico_subset_Icc_self hs)) 1 ⟨zero_le_one, le_rfl⟩
  have hu0 : u 0 = 0 := by simp [u]
  rw [hu0, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hu1
  have hu1' : u 1 = f y - f x - fderiv ℝ f x h - 1 / 2 * fderiv ℝ (fderiv ℝ f) x h h := by
    simp only [u, one_smul, hh, add_sub_cancel, one_mul, one_pow, a, b]
  rw [hu1'] at hu1
  exact hu1

end QD.ItoFormula
