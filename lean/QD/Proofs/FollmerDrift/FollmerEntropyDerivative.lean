module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerHeatBounds
public import QD.Proofs.FollmerDrift.FollmerGaussianIntegration
public import QD.Proofs.FollmerDrift.WienerBasic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Regularized entropy of the endpoint heat density

The interior entropy derivative for bounded inputs uses the forward Gaussian equation,
the backward heat equation, and Gaussian integration by parts.

## Main results

* `hasDerivAt_integral_regularized_heatEntropy`: the derivative of the regularized entropy.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Laplacian ContDiff Topology ENNReal NNReal

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


private theorem gaussianHeatKernel_le_upper {a b v : ℝ} (ha : 0 < a)
    (hav : a ≤ v) (hvb : v ≤ b) (x : (EuclideanSpace ℝ ι)) :
    gaussianHeatKernel v x ≤
      ((Real.sqrt b) / (Real.sqrt a)) ^ Fintype.card ι * gaussianHeatKernel b x := by
  have hv := ha.trans_le hav
  have hb := hv.trans_le hvb
  have hb' : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  unfold gaussianHeatKernel
  rw [← mul_assoc, ← mul_pow]
  have hnormal :
      Real.sqrt b / Real.sqrt a * ((Real.sqrt b)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) =
        (Real.sqrt a)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [div_eq_mul_inv]
    field_simp
  rw [hnormal]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (Real.exp_le_exp.2 ?_)
    (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hav)) (by positivity)
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hvb (by norm_num))

private theorem norm_gaussianHeatKernel_radial_le {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) (x : (EuclideanSpace ℝ ι)) :
    ‖‖x‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v‖ ≤
      (a⁻¹ ^ 2 + (Fintype.card ι : ℝ) * a⁻¹) * (1 + ‖x‖ ^ 2) := by
  have hv := ha.trans_le hav
  have hi := inv_anti₀ ha hav
  have hi2 := pow_le_pow_left₀ (inv_nonneg.2 hv.le) hi 2
  calc
    _ ≤ ‖‖x‖ ^ 2 / v ^ 2‖ + ‖(Fintype.card ι : ℝ) / v‖ := norm_sub_le _ _
    _ = ‖x‖ ^ 2 * v⁻¹ ^ 2 + (Fintype.card ι : ℝ) * v⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 / v ^ 2),
        Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ) / v)]
      ring
    _ ≤ ‖x‖ ^ 2 * a⁻¹ ^ 2 + (Fintype.card ι : ℝ) * a⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left hi2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
    _ ≤ _ := by nlinarith only [sq_nonneg a⁻¹,
      show 0 ≤ (Fintype.card ι : ℝ) * a⁻¹ * ‖x‖ ^ 2 by positivity]

private theorem hasDerivAt_integral_against_gaussianHeatKernel
    {a t b C : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b) (hC : 0 ≤ C)
    {F D : ℝ → (EuclideanSpace ℝ ι) → ℝ} (hm : ∀ u ∈ Ioo a b, Measurable (F u))
    (hmD : Measurable (D t))
    (hbound : ∀ u ∈ Ioo a b, ∀ x, ‖F u x‖ ≤ C ∧ ‖D u x‖ ≤ C)
    (hderiv : ∀ u ∈ Ioo a b, ∀ x, HasDerivAt (fun s => F s x) (D u x) u) :
    HasDerivAt (fun u => ∫ x, F u x * gaussianHeatKernel u x)
      (∫ x, (D t x + F t x * (‖x‖ ^ 2 / t ^ 2 - (Fintype.card ι : ℝ) / t) / 2) *
        gaussianHeatKernel t x) t := by
  let A := ((Real.sqrt b) / (Real.sqrt a)) ^ Fintype.card ι
  let B := a⁻¹ ^ 2 + (Fintype.card ι : ℝ) * a⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : 0 < b := ha.trans (hat.trans htb)
  have hp (v : ℝ) : Measurable (gaussianHeatKernel v : (EuclideanSpace ℝ ι) → ℝ) :=
    (continuous_gaussianHeatKernel v).measurable
  have hmajor : Integrable
      (fun x : (EuclideanSpace ℝ ι) => C * (1 + B) * A * (1 + ‖x‖ ^ 2) * gaussianHeatKernel b x) := by
    apply (integrable_mul_gaussianHeatKernel_iff hb).2
    exact ((integrable_const 1).add (integrable_norm_pow_gaussianVec _ 2)).const_mul _
  have hboundD (u : ℝ) (hu : u ∈ Ioo a b) (x : (EuclideanSpace ℝ ι)) :
      ‖D u x + F u x * (‖x‖ ^ 2 / u ^ 2 - (Fintype.card ι : ℝ) / u) / 2‖ ≤
        C * (1 + B) * (1 + ‖x‖ ^ 2) := by
    have hrad := norm_gaussianHeatKernel_radial_le ha hu.1.le x
    have h0 := (hbound u hu x).1
    have h1 := (hbound u hu x).2
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ C + C * (B * (1 + ‖x‖ ^ 2)) := by
        refine add_le_add h1 ((div_le_self (by positivity) (by norm_num)).trans ?_)
        exact mul_le_mul h0 hrad (norm_nonneg _) hC
      _ ≤ _ := by nlinarith only [mul_nonneg hC (sq_nonneg ‖x‖)]
  have ht : t ∈ Ioo a b := ⟨hat, htb⟩
  have hs : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => F u x * gaussianHeatKernel u x)
    (F' := fun u x => (D u x + F u x *
      (‖x‖ ^ 2 / u ^ 2 - (Fintype.card ι : ℝ) / u) / 2) * gaussianHeatKernel u x)
    (μ := volume) hs ?_ ?_ ?_ ?_ hmajor ?_).2
  · exact hs.mono fun u hu => ((hm u hu).mul (hp u)).aestronglyMeasurable
  · apply (integrable_mul_gaussianHeatKernel_iff (ha.trans hat)).2
    exact (integrable_const C).mono' (hm t ht).aestronglyMeasurable
      (ae_of_all _ fun x => (hbound t ht x).1)
  · have hr : Measurable (fun x : (EuclideanSpace ℝ ι) => ‖x‖ ^ 2 / t ^ 2 - (Fintype.card ι : ℝ) / t) := by
      fun_prop
    exact ((hmD.add (((hm t ht).mul hr).div_const 2)).mul (hp t)).aestronglyMeasurable
  · refine ae_of_all _ fun x u hu => ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussianHeatKernel_pos (ha.trans hu.1) x).le]
    calc
      _ ≤ (C * (1 + B) * (1 + ‖x‖ ^ 2)) * (A * gaussianHeatKernel b x) :=
        mul_le_mul (hboundD u hu x) (gaussianHeatKernel_le_upper ha hu.1.le hu.2.le x)
          (gaussianHeatKernel_pos (ha.trans hu.1) x).le (by positivity)
      _ = _ := by ring
  · refine ae_of_all _ fun x u hu => ?_
    convert (hderiv u hu x).mul (hasDerivAt_gaussianHeatKernel_variance u (ha.trans hu.1) x)
      using 1
    ring

private noncomputable def entropyReg (ε y : ℝ) : ℝ := (y + ε) * Real.log (y + ε)

private theorem hasDerivAt_entropyReg {ε y : ℝ} (hy : 0 < y + ε) :
    HasDerivAt (entropyReg ε) (Real.log (y + ε) + 1) y := by
  have h := (hasDerivAt_id y).add_const ε
  have hl : HasDerivAt (fun u => Real.log (u + ε)) (y + ε)⁻¹ y := by
    simpa only [one_div, id_eq] using h.log hy.ne'
  convert h.mul hl using 1
  · rfl
  · rw [id_eq, one_mul, mul_inv_cancel₀ hy.ne', add_comm]

private theorem contDiff_entropyReg_comp {ε : ℝ} (hε : 0 < ε) {h : (EuclideanSpace ℝ ι) → ℝ}
    (hh : ContDiff ℝ 2 h) (h0 : ∀ x, 0 ≤ h x) :
    ContDiff ℝ 2 (fun x => entropyReg ε (h x)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have ha : ContDiffAt ℝ 2 (fun x => h x + ε) x :=
    hh.contDiffAt.add contDiffAt_const
  exact ha.mul (ha.log (add_pos_of_nonneg_of_pos (h0 x) hε).ne')

private theorem fderiv_entropyReg_comp {ε : ℝ} (hε : 0 < ε) {h : (EuclideanSpace ℝ ι) → ℝ}
    (hh : Differentiable ℝ h) (h0 : ∀ x, 0 ≤ h x) (x : (EuclideanSpace ℝ ι)) :
    fderiv ℝ (fun y => entropyReg ε (h y)) x =
      (Real.log (h x + ε) + 1) • fderiv ℝ h x :=
  ((hasDerivAt_entropyReg (add_pos_of_nonneg_of_pos (h0 x) hε)).comp_hasFDerivAt
    x (hh x).hasFDerivAt).fderiv

private theorem iteratedFDeriv_two_entropyReg_comp {ε : ℝ} (hε : 0 < ε) {h : (EuclideanSpace ℝ ι) → ℝ}
    (hh : ContDiff ℝ 2 h) (h0 : ∀ x, 0 ≤ h x) (x : (EuclideanSpace ℝ ι)) (a : Fin 2 → (EuclideanSpace ℝ ι)) :
    iteratedFDeriv ℝ 2 (fun y => entropyReg ε (h y)) x a =
      (h x + ε)⁻¹ * fderiv ℝ h x (a 0) * fderiv ℝ h x (a 1) +
        (Real.log (h x + ε) + 1) * iteratedFDeriv ℝ 2 h x a := by
  have hdiff := hh.differentiable (by norm_num)
  have hdiff' := (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl : HasFDerivAt (fun y => Real.log (h y + ε) + 1)
      ((h x + ε)⁻¹ • fderiv ℝ h x) x :=
    (((hdiff x).hasFDerivAt.add_const ε).log (add_pos_of_nonneg_of_pos (h0 x) hε).ne').add_const 1
  have hprod := (hl.smul (hdiff' x).hasFDerivAt).fderiv
  simp only [iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (fun y => entropyReg ε (h y)) =
    fun y => (Real.log (h y + ε) + 1) • fderiv ℝ h y from
    funext (fderiv_entropyReg_comp hε hdiff h0)]
  change (fderiv ℝ ((fun y => Real.log (h y + ε) + 1) • fderiv ℝ h) x (a 0)) (a 1) = _
  rw [hprod]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

private theorem laplacian_entropyReg_comp {ε : ℝ} (hε : 0 < ε) {h : (EuclideanSpace ℝ ι) → ℝ}
    (hh : ContDiff ℝ 2 h) (h0 : ∀ x, 0 ≤ h x) (x : (EuclideanSpace ℝ ι)) :
    (Laplacian.laplacian fun y => entropyReg ε (h y)) x =
      ‖gradient h x‖ ^ 2 / (h x + ε) + (Real.log (h x + ε) + 1) * (Laplacian.laplacian h) x := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis h b]
  simp only [b, iteratedFDeriv_two_entropyReg_comp hε hh h0, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
  have hx (i : ι) : (h x + ε)⁻¹ * (gradient h x) i * (gradient h x) i =
      (h x + ε)⁻¹ * (gradient h x) i ^ 2 := by ring
  simp_rw [hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

private theorem bounds_entropyReg {ε : ℝ} (hε : 0 < ε) {C : ℝ} :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ Icc 0 C,
      ‖entropyReg ε y‖ ≤ A ∧ ‖Real.log (y + ε) + 1‖ ≤ A ∧ ‖(y + ε)⁻¹‖ ≤ A := by
  let F := fun y => ‖entropyReg ε y‖ + ‖Real.log (y + ε) + 1‖ + ‖(y + ε)⁻¹‖
  have hF : ContinuousOn F (Icc 0 C) := by
    intro y hy
    have hne : y + ε ≠ 0 := (add_pos_of_nonneg_of_pos hy.1 hε).ne'
    have ha : ContinuousAt (fun z : ℝ => z + ε) y :=
      (continuous_id.add continuous_const).continuousAt
    have hl : ContinuousAt (fun z => Real.log (z + ε)) y :=
      ha.log hne
    have hi := ha.inv₀ hne
    have hp : ContinuousAt (entropyReg ε) y := ha.mul hl
    exact ((hp.norm.add (hl.add continuousAt_const).norm).add hi.norm).continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hF
  refine ⟨max A 0, le_max_right _ _, fun y hy => ?_⟩
  have hb := (hA (mem_image_of_mem F hy)).trans (le_max_left A 0)
  dsimp only [F] at hb
  exact ⟨by linarith only [hb, norm_nonneg (Real.log (y + ε) + 1), norm_nonneg (y + ε)⁻¹],
    by linarith only [hb, norm_nonneg (entropyReg ε y), norm_nonneg (y + ε)⁻¹],
    by linarith only [hb, norm_nonneg (entropyReg ε y), norm_nonneg (Real.log (y + ε) + 1)]⟩

private theorem norm_laplacian_le {h : (EuclideanSpace ℝ ι) → ℝ} {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ C) (x : (EuclideanSpace ℝ ι)) :
    ‖(Laplacian.laplacian h) x‖ ≤ (Fintype.card ι : ℝ) * C := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis h b]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ (α := ι), ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (iteratedFDeriv ℝ 2 h x).le_opNorm ![b i, b i]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, b.norm_eq_one,
    mul_one] at h
  exact h.trans (hC x)

private theorem bound_entropyReg_comp {ε : ℝ} (hε : 0 < ε) {h : (EuclideanSpace ℝ ι) → ℝ}
    (hh : ContDiff ℝ 2 h) (h0 : ∀ x, 0 ≤ h x) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ x, ‖h x‖ ≤ C ∧ ‖fderiv ℝ h x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ C)
    (hReg : ∀ y ∈ Icc 0 C,
      ‖entropyReg ε y‖ ≤ A ∧ ‖Real.log (y + ε) + 1‖ ≤ A ∧ ‖(y + ε)⁻¹‖ ≤ A) :
    let g := fun x => entropyReg ε (h x)
    let B := A * (1 + C + C ^ 2)
    (∀ x, ‖g x‖ ≤ B) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ B) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ B) := by
  have hAt (x : (EuclideanSpace ℝ ι)) : h x ∈ Icc 0 C :=
    ⟨h0 x, by simpa only [Real.norm_of_nonneg (h0 x)] using (hbound x).1⟩
  dsimp only
  refine ⟨fun x => (hReg _ (hAt x)).1.trans ?_, fun x => ?_, fun x => ?_⟩
  · nlinarith only [mul_nonneg hA hC, mul_nonneg hA (sq_nonneg C)]
  · rw [fderiv_entropyReg_comp hε (hh.differentiable (by norm_num)) h0, norm_smul]
    refine (mul_le_mul (hReg _ (hAt x)).2.1 (hbound x).2.1 (norm_nonneg _) hA).trans ?_
    nlinarith only [hA, mul_nonneg hA (sq_nonneg C)]
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun a => ?_
    rw [iteratedFDeriv_two_entropyReg_comp hε hh h0, Fin.prod_univ_two]
    have hfd (i : Fin 2) : ‖fderiv ℝ h x (a i)‖ ≤ C * ‖a i‖ :=
      ((fderiv ℝ h x).le_opNorm (a i)).trans
        (mul_le_mul_of_nonneg_right (hbound x).2.1 (norm_nonneg _))
    have h2 := ((iteratedFDeriv ℝ 2 h x).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hbound x).2.2 (Finset.prod_nonneg fun i _ => norm_nonneg _))
    rw [Fin.prod_univ_two] at h2
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ A * (C * ‖a 0‖) * (C * ‖a 1‖) + A * (C * (‖a 0‖ * ‖a 1‖)) :=
        add_le_add (mul_le_mul (mul_le_mul (hReg _ (hAt x)).2.2 (hfd 0)
          (norm_nonneg _) hA) (hfd 1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hReg _ (hAt x)).2.1 h2 (norm_nonneg _) hA)
      _ ≤ _ := by nlinarith only [show 0 ≤ A * (‖a 0‖ * ‖a 1‖) by positivity]

private theorem continuous_laplacian {h : (EuclideanSpace ℝ ι) → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (Laplacian.laplacian h) := by
  let b := EuclideanSpace.basisFun ι ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis h b]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => (EuclideanSpace ℝ ι)) ℝ ![b i, b i]).continuous.comp
      (hh.continuous_iteratedFDeriv (by norm_num))

/-- Derivative of the regularized expected entropy of a bounded Borel endpoint heat density.
For `ψ(y) = (y + ε) log(y + ε)`, this is
`d (EuclideanSpace ℝ ι)[ψ(h_t(W_t))] / dt = (1/2) (EuclideanSpace ℝ ι)[‖∇h_t(W_t)‖² / (h_t(W_t) + ε)]`
at every interior time. The input need not be normalized. -/
theorem hasDerivAt_integral_regularized_heatEntropy {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {ε : ℝ} (hε : 0 < ε)
    {t : unitInterval} (ht : (t : ℝ) ∈ Ioo 0 1) :
    HasDerivAt (fun u => ∫ w : QD.FollmerDrift.Wiener.WienerPath ι,
      let s := projIcc 0 1 zero_le_one u
      let y := (QD.FollmerDrift.Endpoint.heatDensity f s (w s)).toReal
      (y + ε) * Real.log (y + ε) ∂QD.FollmerDrift.Wiener.wienerMeasure ι)
      (1 / 2 * ∫ w : QD.FollmerDrift.Wiener.WienerPath ι,
        let h := fun x => (QD.FollmerDrift.Endpoint.heatDensity f t x).toReal
        ‖gradient h (w t)‖ ^ 2 / (h (w t) + ε) ∂QD.FollmerDrift.Wiener.wienerMeasure ι) (t : ℝ) := by
  let a := (t : ℝ) / 2
  let b := (1 + (t : ℝ)) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < (t : ℝ) := by dsimp [a]; linarith [ht.1]
  have htb : (t : ℝ) < b := by dsimp [b]; linarith [ht.2]
  have hb : b < 1 := by dsimp [b]; linarith [ht.2]
  have ht' : (t : ℝ) ∈ Ioo a b := ⟨hat, htb⟩
  let proj : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let h := fun u x => (QD.FollmerDrift.Endpoint.heatDensity f (proj u) x).toReal
  let F := fun u x => entropyReg ε (h u x)
  let D := fun u x => (Real.log (h u x + ε) + 1) * (-((Laplacian.laplacian (h u)) x) / 2)
  have hproj (u : ℝ) (hu : u ∈ Ioo a b) : (proj u : ℝ) = u := by
    change (projIcc 0 1 zero_le_one u : ℝ) = _
    rw [projIcc_of_mem zero_le_one
      ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩]
  have hprojT : proj (t : ℝ) = t := Subtype.ext (hproj _ ht')
  have h0 (u : ℝ) (x : (EuclideanSpace ℝ ι)) : 0 ≤ h u x := ENNReal.toReal_nonneg
  have hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top ?_
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := stdGaussian (EuclideanSpace ℝ ι)) hB)
  obtain ⟨C, hC, hBound⟩ := exists_bound_toReal_heatDensity_derivatives_interior hf hB hb
  obtain ⟨A, hA, hReg⟩ := bounds_entropyReg hε (C := C)
  have hC2 (u : ℝ) (hu : u ∈ Ioo a b) : ContDiff ℝ 2 (h u) :=
    contDiff_toReal_heatDensity hf hfin (by
      rw [hproj u hu]; exact ⟨ha.trans hu.1, hu.2.trans hb⟩)
  have hBound' (u : ℝ) (hu : u ∈ Ioo a b) (x : (EuclideanSpace ℝ ι)) :
      ‖h u x‖ ≤ C ∧ ‖fderiv ℝ (h u) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (h u) x‖ ≤ C := by
    have hh := hBound (proj u) x (by rw [hproj u hu]; exact ha.trans hu.1)
      (by rw [hproj u hu]; exact hu.2.le)
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  have hReg' (u : ℝ) (hu : u ∈ Ioo a b) (x : (EuclideanSpace ℝ ι)) :
      ‖F u x‖ ≤ A ∧ ‖Real.log (h u x + ε) + 1‖ ≤ A :=
    let hh := hReg (h u x) ⟨h0 u x, by simpa only [Real.norm_of_nonneg (h0 u x)]
      using (hBound' u hu x).1⟩
    ⟨hh.1, hh.2.1⟩
  have hDF (u : ℝ) (hu : u ∈ Ioo a b) : ContDiff ℝ 2 (F u) :=
    contDiff_entropyReg_comp hε (hC2 u hu) (h0 u)
  have hDCont (u : ℝ) (hu : u ∈ Ioo a b) : Continuous (D u) := by
    have hlog : Continuous (fun x => Real.log (h u x + ε) + 1) :=
      (((hC2 u hu).continuous.add continuous_const).log
        (fun x => (add_pos_of_nonneg_of_pos (h0 u x) hε).ne')).add continuous_const
    exact hlog.mul ((continuous_laplacian (hC2 u hu)).neg.div_const 2)
  have hDbound (u : ℝ) (hu : u ∈ Ioo a b) (x : (EuclideanSpace ℝ ι)) :
      ‖D u x‖ ≤ A * ((Fintype.card ι : ℝ) * C) := by
    change ‖(Real.log (h u x + ε) + 1) * (-((Laplacian.laplacian (h u)) x) / 2)‖ ≤ _
    rw [norm_mul, norm_div, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (hReg' u hu x).2 ((div_le_self (norm_nonneg _) (by norm_num)).trans
      (norm_laplacian_le (fun z => (hBound' u hu z).2.2) x)) (by positivity) hA
  have hD (u : ℝ) (hu : u ∈ Ioo a b) (x : (EuclideanSpace ℝ ι)) :
      HasDerivAt (fun s => F s x) (D u x) u := by
    have ht0 : (proj u : ℝ) ∈ Ioo 0 1 := by
      rw [hproj u hu]; exact ⟨ha.trans hu.1, hu.2.trans hb⟩
    have hhu := hasDerivAt_toReal_heatDensity hf hfin ht0 x
    rw [hproj u hu] at hhu
    exact (hasDerivAt_entropyReg (add_pos_of_nonneg_of_pos (h0 u x) hε)).comp u hhu
  let M := max A (A * ((Fintype.card ι : ℝ) * C))
  have hM : 0 ≤ M := hA.trans (le_max_left _ _)
  have hmain := hasDerivAt_integral_against_gaussianHeatKernel ha hat htb hM
    (fun u hu => (hDF u hu).continuous.measurable) (hDCont _ ht').measurable
    (fun u hu x => ⟨(hReg' u hu x).1.trans (le_max_left _ _),
      (hDbound u hu x).trans (le_max_right _ _)⟩) hD
  have hpath (s : unitInterval) (g : (EuclideanSpace ℝ ι) → ℝ) (hg : Measurable g) :
      (∫ w : QD.FollmerDrift.Wiener.WienerPath ι, g (w s) ∂QD.FollmerDrift.Wiener.wienerMeasure ι) =
        ∫ x, g x ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal (s : ℝ)) := by
    rw [← QD.FollmerDrift.Wiener.map_eval_wienerMeasure ι s,
      integral_map (continuous_eval_const s).measurable.aemeasurable
        hg.aestronglyMeasurable]
  have hmain' := hmain.congr_of_eventuallyEq (f₁ := fun u => ∫
    w : QD.FollmerDrift.Wiener.WienerPath ι, F u (w (proj u)) ∂QD.FollmerDrift.Wiener.wienerMeasure ι) (by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu
      rw [hpath (proj u) (F u) (hDF u hu).continuous.measurable, hproj u hu,
        integral_gaussianVec_eq_integral_mul_gaussianHeatKernel (ha.trans hu.1)])
  refine hmain'.congr_deriv ?_
  symm
  let ν := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal (t : ℝ))
  let hₜ := h (t : ℝ)
  let g := F (t : ℝ)
  have hₜeq : hₜ = fun x => (QD.FollmerDrift.Endpoint.heatDensity f t x).toReal := by
    dsimp only [hₜ, h]
    rw [hprojT]
  have hgrad : Continuous (fun x => ‖gradient hₜ x‖ ^ 2 / (hₜ x + ε)) := by
    have h1 : Continuous (gradient hₜ) :=
      (toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp ((hC2 _ ht').continuous_fderiv (by norm_num))
    exact (h1.norm.pow 2).div ((hC2 _ ht').continuous.add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (h0 _ x) hε).ne')
  change (1 / 2 * ∫ w : QD.FollmerDrift.Wiener.WienerPath ι,
      ‖gradient (fun x => (QD.FollmerDrift.Endpoint.heatDensity f t x).toReal) (w t)‖ ^ 2 /
        ((QD.FollmerDrift.Endpoint.heatDensity f t (w t)).toReal + ε) ∂QD.FollmerDrift.Wiener.wienerMeasure ι) = _
  simp_rw [← hₜeq, ← congrFun hₜeq]
  rw [hpath t _ hgrad.measurable, ← integral_gaussianVec_eq_integral_mul_gaussianHeatKernel ht.1]
  let R := fun x : (EuclideanSpace ℝ ι) => ‖x‖ ^ 2 / (t : ℝ) ^ 2 - (Fintype.card ι : ℝ) / (t : ℝ)
  change 1 / 2 * (∫ x, ‖gradient hₜ x‖ ^ 2 / (hₜ x + ε) ∂ν) =
    ∫ x, D (t : ℝ) x + g x * R x / 2 ∂ν
  have hBD := bound_entropyReg_comp hε (hC2 _ ht') (h0 _) hC hA (hBound' _ ht') hReg
  have hi : (∫ x, (Laplacian.laplacian g) x ∂ν) = ∫ x, g x * R x ∂ν :=
    integral_laplacian_gaussianVec (hDF _ ht') hBD.1 hBD.2.1 hBD.2.2 ht.1
  have hRad : Integrable (fun x => g x * R x) ν := by
    let K := A * (a⁻¹ ^ 2 + (Fintype.card ι : ℝ) * a⁻¹)
    have hgm : Measurable (fun x => g x * R x) := (hDF _ ht').continuous.measurable.mul
      (by dsimp [R]; fun_prop)
    refine (((integrable_const 1).add (integrable_norm_pow_gaussianVec _ 2)).const_mul K).mono'
      hgm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hReg' _ ht' x).1 (norm_gaussianHeatKernel_radial_le ha hat.le x)
      (norm_nonneg _) hA).trans_eq (by simp only [K, Pi.add_apply]; ring)
  have hDInt : Integrable (D (t : ℝ)) ν :=
    (integrable_const _).mono' (hDCont _ ht').aestronglyMeasurable
      (ae_of_all _ (hDbound _ ht'))
  have hLapInt : Integrable (Laplacian.laplacian g) ν := by
    exact (integrable_const _).mono' (continuous_laplacian (hDF _ ht')).aestronglyMeasurable
      (ae_of_all _ fun x => norm_laplacian_le hBD.2.2 x)
  rw [integral_add hDInt (hRad.div_const _), integral_div, ← hi, ← integral_div,
    ← integral_add hDInt (hLapInt.div_const _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change 1 / 2 * (‖gradient hₜ x‖ ^ 2 / (hₜ x + ε)) =
    D (t : ℝ) x + (Laplacian.laplacian fun y => entropyReg ε (hₜ y)) x / 2
  rw [laplacian_entropyReg_comp hε (hC2 _ ht') (h0 _)]
  dsimp only [D, hₜ]
  ring

end QD.FollmerDrift.Follmer
