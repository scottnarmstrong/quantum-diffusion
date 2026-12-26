module

public import QD.Proofs.M8LawClaim.Limit
public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# One step of the central limit argument under the conditioned law

For the increment `ΔW_k - a_k` of one grid interval, `E'[Z (e^{v/2} e^{i θ·(ΔW_k - a_k)} - 1)]` is small for bounded `Z`
known at
`t_k`: the conditional variance is the Gaussian one up to the square increment of the martingale `P[F | ℱ]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {F : Set Ω}

/-- The compensated path. -/
noncomputable def compPath (W : ι → ℝ≥0 → Ω → ℝ) (B : ι → ℝ → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W i t ω - timeIntegral (fun s => B i s ω) 0 t

lemma norm_exp_taylor (y : ℝ) :
    ‖cexp (I * y) - 1 - I * y + (y : ℂ) ^ 2 / 2‖ ≤ 4 * y ^ 2 ∧
      ‖cexp (I * y) - 1 - I * y + (y : ℂ) ^ 2 / 2‖ ≤ 4 * |y| ^ 3 := by
  have hn : ‖I * (y : ℂ)‖ = |y| := by rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have e : cexp (I * y) - 1 - I * y + (y : ℂ) ^ 2 / 2 =
      cexp (I * y) - ∑ m ∈ Finset.range 3, (I * y) ^ m / m.factorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    simp only [mul_pow, I_sq]
    ring
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  have h0 : 0 ≤ |y| := abs_nonneg y
  rcases le_or_gt |y| 1 with h | h
  · have h1 := Complex.exp_bound (x := I * y) (by rwa [hn]) (n := 3) (by norm_num)
    rw [← e, hn] at h1
    have h2 : ‖cexp (I * y) - 1 - I * y + (y : ℂ) ^ 2 / 2‖ ≤ |y| ^ 3 := by
      refine h1.trans (mul_le_of_le_one_right (pow_nonneg h0 3) ?_)
      norm_num [Nat.factorial]
    have h3 : |y| ^ 3 ≤ y ^ 2 := hy ▸ pow_le_pow_of_le_one h0 h (by norm_num)
    exact ⟨by linarith [sq_nonneg y], by linarith [pow_nonneg h0 3]⟩
  · have h1 : ‖cexp (I * y) - 1 - I * y + (y : ℂ) ^ 2 / 2‖ ≤ 1 + 1 + |y| + y ^ 2 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hn.le)) ?_)
      · rw [mul_comm, norm_exp_ofReal_mul_I]
      · rw [norm_one]
      · rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, hy]
        simp
    have h2 : |y| ≤ y ^ 2 := hy ▸ le_self_pow₀ h.le two_ne_zero
    have h3 : y ^ 2 ≤ |y| ^ 3 := hy ▸ pow_le_pow_right₀ h.le (by norm_num)
    exact ⟨by linarith, by linarith⟩

lemma norm_taylor_split (x y : ℝ) :
    ‖cexp (I * ((x - y : ℝ) : ℂ)) - 1 - I * ((x - y : ℝ) : ℂ) + ((x - y : ℝ) : ℂ) ^ 2 / 2‖ ≤
      32 * |x| ^ 3 + 16 * y ^ 2 := by
  have h := norm_exp_taylor (x - y)
  have hx : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  have htri : |x - y| ≤ |x| + |y| := abs_sub x y
  rcases le_or_gt |x - y| (2 * |x|) with h1 | h1
  · have h2 : |x - y| ^ 3 ≤ (2 * |x|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    nlinarith [h.2, sq_nonneg y]
  · have h2 : |x - y| ≤ 2 * |y| := by linarith
    have h3 : |x - y| ^ 2 ≤ (2 * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, sq_abs, sq_abs] at h3
    linarith [h.1]

lemma abs_exp_remainder {x : ℝ} (hx : 0 ≤ x) : |Real.exp x - 1 - Real.exp x * x| ≤ x ^ 2 * Real.exp x := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h3 : Real.exp x * (1 - x) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : x * 1 ≤ x * Real.exp x := mul_le_mul_of_nonneg_left (by linarith) hx
  have h5 : x * x * 1 ≤ x * x * Real.exp x := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hx hx)
  have h6 : x * (x + 1) ≤ x * Real.exp x := mul_le_mul_of_nonneg_left h1 hx
  rw [abs_le]
  constructor
  · nlinarith
  · have : 0 ≤ x ^ 2 * Real.exp x := by positivity
    nlinarith

/-- The absolute third moment of the standard Gaussian. -/
noncomputable def gaussThree : ℝ :=
  ∫ z, |z| ^ 3 ∂(gaussianReal 0 1)

/-- `E (1 - Z²)²` for a standard Gaussian `Z`. -/
noncomputable def gaussFour : ℝ :=
  ∫ z, (1 - z ^ 2) ^ 2 ∂(gaussianReal 0 1)

lemma gaussianReal_eq_map (w : ℝ≥0) : gaussianReal 0 w = (gaussianReal 0 1).map (√(w : ℝ) * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.coe_injective (Real.sq_sqrt w.coe_nonneg).symm

lemma integral_gauss_scale (w : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(gaussianReal 0 w) = ∫ z, g (√(w : ℝ) * z) ∂(gaussianReal 0 1) := by
  rw [gaussianReal_eq_map w, integral_map (by fun_prop) hg.aestronglyMeasurable]

section Gauss

variable {x : Ω → ℝ} {w : ℝ≥0}

lemma memLp_of_hasLaw_gauss (hx : HasLaw x (gaussianReal 0 w) P) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp x p P := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := w) p hp
  rw [← hx.map_eq] at h
  exact h.comp_of_map hx.aemeasurable

lemma integral_comp_gauss (hx : HasLaw x (gaussianReal 0 w) P) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g (x ω) ∂P = ∫ z, g (√(w : ℝ) * z) ∂(gaussianReal 0 1) := by
  rw [← integral_gauss_scale w hg, ← hx.map_eq, integral_map hx.aemeasurable hg.aestronglyMeasurable]

lemma integral_sq_gauss (hx : HasLaw x (gaussianReal 0 w) P) : ∫ ω, x ω ^ 2 ∂P = w := by
  have h := variance_id_gaussianReal (μ := 0) (v := w)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  rw [← h, ← hx.map_eq, integral_map hx.aemeasurable (by fun_prop)]
  rfl

lemma integral_abs_cube_gauss (hx : HasLaw x (gaussianReal 0 w) P) :
    ∫ ω, |x ω| ^ 3 ∂P = (w : ℝ) * √(w : ℝ) * gaussThree := by
  rw [integral_comp_gauss hx (g := fun z => |z| ^ 3) (by fun_prop), gaussThree, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [pow_succ, Real.sq_sqrt w.coe_nonneg]

lemma integral_centred_sq_gauss (hx : HasLaw x (gaussianReal 0 w) P) :
    ∫ ω, ((w : ℝ) - x ω ^ 2) ^ 2 ∂P = (w : ℝ) ^ 2 * gaussFour := by
  rw [integral_comp_gauss hx (g := fun z => ((w : ℝ) - z ^ 2) ^ 2) (by fun_prop), gaussFour, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [mul_pow, Real.sq_sqrt w.coe_nonneg]
  ring

end Gauss

/-- A linear combination of the increments of one interval is Gaussian. -/
lemma hasLaw_comb (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (J : Finset ι) (θ : ι → ℝ) :
    HasLaw (fun ω => ∑ i ∈ J, θ i * incr W T n k i ω)
      (gaussianReal 0 (mesh T n * (∑ i ∈ J, θ i ^ 2).toNNReal)) P := by
  have := hW.1
  have hm : Measurable fun ω => ∑ i ∈ J, θ i * incr W T n k i ω :=
    Finset.measurable_sum _ fun i _ => (measurable_incr hW n k i).const_mul _
  refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun u => ?_)⟩
  have hpi := hasLaw_incr_pi (T := T) hW n k J
  have hg : Continuous fun z : J → ℝ => ∏ i : J, cexp (((u * θ i : ℝ) : ℂ) * (z i : ℂ) * I) := by
    fun_prop
  have h1 : charFun (P.map fun ω => ∑ i ∈ J, θ i * incr W T n k i ω) u =
      ∫ z, ∏ i : J, cexp (((u * θ i : ℝ) : ℂ) * (z i : ℂ) * I)
        ∂(Measure.pi fun _ : J => gaussianReal 0 (mesh T n)) := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), ← hpi.map_eq,
      integral_map hpi.aemeasurable hg.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [← Complex.exp_sum, ← Finset.sum_coe_sort J]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact congrArg cexp (Finset.sum_congr rfl fun i _ => by ring)
  rw [h1, integral_fintype_prod_eq_prod (μ := fun _ : J => gaussianReal 0 (mesh T n))
    (fun (i : J) (z : ℝ) => cexp (((u * θ i : ℝ) : ℂ) * (z : ℂ) * I)), charFun_gaussianReal]
  have h2 : ∀ i : J, ∫ z, cexp (((u * θ i : ℝ) : ℂ) * (z : ℂ) * I) ∂(gaussianReal 0 (mesh T n)) =
      cexp (-((mesh T n : ℝ) : ℂ) * ((u * θ i : ℝ) : ℂ) ^ 2 / 2) := by
    intro i
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp only [h2]
  rw [← Complex.exp_sum, Finset.sum_coe_sort J (fun i => -((mesh T n : ℝ) : ℂ) * ((u * θ i : ℝ) : ℂ) ^ 2 / 2)]
  congr 1
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  push_cast
  rw [mul_zero, zero_mul, zero_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma indepFun_comb (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (J : Finset ι) (θ : ι → ℝ) {β : Type} [MeasurableSpace β]
    {Y : Ω → β} (hY : Measurable[ℱ (gridTime T n k)] Y) :
    IndepFun Y (fun ω => ∑ i ∈ J, θ i * incr W T n k i ω) P := by
  have h := indepFun_incr (T := T) hW n k J hY
  have hm : Measurable fun z : J → ℝ => ∑ i : J, θ i * z i :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have e : (fun ω => ∑ i ∈ J, θ i * incr W T n k i ω) =
      (fun z : J → ℝ => ∑ i : J, θ i * z i) ∘ fun ω (i : J) => incr W T n k i ω := by
    funext ω
    exact (Finset.sum_coe_sort J fun i => θ i * incr W T n k i ω).symm
  rw [e]
  exact h.comp measurable_id hm

/-- The martingale `P[F | ℱ_{t_k}]` on the `n`-th grid. -/
noncomputable def probMart (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (F : Set Ω) (n k : ℕ) : Ω → ℝ :=
  (condExp (ℱ (gridTime T n k)) P (F.indicator (fun _ => (1 : ℝ))))

lemma memLp_probMart [IsProbabilityMeasure P] (hF : MeasurableSet F) (n k : ℕ) :
    MemLp (probMart P ℱ T F n k) 2 P :=
  ((memLp_const (1 : ℝ)).indicator hF).condExp one_le_two

lemma integral_probMart_sq_le [IsProbabilityMeasure P] (hF : MeasurableSet F) (n k : ℕ) :
    ∫ ω, probMart P ℱ T F n k ω ^ 2 ∂P ≤ 1 := by
  have h : ∀ᵐ ω ∂P, |probMart P ℱ T F n k ω| ≤ (1 : ℝ) := by
    refine ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ F <;> simp [h]
  refine (integral_mono_ae (memLp_probMart hF n k).integrable_sq (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
  filter_upwards [h] with ω hω
  exact (sq_le_one_iff_abs_le_one _).2 hω

lemma integral_probMart_incr_sq [IsProbabilityMeasure P] (hF : MeasurableSet F) (n k : ℕ) :
    ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P =
      ∫ ω, probMart P ℱ T F n (k + 1) ω ^ 2 ∂P - ∫ ω, probMart P ℱ T F n k ω ^ 2 ∂P := by
  set M := probMart P ℱ T F n with hM
  have h1 : MemLp (M (k + 1)) 2 P := memLp_probMart hF n _
  have h0 : MemLp (M k) 2 P := memLp_probMart hF n _
  have hle : ℱ (gridTime T n k) ≤ ℱ (gridTime T n (k + 1)) := ℱ.mono (gridTime_mono n k.le_succ)
  have h10 : Integrable (M k * M (k + 1)) P := h0.integrable_mul h1
  have hx : ∫ ω, M k ω * M (k + 1) ω ∂P = ∫ ω, M k ω ^ 2 ∂P := by
    have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (gridTime T n k)) (μ := P) (f := M k) (g := M (k + 1))
      stronglyMeasurable_condExp h10 (h1.integrable one_le_two)
    have h3 : (condExp (ℱ (gridTime T n k)) P (M (k + 1))) =ᵐ[P] M k := condExp_condExp_of_le hle (ℱ.le _)
    have h4 : ∫ ω, M k ω * M (k + 1) ω ∂P = ∫ ω, (condExp (ℱ (gridTime T n k)) P (M k * M (k + 1))) ω ∂P := by
      rw [integral_condExp (ℱ.le _)]
      rfl
    rw [h4]
    refine integral_congr_ae ?_
    filter_upwards [h2, h3] with ω h5 h6
    rw [h5, Pi.mul_apply, h6, sq]
  have e : (fun ω => (M (k + 1) ω - M k ω) ^ 2) =
      fun ω => M (k + 1) ω ^ 2 - 2 * (M k ω * M (k + 1) ω) + M k ω ^ 2 := by
    funext ω
    ring
  have i1 : Integrable (fun ω => M (k + 1) ω ^ 2) P := h1.integrable_sq
  have i2 : Integrable (fun ω => 2 * (M k ω * M (k + 1) ω)) P := h10.const_mul 2
  have i3 : Integrable (fun ω => M (k + 1) ω ^ 2 - 2 * (M k ω * M (k + 1) ω)) P := i1.sub i2
  rw [e, integral_add i3 h0.integrable_sq, integral_sub i1 i2, integral_const_mul, hx]
  ring

lemma sum_probMart_incr_sq_le [IsProbabilityMeasure P] (hF : MeasurableSet F) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P ≤ 1 := by
  simp only [integral_probMart_incr_sq hF]
  rw [Finset.sum_Ico_sub (fun k => ∫ ω, probMart P ℱ T F n k ω ^ 2 ∂P) hab]
  have h := integral_probMart_sq_le (ℱ := ℱ) (T := T) (P := P) hF n b
  have h0 : 0 ≤ ∫ ω, probMart P ℱ T F n a ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- `E'[G ΔW_k] = E'[G a_k]` for complex `G` known at `t_k`. -/
lemma integral_complex_mul_incr (hW : IsBrownianFamily P ℱ W) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) (n k : ℕ)
    (i : ι) {G : Ω → ℂ} (hG : Measurable[ℱ (gridTime T n k)] G) (hG2 : MemLp G 2 (P[|F])) :
    ∫ ω, G ω * (incr W T n k i ω : ℂ) ∂(P[|F]) = ∫ ω, G ω * (disc P ℱ W T F n i k ω : ℂ) ∂(P[|F]) := by
  have hi : MemLp (fun ω => (incr W T n k i ω : ℂ)) 2 (P[|F]) :=
    (memLp_cond (memLp_incr hW n k i 2 ENNReal.ofNat_ne_top) hF0).ofReal
  have hd : MemLp (fun ω => (disc P ℱ W T F n i k ω : ℂ)) 2 (P[|F]) := (memLp_disc hW hF0 n k i).ofReal
  have h1 : Integrable (fun ω => G ω * (incr W T n k i ω : ℂ)) (P[|F]) := hG2.integrable_mul hi
  have h2 : Integrable (fun ω => G ω * (disc P ℱ W T F n i k ω : ℂ)) (P[|F]) := hG2.integrable_mul hd
  have hre := integral_mul_incr hW hF hF0 n k i (X := fun ω => (G ω).re) (Complex.measurable_re.comp hG) hG2.re
  have him := integral_mul_incr hW hF hF0 n k i (X := fun ω => (G ω).im) (Complex.measurable_im.comp hG) hG2.im
  rw [← integral_re_add_im h1, ← integral_re_add_im h2]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, re_mul_ofReal, im_mul_ofReal]
  rw [hre, him]

/-- One step of the central limit argument. -/
lemma norm_step_le (hW : IsBrownianFamily P ℱ W) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) (n k : ℕ)
    (J : Finset ι) (θ : ι → ℝ) {Z : Ω → ℂ} (hZ : Measurable[ℱ (gridTime T n k)] Z) (hZ1 : ∀ ω, ‖Z ω‖ ≤ 1)
    {v l : ℝ} (hv : v = (mesh T n : ℝ) * ∑ i ∈ J, θ i ^ 2) (hl : 0 < l) :
    ‖∫ ω, Z ω * ((Real.exp (v / 2) : ℂ) *
        cexp (I * ((∑ i ∈ J, θ i * incr W T n k i ω - ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω : ℝ) : ℂ)) - 1)
        ∂(P[|F])‖ ≤
      (v / 2) ^ 2 * Real.exp (v / 2) + Real.exp (v / 2) *
        ((P F).toReal⁻¹ * (v ^ 2 * gaussFour / l +
            l * ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P) / 4 +
          (33 / 2) * ∫ ω, (∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) ^ 2 ∂(P[|F]) +
          32 * ((P F).toReal⁻¹ * (v * √v * gaussThree))) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have hFm : MeasurableSet F := ℱ.le _ _ hF
  set x : Ω → ℝ := fun ω => ∑ i ∈ J, θ i * incr W T n k i ω with hx
  set y : Ω → ℝ := fun ω => ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω with hy
  set w : ℝ≥0 := mesh T n * (∑ i ∈ J, θ i ^ 2).toNNReal with hw
  have hwv : (w : ℝ) = v := by
    rw [hw, hv, NNReal.coe_mul, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hv0 : 0 ≤ v := hwv ▸ w.coe_nonneg
  have hlaw : HasLaw x (gaussianReal 0 w) P := hasLaw_comb hW n k J θ
  have hxm : Measurable x := Finset.measurable_sum _ fun i _ => (measurable_incr hW n k i).const_mul _
  have hym' : Measurable[ℱ (gridTime T n k)] y :=
    Finset.measurable_sum _ fun i _ => (measurable_disc n k i).const_mul _
  have hym : Measurable y := hym'.mono (ℱ.le _) le_rfl
  have hZm : Measurable Z := hZ.mono (ℱ.le _) le_rfl
  have hZp : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (p : ℝ≥0∞), MemLp Z p ν := fun ν _ p =>
    MemLp.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ hZ1)
  have hxP : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp x p P := fun p hp => memLp_of_hasLaw_gauss hlaw p hp
  have hxQ : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp x p (P[|F]) := fun p hp => memLp_cond (hxP p hp) hF0
  have hyQ : MemLp y 2 (P[|F]) := memLp_finsetSum _ fun i _ => (memLp_disc hW hF0 n k i).const_mul _
  have hyC : MemLp (fun ω => (y ω : ℂ)) 2 (P[|F]) := hyQ.ofReal
  have hxC : MemLp (fun ω => (x ω : ℂ)) 2 (P[|F]) := (hxQ 2 ENNReal.ofNat_ne_top).ofReal
  have hZy : MemLp (fun ω => Z ω * (y ω : ℂ)) 2 (P[|F]) := by
    refine hyC.of_le (hZm.mul (Complex.measurable_ofReal.comp hym)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hZ1 ω)
  -- the drift replaces the increment
  have hswap : ∀ G : Ω → ℂ, Measurable[ℱ (gridTime T n k)] G → MemLp G 2 (P[|F]) →
      ∫ ω, G ω * (x ω : ℂ) ∂(P[|F]) = ∫ ω, G ω * (y ω : ℂ) ∂(P[|F]) := by
    intro G hG hG2
    have hi : ∀ i, Integrable (fun ω => (θ i : ℂ) * (G ω * (incr W T n k i ω : ℂ))) (P[|F]) := fun i => by
      have h : Integrable (fun ω => G ω * (incr W T n k i ω : ℂ)) (P[|F]) := hG2.integrable_mul
        (memLp_cond (memLp_incr hW n k i 2 ENNReal.ofNat_ne_top) hF0).ofReal
      exact h.const_mul _
    have hd : ∀ i, Integrable (fun ω => (θ i : ℂ) * (G ω * (disc P ℱ W T F n i k ω : ℂ))) (P[|F]) := fun i => by
      have h : Integrable (fun ω => G ω * (disc P ℱ W T F n i k ω : ℂ)) (P[|F]) :=
        hG2.integrable_mul (memLp_disc hW hF0 n k i).ofReal
      exact h.const_mul _
    have e1 : (fun ω => G ω * (x ω : ℂ)) = fun ω => ∑ i ∈ J, (θ i : ℂ) * (G ω * (incr W T n k i ω : ℂ)) := by
      funext ω
      simp only [hx, ofReal_sum, ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : (fun ω => G ω * (y ω : ℂ)) =
        fun ω => ∑ i ∈ J, (θ i : ℂ) * (G ω * (disc P ℱ W T F n i k ω : ℂ)) := by
      funext ω
      simp only [hy, ofReal_sum, ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, integral_finsetSum _ fun i _ => hi i, integral_finsetSum _ fun i _ => hd i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_complex_mul_incr hW hF hF0 n k i hG hG2]
  -- the five terms
  set c : ℝ := Real.exp (v / 2) with hc
  set r : Ω → ℂ := fun ω => cexp (I * ((x ω - y ω : ℝ) : ℂ)) - 1 - I * ((x ω - y ω : ℝ) : ℂ) +
    ((x ω - y ω : ℝ) : ℂ) ^ 2 / 2 with hr
  set f1 : Ω → ℂ := fun ω => Z ω * ((c - 1 - c * (v / 2) : ℝ) : ℂ) with hf1
  set f2 : Ω → ℂ := fun ω => Z ω * ((v - x ω ^ 2 : ℝ) : ℂ) with hf2
  set f3 : Ω → ℂ := fun ω => 2 * (Z ω * (y ω : ℂ) * (x ω : ℂ)) - Z ω * (y ω : ℂ) * (y ω : ℂ) with hf3
  set f4 : Ω → ℂ := fun ω => Z ω * (x ω : ℂ) - Z ω * (y ω : ℂ) with hf4
  set f5 : Ω → ℂ := fun ω => Z ω * r ω with hf5
  have hsplit : ∀ ω, Z ω * ((c : ℂ) * cexp (I * ((x ω - y ω : ℝ) : ℂ)) - 1) =
      f1 ω + (c / 2 : ℂ) * f2 ω + (c / 2 : ℂ) * f3 ω + (c * I : ℂ) * f4 ω + (c : ℂ) * f5 ω := by
    intro ω
    simp only [hf1, hf2, hf3, hf4, hf5, hr]
    push_cast
    ring
  have i1 : Integrable f1 (P[|F]) := ((hZp _ 1).integrable le_rfl).mul_const _
  have hg2 : MemLp (fun ω => v - x ω ^ 2) 1 (P[|F]) := by
    refine memLp_one_iff_integrable.2 ((integrable_const v).sub ?_)
    exact (hxQ 2 ENNReal.ofNat_ne_top).integrable_sq
  have i2 : Integrable f2 (P[|F]) :=
    (memLp_one_iff_integrable.1 hg2).ofReal.bdd_mul hZm.aestronglyMeasurable (ae_of_all _ hZ1)
  have i3a : Integrable (fun ω => Z ω * (y ω : ℂ) * (x ω : ℂ)) (P[|F]) := hZy.integrable_mul hxC
  have i3b : Integrable (fun ω => Z ω * (y ω : ℂ) * (y ω : ℂ)) (P[|F]) := hZy.integrable_mul hyC
  have i3 : Integrable f3 (P[|F]) := (i3a.const_mul 2).sub i3b
  have i4a : Integrable (fun ω => Z ω * (x ω : ℂ)) (P[|F]) := (hZp _ 2).integrable_mul hxC
  have i4b : Integrable (fun ω => Z ω * (y ω : ℂ)) (P[|F]) := hZy.integrable one_le_two
  have i4 : Integrable f4 (P[|F]) := i4a.sub i4b
  have hx3 : Integrable (fun ω => |x ω| ^ 3) P := (hxP 3 ENNReal.ofNat_ne_top).integrable_norm_pow three_ne_zero
  have hx3Q : Integrable (fun ω => |x ω| ^ 3) (P[|F]) :=
    (hxQ 3 ENNReal.ofNat_ne_top).integrable_norm_pow three_ne_zero
  have hr_le : ∀ ω, ‖f5 ω‖ ≤ 32 * |x ω| ^ 3 + 16 * y ω ^ 2 := by
    intro ω
    rw [hf5]
    simp only [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hZ1 ω)).trans (norm_taylor_split _ _)
  have hr_int : Integrable (fun ω => 32 * |x ω| ^ 3 + 16 * y ω ^ 2) (P[|F]) :=
    (hx3Q.const_mul 32).add (hyQ.integrable_sq.const_mul 16)
  have hrm : Measurable r := by
    have h : Measurable fun ω => ((x ω - y ω : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hxm.sub hym)
    exact (((Complex.measurable_exp.comp (h.const_mul I)).sub_const 1).sub (h.const_mul I)).add
      ((h.pow_const 2).div_const 2)
  have i5 : Integrable f5 (P[|F]) :=
    hr_int.mono' (hZm.mul hrm).aestronglyMeasurable (ae_of_all _ hr_le)
  have j2 : Integrable (fun ω => (c / 2 : ℂ) * f2 ω) (P[|F]) := i2.const_mul _
  have j3 : Integrable (fun ω => (c / 2 : ℂ) * f3 ω) (P[|F]) := i3.const_mul _
  have j4 : Integrable (fun ω => (c * I : ℂ) * f4 ω) (P[|F]) := i4.const_mul _
  have j5 : Integrable (fun ω => (c : ℂ) * f5 ω) (P[|F]) := i5.const_mul _
  have k2 : Integrable (fun ω => f1 ω + (c / 2 : ℂ) * f2 ω) (P[|F]) := i1.add j2
  have k3 : Integrable (fun ω => f1 ω + (c / 2 : ℂ) * f2 ω + (c / 2 : ℂ) * f3 ω) (P[|F]) := k2.add j3
  have k4 : Integrable (fun ω => f1 ω + (c / 2 : ℂ) * f2 ω + (c / 2 : ℂ) * f3 ω + (c * I : ℂ) * f4 ω) (P[|F]) :=
    k3.add j4
  have htot : ∫ ω, Z ω * ((c : ℂ) * cexp (I * ((x ω - y ω : ℝ) : ℂ)) - 1) ∂(P[|F]) =
      ∫ ω, f1 ω ∂(P[|F]) + (c / 2 : ℂ) * ∫ ω, f2 ω ∂(P[|F]) + (c / 2 : ℂ) * ∫ ω, f3 ω ∂(P[|F]) +
        (c * I : ℂ) * ∫ ω, f4 ω ∂(P[|F]) + (c : ℂ) * ∫ ω, f5 ω ∂(P[|F]) := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add k4 j5, integral_add k3 j4, integral_add k2 j3,
      integral_add i1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have h4 : ∫ ω, f4 ω ∂(P[|F]) = 0 := by
    rw [hf4, integral_sub i4a i4b, hswap Z hZ (hZp _ 2), sub_self]
  have h3 : ‖∫ ω, f3 ω ∂(P[|F])‖ ≤ ∫ ω, y ω ^ 2 ∂(P[|F]) := by
    have h : ∫ ω, f3 ω ∂(P[|F]) = ∫ ω, Z ω * (y ω : ℂ) * (y ω : ℂ) ∂(P[|F]) := by
      rw [hf3, integral_sub (i3a.const_mul 2) i3b, integral_const_mul,
        hswap (fun ω => Z ω * (y ω : ℂ)) (hZ.mul (Complex.measurable_ofReal.comp hym')) hZy]
      ring
    rw [h]
    refine norm_integral_le_of_norm_le hyQ.integrable_sq (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_mul, norm_real, mul_assoc, sq, ← abs_mul_abs_self (y ω)]
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hZ1 ω)
  have h1 : ‖∫ ω, f1 ω ∂(P[|F])‖ ≤ (v / 2) ^ 2 * c := by
    refine (norm_integral_le_of_norm_le_const (C := (v / 2) ^ 2 * c) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    rw [hf1]
    simp only [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hZ1 ω)).trans (abs_exp_remainder (by linarith))
  have h5 : ‖∫ ω, f5 ω ∂(P[|F])‖ ≤
      32 * ((P F).toReal⁻¹ * (v * √v * gaussThree)) + 16 * ∫ ω, y ω ^ 2 ∂(P[|F]) := by
    refine (norm_integral_le_of_norm_le hr_int (ae_of_all _ hr_le)).trans ?_
    rw [integral_add (hx3Q.const_mul 32) (hyQ.integrable_sq.const_mul 16), integral_const_mul, integral_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
    rw [integral_cond, ← hwv, ← integral_abs_cube_gauss hlaw]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hx3 (ae_of_all _ fun _ => by positivity))
      (by positivity)
  have h2 : ‖∫ ω, f2 ω ∂(P[|F])‖ ≤ (P F).toReal⁻¹ * ((v ^ 2 * gaussFour / l +
      l * ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P) / 2) := by
    set g : Ω → ℝ := fun ω => v - x ω ^ 2 with hg
    have hgm : Measurable g := measurable_const.sub (hxm.pow_const 2)
    have hg2P : MemLp g 2 P := by
      refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_
      have h4x : Integrable (fun ω => x ω ^ 4) P := by
        have h := (hxP 4 ENNReal.ofNat_ne_top).integrable_norm_pow (p := 4) (by norm_num)
        refine h.congr (ae_of_all _ fun ω => ?_)
        exact (show Even 4 by decide).pow_abs (x ω)
      have e : (fun ω => g ω ^ 2) = fun ω => v ^ 2 - 2 * v * x ω ^ 2 + x ω ^ 4 := by
        funext ω
        simp only [hg]
        ring
      rw [e]
      exact ((integrable_const _).sub ((hxP 2 ENNReal.ofNat_ne_top).integrable_sq.const_mul _)).add h4x
    have hZg : MemLp (fun ω => Z ω * (g ω : ℂ)) 2 P := by
      refine (hg2P.ofReal (K := ℂ)).of_le (hZm.mul (Complex.measurable_ofReal.comp hgm)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hZ1 ω)
    set M0 : Ω → ℝ := probMart P ℱ T F n k with hM0
    set M1 : Ω → ℝ := probMart P ℱ T F n (k + 1) with hM1
    have hM0m : MemLp M0 2 P := memLp_probMart hFm n _
    have hM1m : MemLp M1 2 P := memLp_probMart hFm n _
    have hM0C : MemLp (fun ω => (M0 ω : ℂ)) 2 P := hM0m.ofReal
    have hM1C : MemLp (fun ω => (M1 ω : ℂ)) 2 P := hM1m.ofReal
    -- the event is replaced by its conditional probability at `t_{k+1}`
    have hstep1 : ∫ ω in F, Z ω * (g ω : ℂ) ∂P = ∫ ω, (M1 ω : ℂ) * (Z ω * (g ω : ℂ)) ∂P := by
      have hm : Measurable[ℱ (gridTime T n (k + 1))] fun ω => Z ω * (g ω : ℂ) := by
        have hxa : Measurable[ℱ (gridTime T n (k + 1))] x :=
          Finset.measurable_sum _ fun i _ => (measurable_incr_adapted hW n k i).const_mul _
        exact (hZ.mono (ℱ.mono (gridTime_mono n k.le_succ)) le_rfl).mul
          (Complex.measurable_ofReal.comp (measurable_const.sub (hxa.pow_const 2)))
      have hFi : Integrable (F.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hFm
      have hcomp : ∀ h : Ω → ℝ, Measurable[ℱ (gridTime T n (k + 1))] h → MemLp h 2 P →
          ∫ ω in F, h ω ∂P = ∫ ω, M1 ω * h ω ∂P := by
        intro h hhm hh2
        have hFh : Integrable (h * F.indicator fun _ => (1 : ℝ)) P := by
          have e : (h * F.indicator fun _ => (1 : ℝ)) = F.indicator h := by
            funext ω
            by_cases hω : ω ∈ F <;> simp [hω]
          rw [e]
          exact (hh2.integrable one_le_two).indicator hFm
        have h6 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (gridTime T n (k + 1))) (μ := P)
          hhm.stronglyMeasurable hFh hFi
        have h7 : ∫ ω in F, h ω ∂P =
            ∫ ω, (condExp (ℱ (gridTime T n (k + 1))) P (h * F.indicator fun _ => (1 : ℝ))) ω ∂P := by
          rw [integral_condExp (ℱ.le _), ← integral_indicator hFm]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          by_cases hω : ω ∈ F <;> simp [hω]
        rw [h7]
        refine integral_congr_ae ?_
        filter_upwards [h6] with ω h8
        rw [h8, Pi.mul_apply, mul_comm]
        rfl
      have i6 : Integrable (fun ω => Z ω * (g ω : ℂ)) (P.restrict F) := (hZg.integrable one_le_two).restrict
      have i7 : Integrable (fun ω => (M1 ω : ℂ) * (Z ω * (g ω : ℂ))) P := hM1C.integrable_mul hZg
      have hre := hcomp (fun ω => (Z ω * (g ω : ℂ)).re) (Complex.measurable_re.comp hm) hZg.re
      have him := hcomp (fun ω => (Z ω * (g ω : ℂ)).im) (Complex.measurable_im.comp hm) hZg.im
      rw [← integral_re_add_im i6, ← integral_re_add_im i7]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, re_ofReal_mul, im_ofReal_mul]
      rw [hre, him]
    -- and at `t_k` the centred square has mean zero
    have hstep0 : ∫ ω, (M0 ω : ℂ) * (Z ω * (g ω : ℂ)) ∂P = 0 := by
      have hG : Measurable[ℱ (gridTime T n k)] fun ω => (M0 ω : ℂ) * Z ω :=
        (Complex.measurable_ofReal.comp stronglyMeasurable_condExp.measurable).mul hZ
      have hind : IndepFun (fun ω => (M0 ω : ℂ) * Z ω) (fun ω => (g ω : ℂ)) P := by
        have h := indepFun_comb (T := T) hW n k J θ hG
        exact h.comp measurable_id (Complex.measurable_ofReal.comp (measurable_const.sub (measurable_id.pow_const 2)))
      have h := hind.integral_fun_mul_eq_mul_integral
        (hG.mono (ℱ.le _) le_rfl).aestronglyMeasurable
        (Complex.measurable_ofReal.comp hgm).aestronglyMeasurable
      have hg0 : ∫ ω, g ω ∂P = 0 := by
        rw [hg, integral_sub (integrable_const _) (hxP 2 ENNReal.ofNat_ne_top).integrable_sq,
          integral_sq_gauss hlaw, hwv]
        simp
      rw [integral_complex_ofReal, hg0, ofReal_zero, mul_zero] at h
      rw [← h]
      exact integral_congr_ae (ae_of_all _ fun ω => (mul_assoc _ _ _).symm)
    have hdiff : ∫ ω in F, Z ω * (g ω : ℂ) ∂P = ∫ ω, ((M1 ω - M0 ω : ℝ) : ℂ) * (Z ω * (g ω : ℂ)) ∂P := by
      have i8 : Integrable (fun ω => (M1 ω : ℂ) * (Z ω * (g ω : ℂ))) P := hM1C.integrable_mul hZg
      have i9 : Integrable (fun ω => (M0 ω : ℂ) * (Z ω * (g ω : ℂ))) P := hM0C.integrable_mul hZg
      have e : (fun ω => ((M1 ω - M0 ω : ℝ) : ℂ) * (Z ω * (g ω : ℂ))) =
          fun ω => (M1 ω : ℂ) * (Z ω * (g ω : ℂ)) - (M0 ω : ℂ) * (Z ω * (g ω : ℂ)) := by
        funext ω
        push_cast
        ring
      rw [e, integral_sub i8 i9, hstep0, sub_zero, hstep1]
    have hbound : ‖∫ ω in F, Z ω * (g ω : ℂ) ∂P‖ ≤
        (v ^ 2 * gaussFour / l + l * ∫ ω, (M1 ω - M0 ω) ^ 2 ∂P) / 2 := by
      rw [hdiff]
      have i10 : Integrable (fun ω => g ω ^ 2 / l) P := hg2P.integrable_sq.div_const _
      have i11 : Integrable (fun ω => l * (M1 ω - M0 ω) ^ 2) P := (hM1m.sub hM0m).integrable_sq.const_mul _
      have i12 : Integrable (fun ω => (g ω ^ 2 / l + l * (M1 ω - M0 ω) ^ 2) / 2) P := (i10.add i11).div_const _
      refine (norm_integral_le_of_norm_le i12 (ae_of_all _ fun ω => ?_)).trans_eq ?_
      · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hZ1 ω)) (abs_nonneg _)).trans ?_
        have h := two_mul_le_add_sq (|g ω| / √l) (|M1 ω - M0 ω| * √l)
        have hs : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
        have e1 : 2 * (|g ω| / √l) * (|M1 ω - M0 ω| * √l) = 2 * (|M1 ω - M0 ω| * |g ω|) := by
          field_simp
        rw [e1, div_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hl.le, mul_comm _ l] at h
        linarith
      · rw [integral_div, integral_add i10 i11, integral_div, integral_const_mul]
        congr 2
        rw [hg, ← hwv, integral_centred_sq_gauss hlaw]
    have e : ∫ ω, f2 ω ∂(P[|F]) = (((P F).toReal⁻¹ : ℝ) : ℂ) * ∫ ω in F, Z ω * (g ω : ℂ) ∂P := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul]
    rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hn2 : ‖(c / 2 : ℂ)‖ = c / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hc0]
    simp
  have hnc : ‖(c : ℂ)‖ = c := by rw [norm_real, Real.norm_of_nonneg hc0]
  rw [htot, h4, mul_zero, add_zero]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 ?_)) ?_)) ?_).trans_eq
    (show (v / 2) ^ 2 * c + c / 2 * ((P F).toReal⁻¹ * ((v ^ 2 * gaussFour / l +
          l * ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P) / 2)) +
        c / 2 * ∫ ω, y ω ^ 2 ∂(P[|F]) +
        c * (32 * ((P F).toReal⁻¹ * (v * √v * gaussThree)) + 16 * ∫ ω, y ω ^ 2 ∂(P[|F])) = _ by ring))
  · rw [norm_mul, hn2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [norm_mul, hn2]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · rw [norm_mul, hnc]
    exact mul_le_mul_of_nonneg_left h5 hc0

end QD.M8LawClaim
