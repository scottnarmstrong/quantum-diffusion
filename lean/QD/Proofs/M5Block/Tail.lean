module

public import QD.Proofs.M5Block.Noise
public import QD.Proofs.M5Block.Det

/-!
# Gaussian tails of the bilinear forms `w^* H u` (for Lemma 9.8)

A linear functional `∑ cᵢ xᵢ` of independent standard real Gaussians has the tail `2 exp(-r²/(2V))` for `∑ cᵢ² ≤ V`
(Chernoff with the Gaussian moment generating function); the form `w^* (gue s g) u` is such a functional in its real and
imaginary parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace QD.M5Block

open QD.Lib (nv)

section Linear

variable {ι : Type*} [Fintype ι]

lemma tail_one_side (c : ι → ℝ) {V r : ℝ} (hV : 0 < V) (hc : ∑ i, c i ^ 2 ≤ V) (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | r ≤ ∑ i, c i * x i} ≤ Real.exp (-(r ^ 2) / (2 * V)) := by
  set P := Measure.pi fun _ : ι => gaussianReal 0 1 with hP
  set t := r / V with ht
  have ht0 : 0 ≤ t := div_nonneg hr hV.le
  have hprod : ∀ x : ι → ℝ, Real.exp (t * ∑ i, c i * x i) = ∏ i, Real.exp ((t * c i) * x i) := fun x => by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  have hint : Integrable (fun x : ι → ℝ => Real.exp (t * ∑ i, c i * x i)) P := by
    simp_rw [hprod]
    exact Integrable.fintype_prod fun i => integrable_exp_mul_gaussianReal (t * c i)
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := fun x : ι → ℝ => ∑ i, c i * x i) r ht0 hint
  have hmgf : mgf (fun x : ι → ℝ => ∑ i, c i * x i) P t = Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 2) := by
    rw [mgf]
    simp_rw [hprod]
    rw [hP, integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (t * c i * x))]
    have : ∀ i, ∫ x, Real.exp ((t * c i) * x) ∂gaussianReal 0 1 = Real.exp ((t * c i) ^ 2 / 2) := fun i => by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * c i)
      rw [mgf] at this
      simpa using this
    simp_rw [this, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmgf, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h1 : t ^ 2 * (∑ i, c i ^ 2) / 2 ≤ t ^ 2 * V / 2 := by
    have := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
    linarith
  have h2 : -t * r + t ^ 2 * V / 2 = -(r ^ 2) / (2 * V) := by
    rw [ht]
    field_simp
    ring
  linarith

lemma tail_abs (c : ι → ℝ) {V r : ℝ} (hV : 0 < V) (hc : ∑ i, c i ^ 2 ≤ V) (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι => gaussianReal 0 1) {x | r ≤ |∑ i, c i * x i|} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * V))) := by
  set P := Measure.pi fun _ : ι => gaussianReal 0 1
  have hsub : {x : ι → ℝ | r ≤ |∑ i, c i * x i|} ⊆
      {x | r ≤ ∑ i, c i * x i} ∪ {x | r ≤ ∑ i, (-c i) * x i} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib, Set.mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right
      linarith
    · left
      exact h
  have hc' : ∑ i, (-c i) ^ 2 ≤ V := by simpa only [neg_sq] using hc
  have e1 := tail_one_side c hV hc hr
  have e2 := tail_one_side (fun i => -c i) hV hc' hr
  calc P {x | r ≤ |∑ i, c i * x i|} ≤ P {x | r ≤ ∑ i, c i * x i} + P {x | r ≤ ∑ i, (-c i) * x i} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (P.real {x | r ≤ ∑ i, c i * x i}) + ENNReal.ofReal (P.real {x | r ≤ ∑ i, (-c i) * x i}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * V))) + ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * V))) :=
        add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2)
    _ = ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * V))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end Linear

variable {n : Type*} [Fintype n]

/-- The coefficient of `g p` in `w^* (gue s g) u`. -/
noncomputable def formCoef (s : ℝ) (u w : n → ℂ) (p : n × n) : ℂ :=
  ((s / 2 : ℝ) : ℂ) * ((1 + Complex.I) * (star (w p.1) * u p.2) + (1 - Complex.I) * (star (w p.2) * u p.1))

lemma form_gue_eq (s : ℝ) (g : n × n → ℝ) (u w : n → ℂ) :
    star w ⬝ᵥ (gue s g *ᵥ u) = ∑ p : n × n, (g p : ℂ) * formCoef s u w p := by
  have e1 : star w ⬝ᵥ (gue s g *ᵥ u) = ∑ p : n × n, (g p : ℂ) * (((s / 2 : ℝ) : ℂ) * ((1 + Complex.I) *
      (star (w p.1) * u p.2))) + ∑ p : n × n, (g (p.2, p.1) : ℂ) * (((s / 2 : ℝ) : ℂ) * ((1 - Complex.I) *
      (star (w p.1) * u p.2))) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gue_apply]
    push_cast
    ring
  have e2 : ∑ p : n × n, (g (p.2, p.1) : ℂ) * (((s / 2 : ℝ) : ℂ) * ((1 - Complex.I) * (star (w p.1) * u p.2))) =
      ∑ p : n × n, (g p : ℂ) * (((s / 2 : ℝ) : ℂ) * ((1 - Complex.I) * (star (w p.2) * u p.1))) :=
    Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun p => rfl
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [formCoef]
  ring

omit [Fintype n] in
lemma norm_formCoef_sq_le (s : ℝ) (u w : n → ℂ) (p : n × n) :
    ‖formCoef s u w p‖ ^ 2 ≤ s ^ 2 * (‖w p.1‖ ^ 2 * ‖u p.2‖ ^ 2 + ‖w p.2‖ ^ 2 * ‖u p.1‖ ^ 2) := by
  have h1 : ‖(1 + Complex.I)‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have h2 : ‖(1 - Complex.I)‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have hb : ‖formCoef s u w p‖ ≤ |s| / 2 * (√2 * (‖w p.1‖ * ‖u p.2‖) + √2 * (‖w p.2‖ * ‖u p.1‖)) := by
    rw [formCoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h1, h2, norm_star, norm_star]
  have hs : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA := mul_nonneg (norm_nonneg (w p.1)) (norm_nonneg (u p.2))
  have hB := mul_nonneg (norm_nonneg (w p.2)) (norm_nonneg (u p.1))
  calc ‖formCoef s u w p‖ ^ 2 ≤ (|s| / 2 * (√2 * (‖w p.1‖ * ‖u p.2‖) + √2 * (‖w p.2‖ * ‖u p.1‖))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = s ^ 2 / 4 * (√2) ^ 2 * (‖w p.1‖ * ‖u p.2‖ + ‖w p.2‖ * ‖u p.1‖) ^ 2 := by
        rw [← sq_abs s]
        ring
    _ ≤ s ^ 2 * (‖w p.1‖ ^ 2 * ‖u p.2‖ ^ 2 + ‖w p.2‖ ^ 2 * ‖u p.1‖ ^ 2) := by
        rw [hs]
        nlinarith [sq_nonneg (‖w p.1‖ * ‖u p.2‖ - ‖w p.2‖ * ‖u p.1‖), sq_nonneg s]

lemma sum_norm_formCoef_sq_le (s : ℝ) (u w : n → ℂ) :
    ∑ p : n × n, ‖formCoef s u w p‖ ^ 2 ≤ 2 * s ^ 2 * (nv w ^ 2 * nv u ^ 2) := by
  have hw : nv w ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
    rw [QD.Lib.nv, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hu : nv u ^ 2 = ∑ a, ‖u a‖ ^ 2 := by
    rw [QD.Lib.nv, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have A : ∑ p : n × n, ‖w p.1‖ ^ 2 * ‖u p.2‖ ^ 2 = nv w ^ 2 * nv u ^ 2 := by
    rw [hw, hu, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have B : ∑ p : n × n, ‖w p.2‖ ^ 2 * ‖u p.1‖ ^ 2 = nv w ^ 2 * nv u ^ 2 := by
    rw [← A]
    exact Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun p => rfl
  refine (Finset.sum_le_sum fun p _ => norm_formCoef_sq_le s u w p).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, A, B]
  ring

/-- The tail of the bilinear form `w^* (gue s g) u` for `‖u‖, ‖w‖ ≤ 1`. -/
lemma tail_form {s : ℝ} (hs : s ≠ 0) {u w : n → ℂ} (hu : nv u ≤ 1) (hw : nv w ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    noise n {g | t ≤ ‖star w ⬝ᵥ (gue s g *ᵥ u)‖} ≤ ENNReal.ofReal (4 * Real.exp (-(t ^ 2) / (16 * s ^ 2))) := by
  set V := 2 * s ^ 2
  have hV : 0 < V := by positivity
  have hsum : ∑ p : n × n, ‖formCoef s u w p‖ ^ 2 ≤ V := by
    refine (sum_norm_formCoef_sq_le s u w).trans ?_
    have h1 : nv w ^ 2 * nv u ^ 2 ≤ 1 := by
      have a := pow_le_one₀ (n := 2) (nv_nonneg w) hw
      have b := pow_le_one₀ (n := 2) (nv_nonneg u) hu
      calc nv w ^ 2 * nv u ^ 2 ≤ 1 * 1 := mul_le_mul a b (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
    linarith
  have hre : ∑ p : n × n, (formCoef s u w p).re ^ 2 ≤ V :=
    (Finset.sum_le_sum fun p _ => by
      rw [← Complex.sq_norm_sub_sq_im]
      nlinarith [sq_nonneg (formCoef s u w p).im]).trans hsum
  have him : ∑ p : n × n, (formCoef s u w p).im ^ 2 ≤ V :=
    (Finset.sum_le_sum fun p _ => by
      rw [← Complex.sq_norm_sub_sq_re]
      nlinarith [sq_nonneg (formCoef s u w p).re]).trans hsum
  have hsub : {g : n × n → ℝ | t ≤ ‖star w ⬝ᵥ (gue s g *ᵥ u)‖} ⊆
      {g | t / 2 ≤ |∑ p, (formCoef s u w p).re * g p|} ∪ {g | t / 2 ≤ |∑ p, (formCoef s u w p).im * g p|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    rw [form_gue_eq] at hg
    have hre' : (∑ p : n × n, (g p : ℂ) * formCoef s u w p).re = ∑ p, (formCoef s u w p).re * g p := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Complex.re_ofReal_mul, mul_comm]
    have him' : (∑ p : n × n, (g p : ℂ) * formCoef s u w p).im = ∑ p, (formCoef s u w p).im * g p := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Complex.im_ofReal_mul, mul_comm]
    have := Complex.norm_le_abs_re_add_abs_im (∑ p : n × n, (g p : ℂ) * formCoef s u w p)
    rw [hre', him'] at this
    by_contra hcon
    push Not at hcon
    linarith [hcon.1, hcon.2]
  have ht2 : 0 ≤ t / 2 := by positivity
  have e1 := tail_abs (fun p => (formCoef s u w p).re) hV hre ht2
  have e2 := tail_abs (fun p => (formCoef s u w p).im) hV him ht2
  have hexp : -((t / 2) ^ 2) / (2 * V) = -(t ^ 2) / (16 * s ^ 2) := by
    simp only [V]
    field_simp
    ring
  rw [hexp] at e1 e2
  calc noise n {g | t ≤ ‖star w ⬝ᵥ (gue s g *ᵥ u)‖}
      ≤ noise n {g | t / 2 ≤ |∑ p, (formCoef s u w p).re * g p|} +
          noise n {g | t / 2 ≤ |∑ p, (formCoef s u w p).im * g p|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (16 * s ^ 2))) +
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (16 * s ^ 2))) := add_le_add e1 e2
    _ = ENNReal.ofReal (4 * Real.exp (-(t ^ 2) / (16 * s ^ 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end QD.M5Block
