module

public import QD.Lib.FejerPos
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Fejér density: its Fourier transform and a Sobolev inequality for exponential sums

Source: §13.3. The density `π⁻¹ (sin t / t)²` has Fourier transform `(1 - |δ|/2)₊`; an exponential sum
at the origin is bounded by the integrals, against this density, of the squares of its derivatives of orders in `{0,1}ⁿ`.
-/

public section

open MeasureTheory Complex
open scoped FourierTransform
open QD.Lib.FejerPos (wt integrable_sinc_sq wt_ae integrable_wt wt_nonneg)

namespace QD.M8AverageClaim

/-- The character `e^{iθ}`. -/
@[expose] noncomputable def ch (θ : ℝ) : ℂ :=
  Complex.exp (I * (θ : ℂ))

/-- The factor which one derivative in a coordinate puts on an exponential of frequency `θ`. -/
@[expose] noncomputable def der (b : Bool) (θ : ℝ) : ℂ :=
  if b then I * (θ : ℂ) else 1

/-- The triangle function `(1 - |t|)₊`. -/
noncomputable def tri (t : ℝ) : ℂ :=
  ((max (1 - |t|) 0 : ℝ) : ℂ)

lemma continuous_tri : Continuous tri := by
  unfold tri
  fun_prop

lemma tri_eq_zero {t : ℝ} (ht : t ∉ Set.Ioc (-1 : ℝ) 1) : tri t = 0 := by
  have h : 1 ≤ |t| := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · exact le_trans (by linarith) (neg_le_abs t)
    · exact le_trans h.le (le_abs_self t)
  rw [tri, max_eq_right (by linarith), ofReal_zero]

lemma integrable_tri : Integrable tri := by
  refine continuous_tri.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_)
  intro t ht
  exact tri_eq_zero fun h => ht (Set.Ioc_subset_Icc_self h)

lemma integral_cos_tri (c : ℝ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, 2 * (1 - t) * Real.cos (c * t) = 2 * (1 - Real.cos c) / c ^ 2 := by
  have D : ∀ t : ℝ, HasDerivAt (fun s => 2 * ((1 - s) * Real.sin (c * s) / c - Real.cos (c * s) / c ^ 2))
      (2 * (1 - t) * Real.cos (c * t)) t := by
    intro t
    have hl : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h1 := (((hasDerivAt_id t).const_sub 1).mul hl.sin).div_const c
    have h2 := hl.cos.div_const (c ^ 2)
    refine ((h1.sub h2).const_mul 2).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => D t) (by
    exact (by fun_prop : Continuous fun t => 2 * (1 - t) * Real.cos (c * t)).intervalIntegrable _ _)]
  simp only [mul_one, sub_self, zero_mul, zero_div, mul_zero, Real.sin_zero, Real.cos_zero]
  ring

lemma fourier_tri (ξ : ℝ) : 𝓕 tri ξ = ((Real.sinc (Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set F : ℝ → ℂ := fun t => Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * I) • tri t with hF
  have hFc : Continuous F := by
    rw [hF]
    exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * I)).smul continuous_tri
  have h1 : ∫ t, F t = ∫ t in (-1 : ℝ)..1, F t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    simp only [hF, tri_eq_zero ht, smul_zero]
  have h2 : ∫ t in (-1 : ℝ)..1, F t = ∫ t in (0 : ℝ)..1, (F (-t) + F t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hFc.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _), intervalIntegral.integral_add
      (f := fun t => F (-t)) (g := F) ((hFc.comp continuous_neg).intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg, neg_zero]
  have h3 : ∫ t in (0 : ℝ)..1, (F (-t) + F t) =
      ∫ t in (0 : ℝ)..1, ((2 * (1 - t) * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htri : ∀ s : ℝ, |s| = t → tri s = ((1 - t : ℝ) : ℂ) := by
      intro s hs
      rw [tri, hs, max_eq_left (by linarith [ht.2])]
    simp only [hF, smul_eq_mul]
    rw [htri t (abs_of_nonneg ht.1), htri (-t) (by rw [abs_neg, abs_of_nonneg ht.1])]
    push_cast
    rw [show -2 * (Real.pi : ℂ) * -(t : ℂ) * ξ * I = (2 * Real.pi * ξ * t : ℂ) * I by ring,
      show -2 * (Real.pi : ℂ) * (t : ℂ) * ξ * I = -(2 * Real.pi * ξ * t : ℂ) * I by ring, ← add_mul,
      ← Complex.two_cos]
    ring
  rw [h1, h2, h3, intervalIntegral.integral_ofReal]
  congr 1
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const]
    norm_num
  · have hx : Real.pi * ξ ≠ 0 := mul_ne_zero Real.pi_ne_zero hξ
    have hc : 2 * Real.pi * ξ ≠ 0 := by
      rw [mul_assoc]
      exact mul_ne_zero two_ne_zero hx
    rw [integral_cos_tri _ hc, Real.sinc_of_ne_zero hx,
      show 2 * Real.pi * ξ = 2 * (Real.pi * ξ) by ring, Real.cos_two_mul']
    have h := Real.sin_sq_add_cos_sq (Real.pi * ξ)
    generalize Real.pi * ξ = x at h hx ⊢
    rw [div_pow]
    field_simp
    linear_combination (-1 : ℝ) * h

lemma eighth_le_wt {t : ℝ} (h0 : t ≠ 0) (h1 : |t| ≤ 1) : 1 / 8 ≤ wt t := by
  have hsq : (Real.sin t / t) ^ 2 = (Real.sin |t| / |t|) ^ 2 := by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, Real.sin_neg, neg_div_neg_eq]
  have hx : 0 < |t| := abs_pos.2 h0
  have h5 : 5 / 6 ≤ Real.sin |t| / |t| := by
    rw [le_div_iff₀ hx]
    have h := Real.sin_gt_sub_cube hx
    have h3 : |t| ^ 3 ≤ |t| := pow_le_of_le_one hx.le h1 (by norm_num)
    linarith
  have h6 : (5 / 6 : ℝ) ^ 2 ≤ (Real.sin t / t) ^ 2 := by
    rw [hsq]
    exact pow_le_pow_left₀ (by norm_num) h5 2
  have h7 : (4 : ℝ)⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos Real.pi_le_four
  refine le_trans (by norm_num : (1 / 8 : ℝ) ≤ 4⁻¹ * (5 / 6) ^ 2) ?_
  exact mul_le_mul h7 h6 (sq_nonneg _) (inv_nonneg.2 Real.pi_pos.le)

/-- The Fourier transform of the density: `∫ π⁻¹ (sin t / t)² e^{itδ} dt = (1 - |δ / 2|)₊`. -/
lemma integral_wt_ch (δ : ℝ) : ∫ t, (wt t : ℂ) * ch (t * δ) = ((max (1 - |δ / 2|) 0 : ℝ) : ℂ) := by
  have hF : Integrable (𝓕 tri) := by
    have h : 𝓕 tri = fun ξ => ((Real.sinc (Real.pi * ξ) ^ 2 : ℝ) : ℂ) := funext fourier_tri
    rw [h]
    exact (integrable_sinc_sq.comp_mul_left' Real.pi_ne_zero).ofReal
  have h := congrFun (continuous_tri.fourierInv_fourier_eq integrable_tri hF) (δ / 2)
  rw [Real.fourierInv_eq'] at h
  set g : ℝ → ℂ := fun u => ch (u * δ) * ((Real.sinc u ^ 2 : ℝ) : ℂ) with hg
  have h1 : ∀ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ (δ / 2) : ℝ) : ℂ) * I) • 𝓕 tri ξ = g (Real.pi * ξ) := by
    intro ξ
    rw [fourier_tri, smul_eq_mul, hg]
    simp only [ch, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  simp_rw [h1] at h
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 Real.pi_pos)] at h
  rw [← tri, ← h, ← integral_smul]
  refine integral_congr_ae (wt_ae.mono fun t ht => ?_)
  simp only [ht, hg, real_smul]
  push_cast
  ring

lemma norm_ch (θ : ℝ) : ‖ch θ‖ = 1 := by
  rw [ch, mul_comm, norm_exp_ofReal_mul_I]

lemma continuous_ch : Continuous ch := by
  unfold ch
  fun_prop

lemma hasDerivAt_expSum {Q : Type*} [Fintype Q] (c : Q → ℂ) (α : Q → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ q, c q * ch (s * α q)) (∑ q, c q * (I * α q) * ch (t * α q)) t := by
  refine HasDerivAt.fun_sum fun q _ => ?_
  have h : HasDerivAt (fun s : ℝ => I * ((s * α q : ℝ) : ℂ)) (I * α q) t := by
    have h0 : HasDerivAt (fun s : ℝ => s * α q) (α q) t := by simpa using (hasDerivAt_id t).mul_const (α q)
    exact h0.ofReal_comp.const_mul I
  refine (h.cexp.const_mul (c q)).congr_deriv ?_
  rw [ch]
  ring

/-- The one-dimensional Sobolev inequality for exponential sums, against the density. -/
lemma sobolev_one {Q : Type*} [Fintype Q] (c : Q → ℂ) (α : Q → ℝ) :
    ‖∑ q, c q‖ ^ 2 ≤ 16 * ∫ t, wt t * (‖∑ q, c q * ch (t * α q)‖ ^ 2 + ‖∑ q, c q * (I * α q) * ch (t * α q)‖ ^ 2) := by
  set f : ℝ → ℂ := fun s => ∑ q, c q * ch (s * α q) with hf
  set f' : ℝ → ℂ := fun t => ∑ q, c q * (I * α q) * ch (t * α q) with hf'
  set H : ℝ → ℝ := fun t => ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 with hH
  set g' : ℝ → ℝ := fun t => 2 * inner ℝ (f t) (f' t) with hg'
  change _ ≤ 16 * ∫ t, wt t * H t
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_ch.comp (by fun_prop))
  have hf'c : Continuous f' := by
    rw [hf']
    exact continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_ch.comp (by fun_prop))
  have hHc : Continuous H := (hfc.norm.pow 2).add (hf'c.norm.pow 2)
  have hg'c : Continuous g' := continuous_const.mul (hfc.inner hf'c)
  have hH0 : ∀ t, 0 ≤ H t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : ∀ t, HasDerivAt (fun s => ‖f s‖ ^ 2) (g' t) t := fun t => (hasDerivAt_expSum c α t).norm_sq
  have hg'H : ∀ t, |g' t| ≤ H t := by
    intro t
    have h := abs_real_inner_le_norm (f t) (f' t)
    rw [hg', abs_mul, abs_two]
    refine le_trans (mul_le_mul_of_nonneg_left h two_pos.le) ?_
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  set J : ℝ := ∫ t in (-1 : ℝ)..1, H t with hJ
  have hsub : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 → |‖f b‖ ^ 2 - ‖f a‖ ^ 2| ≤ J := by
    intro a b ha hab hb
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hg'c.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab (hg'c.norm.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)
      fun t _ => (Real.norm_eq_abs _).le.trans (hg'H t)).trans ?_
    exact intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall hH0)
      (hHc.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f 0‖ ^ 2 ≤ H t + J := by
    intro t ht
    have h1 : ‖f 0‖ ^ 2 - ‖f t‖ ^ 2 ≤ J := by
      rcases le_total t 0 with h | h
      · exact (le_abs_self _).trans (hsub t 0 ht.1 h zero_le_one)
      · refine (le_abs_self _).trans ?_
        rw [abs_sub_comm]
        exact hsub 0 t (by norm_num) h ht.2
    have h2 : ‖f t‖ ^ 2 ≤ H t := le_add_of_nonneg_right (sq_nonneg _)
    linarith
  have hint : 2 * ‖f 0‖ ^ 2 ≤ 3 * J := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => ‖f 0‖ ^ 2) (g := fun t => H t + J)
      (by norm_num : (-1 : ℝ) ≤ 1) intervalIntegrable_const
      ((hHc.add continuous_const).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_add (hHc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, ← hJ, smul_eq_mul, smul_eq_mul] at h
    linarith
  have hbd : ∀ t, ‖H t‖ ≤ (∑ q, ‖c q‖) ^ 2 + (∑ q, ‖c q * (I * α q)‖) ^ 2 := by
    intro t
    have key : ∀ d : Q → ℂ, ‖∑ q, d q * ch (t * α q)‖ ≤ ∑ q, ‖d q‖ := fun d =>
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => by rw [norm_mul, norm_ch, mul_one])
    rw [Real.norm_of_nonneg (hH0 t)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (key c) 2) (pow_le_pow_left₀ (norm_nonneg _) (key _) 2)
  have hwH : Integrable fun t => wt t * H t :=
    integrable_wt.mul_bdd hHc.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  have hJw : J ≤ 8 * ∫ t, wt t * H t := by
    rw [hJ, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
    refine le_trans (setIntegral_mono_on_ae (g := fun t => 8 * (wt t * H t)) hHc.integrableOn_Ioc
      (hwH.const_mul 8).integrableOn measurableSet_Ioc ?_)
      (setIntegral_le_integral (hwH.const_mul 8) (Filter.Eventually.of_forall fun t =>
        mul_nonneg (by norm_num) (mul_nonneg (wt_nonneg t) (hH0 t))))
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht htm
    have h := eighth_le_wt ht (abs_le.2 ⟨htm.1.le, htm.2⟩)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hH0 t) (by linarith)
  have h0 : f 0 = ∑ q, c q := by simp [hf, ch]
  rw [h0] at hint
  have hI : 0 ≤ ∫ t, wt t * H t := integral_nonneg fun t => mul_nonneg (wt_nonneg t) (hH0 t)
  linarith

variable {Q : Type*} [Fintype Q]

/-- The density times the squared modulus of an exponential sum is integrable. -/
lemma integrable_wt_expSum (n : ℕ) (a : Q → ℂ) (ξ : Q → Fin n → ℝ) (ε : Fin n → Bool) :
    Integrable fun u : Fin n → ℝ =>
      (∏ i, wt (u i)) * ‖∑ q, a q * ∏ i, (der (ε i) (ξ q i) * ch (u i * ξ q i))‖ ^ 2 := by
  have hc : Continuous fun u : Fin n → ℝ => ‖∑ q, a q * ∏ i, (der (ε i) (ξ q i) * ch (u i * ξ q i))‖ ^ 2 := by
    refine ((continuous_finsetSum _ fun q _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_const.mul (continuous_ch.comp ?_))).norm).pow 2
    fun_prop
  refine (Integrable.fintype_prod (f := fun _ : Fin n => wt) fun _ => integrable_wt).mul_bdd
    (c := (∑ q, ‖a q‖ * ∏ i, ‖der (ε i) (ξ q i)‖) ^ 2) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => ?_)) 2
  rw [norm_mul, norm_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [norm_mul, norm_ch, mul_one]

/-- The Sobolev inequality for exponential sums in `n` variables: derivatives of orders in `{0,1}ⁿ`. -/
lemma sobolev (n : ℕ) : ∀ (a : Q → ℂ) (ξ : Q → Fin n → ℝ),
    ‖∑ q, a q‖ ^ 2 ≤ 16 ^ n * ∑ ε : Fin n → Bool, ∫ u : Fin n → ℝ,
      (∏ i, wt (u i)) * ‖∑ q, a q * ∏ i, (der (ε i) (ξ q i) * ch (u i * ξ q i))‖ ^ 2 := by
  induction n with
  | zero =>
    intro a ξ
    have h : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real, volume_pi, Measure.pi_univ]
      simp
    simp [integral_unique, h]
  | succ n ih =>
    intro a ξ
    let c : Bool → ℝ → Q → ℂ := fun b t q => a q * (der b (ξ q 0) * ch (t * ξ q 0))
    let G : Bool → (Fin n → Bool) → ℝ → (Fin n → ℝ) → ℝ := fun b ε t u =>
      (∏ i, wt (u i)) * ‖∑ q, c b t q * ∏ i, (der (ε i) (ξ q i.succ) * ch (u i * ξ q i.succ))‖ ^ 2
    set F : (Fin (n + 1) → Bool) → (Fin (n + 1) → ℝ) → ℝ := fun ε u =>
      (∏ i, wt (u i)) * ‖∑ q, a q * ∏ i, (der (ε i) (ξ q i) * ch (u i * ξ q i))‖ ^ 2 with hF
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hsplit : ∀ b ε t u, F (Fin.cons b ε) (Fin.cons t u) = wt t * G b ε t u := by
      intro b ε t u
      simp only [hF, G, c, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    have hsymm : ∀ p : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
      intro p
      change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 = _
      rw [Fin.insertNth_zero']
    have hFi : ∀ b ε, Integrable fun p : ℝ × (Fin n → ℝ) => wt p.1 * G b ε p.1 p.2 := by
      intro b ε
      have h : Integrable (F (Fin.cons b ε)) := integrable_wt_expSum (n + 1) a ξ _
      refine (hmp.integrable_comp_of_integrable h).congr (Filter.Eventually.of_forall fun p => ?_)
      rw [Function.comp_apply, hsymm, hsplit]
    have hint : ∀ b ε, ∫ u, F (Fin.cons b ε) u = ∫ t, wt t * ∫ u, G b ε t u := by
      intro b ε
      have h := hmp.integral_comp' (F (Fin.cons b ε))
      simp_rw [hsymm, hsplit] at h
      rw [← h, Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hFi b ε)]
      simp_rw [integral_const_mul]
    have hFi' : ∀ b ε, Integrable fun t => wt t * ∫ u, G b ε t u := by
      intro b ε
      have h := hFi b ε
      rw [Measure.volume_eq_prod] at h
      simpa only [integral_const_mul] using h.integral_prod_left
    have h1 := sobolev_one a fun q => ξ q 0
    have h2 : ∫ t, wt t * (‖∑ q, a q * ch (t * ξ q 0)‖ ^ 2 + ‖∑ q, a q * (I * ξ q 0) * ch (t * ξ q 0)‖ ^ 2) ≤
        ∫ t, ∑ b : Bool, ∑ ε : Fin n → Bool, 16 ^ n * (wt t * ∫ u, G b ε t u) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
        mul_nonneg (wt_nonneg t) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun ε _ => (hFi' b ε).const_mul _)
        (Filter.Eventually.of_forall fun t => ?_)
      have e : ‖∑ q, a q * ch (t * ξ q 0)‖ ^ 2 + ‖∑ q, a q * (I * ξ q 0) * ch (t * ξ q 0)‖ ^ 2 =
          ∑ b : Bool, ‖∑ q, c b t q‖ ^ 2 := by
        rw [Fintype.sum_bool, add_comm]
        simp only [c, der, ite_true, Bool.false_eq_true, ite_false, one_mul, mul_assoc]
      change wt t * _ ≤ ∑ b : Bool, ∑ ε : Fin n → Bool, 16 ^ n * (wt t * ∫ u, G b ε t u)
      rw [e, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      refine (mul_le_mul_of_nonneg_left (ih (c b t) fun q i => ξ q i.succ) (wt_nonneg t)).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ => by ring
    have h3 : ∫ t, ∑ b : Bool, ∑ ε : Fin n → Bool, 16 ^ n * (wt t * ∫ u, G b ε t u) =
        16 ^ n * ∑ ε : Fin (n + 1) → Bool, ∫ u, F ε u := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        integral_finsetSum _ fun b _ => integrable_finsetSum _ fun ε _ => (hFi' b ε).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun ε _ => (hFi' b ε).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [integral_const_mul, ← hint]
      rfl
    refine h1.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by norm_num)

end QD.M8AverageClaim
