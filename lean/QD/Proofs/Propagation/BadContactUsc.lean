module

public import QD.Lib.RelNormForms
public import QD.Lib.RelNorm
public import QD.Lib.EnergyForm
public import QD.Lib.DistOppLimit

/-!
# Proposition 11.1: the relative norm is upper semicontinuous at a coercive form

proof of Proposition 11.1 ("Within each interval the maxima in the tests are continuous") and  
(every inequality that could cause an exit is strict; continuity carries the state past a contact time). Only the lower
semicontinuity of `‖Y‖_Φ` holds in general (`Semicont.lean`). At a form `Φ₀` with `λ ‖f‖² ≤ ⟨f, Φ₀ f⟩` (`λ > 0`) it is also
upper semicontinuous: near `Φ₀` we have `(1 - θ) ⟨f, Φ₀ f⟩ ≤ ⟨f, Φ f⟩` (`form_le_of_near`), so `‖Y‖_Φ ≤ (1 - θ)⁻¹ ‖Y‖_{Φ₀}`
(`relNorm_le_of_form_le`), and `‖Y - Y₀‖_{Φ₀} ≤ λ⁻¹ ∑ |(Y - Y₀)ᵢⱼ|` (`relNorm_le_of_coercive`). Hence a strict bound at the
limit holds eventually (`relNorm_eventually_lt`), and so does a strict bound on `dist_τ` of (5.28) when the energy form
at the limit is coercive (`distOpp_eventually_lt`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.RelNormForms QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ]

/-- The squared Euclidean length `∑ |fᵢ|²`. -/
noncomputable def sqLen (f : σ → ℂ) : ℝ := ∑ i, ‖f i‖ ^ 2

lemma sqLen_nonneg (f : σ → ℂ) : 0 ≤ sqLen f := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_le_sqrt_sqLen (f : σ → ℂ) (i : σ) : ‖f i‖ ≤ √(sqLen f) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖f j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The entrywise `ℓ¹` size `∑ |Dᵢⱼ|`. -/
noncomputable def entrySum (D : Matrix σ σ ℂ) : ℝ := ∑ i, ∑ j, ‖D i j‖

lemma entrySum_nonneg (D : Matrix σ σ ℂ) : 0 ≤ entrySum D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The pairing is bounded by the entrywise size and the Euclidean lengths. -/
lemma norm_pairing_le (D : Matrix σ σ ℂ) (f w : σ → ℂ) :
    ‖star f ⬝ᵥ (D *ᵥ w)‖ ≤ entrySum D * √(sqLen f) * √(sqLen w) := by
  have e : star f ⬝ᵥ (D *ᵥ w) = ∑ i, ∑ j, star (f i) * (D i j * w j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [e, entrySum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h1 := norm_le_sqrt_sqLen f i
  have h2 := norm_le_sqrt_sqLen w j
  have h3 : ‖D i j‖ * ‖w j‖ ≤ ‖D i j‖ * √(sqLen w) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  calc ‖f i‖ * (‖D i j‖ * ‖w j‖) ≤ √(sqLen f) * (‖D i j‖ * √(sqLen w)) :=
        mul_le_mul h1 h3 (by positivity) (Real.sqrt_nonneg _)
    _ = ‖D i j‖ * √(sqLen f) * √(sqLen w) := by ring

/-- At a coercive form, the relative norm is bounded by the entrywise size. -/
lemma relNorm_le_of_coercive {Φ₀ : Matrix σ σ ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hco : ∀ f, lam * sqLen f ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) (D : Matrix σ σ ℂ) :
    relNorm Φ₀ D ≤ ENNReal.ofReal (entrySum D / lam) := by
  have hs : ∀ f, √lam * √(sqLen f) ≤ formLen Φ₀ f := fun f => by
    rw [← Real.sqrt_mul hlam.le]
    exact Real.sqrt_le_sqrt (hco f)
  have hl : 0 < √lam := Real.sqrt_pos.2 hlam
  refine relNorm_le_of_norm_form_le (div_nonneg (entrySum_nonneg D) hlam.le) fun f w => ?_
  have hf : √(sqLen f) ≤ formLen Φ₀ f / √lam := by rw [le_div_iff₀ hl, mul_comm]; exact hs f
  have hw : √(sqLen w) ≤ formLen Φ₀ w / √lam := by rw [le_div_iff₀ hl, mul_comm]; exact hs w
  have hfw : √(sqLen f) * √(sqLen w) ≤ formLen Φ₀ f / √lam * (formLen Φ₀ w / √lam) :=
    mul_le_mul hf hw (Real.sqrt_nonneg _) (div_nonneg (formLen_nonneg _ _) hl.le)
  have hll : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
  calc ‖star f ⬝ᵥ (D *ᵥ w)‖ ≤ entrySum D * √(sqLen f) * √(sqLen w) := norm_pairing_le D f w
    _ = entrySum D * (√(sqLen f) * √(sqLen w)) := by ring
    _ ≤ entrySum D * (formLen Φ₀ f / √lam * (formLen Φ₀ w / √lam)) :=
        mul_le_mul_of_nonneg_left hfw (entrySum_nonneg D)
    _ = entrySum D / (√lam * √lam) * formLen Φ₀ f * formLen Φ₀ w := by field_simp
    _ = entrySum D / lam * formLen Φ₀ f * formLen Φ₀ w := by rw [hll]

/-- **Comparison of forms**: `⟨f, Φ₀ f⟩ ≤ κ ⟨f, Φ f⟩` gives `‖Y‖_Φ ≤ κ ‖Y‖_{Φ₀}`. -/
lemma relNorm_le_of_form_le {Φ Φ₀ Y : Matrix σ σ ℂ} {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hY : relNorm Φ₀ Y ≤ ENNReal.ofReal e)
    (h : ∀ f, (star f ⬝ᵥ (Φ₀ *ᵥ f)).re ≤ κ * (star f ⬝ᵥ (Φ *ᵥ f)).re) :
    relNorm Φ Y ≤ ENNReal.ofReal (e * κ) := by
  have hl : ∀ f, formLen Φ₀ f ≤ √κ * formLen Φ f := fun f => by
    unfold formLen
    rw [← Real.sqrt_mul hκ]
    exact Real.sqrt_le_sqrt (h f)
  refine relNorm_le_of_norm_form_le (mul_nonneg he hκ) fun f w => ?_
  have hfw : formLen Φ₀ f * formLen Φ₀ w ≤ (√κ * formLen Φ f) * (√κ * formLen Φ w) :=
    mul_le_mul (hl f) (hl w) (formLen_nonneg _ _) (by have := formLen_nonneg Φ f; positivity)
  have hkk : √κ * √κ = κ := Real.mul_self_sqrt hκ
  calc ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ e * formLen Φ₀ f * formLen Φ₀ w := norm_form_le_of_relNorm_le he hY f w
    _ = e * (formLen Φ₀ f * formLen Φ₀ w) := by ring
    _ ≤ e * ((√κ * formLen Φ f) * (√κ * formLen Φ w)) := mul_le_mul_of_nonneg_left hfw he
    _ = e * (√κ * √κ) * formLen Φ f * formLen Φ w := by ring
    _ = e * κ * formLen Φ f * formLen Φ w := by rw [hkk]

/-- Near a coercive form: `(1 - θ) ⟨f, Φ₀ f⟩ ≤ ⟨f, Φ f⟩` once `∑ |(Φ - Φ₀)ᵢⱼ| ≤ θ λ`. -/
lemma form_le_of_near {Φ Φ₀ : Matrix σ σ ℂ} {lam θ : ℝ}
    (hco : ∀ f, lam * sqLen f ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) (hθ : 0 ≤ θ) (hD : entrySum (Φ - Φ₀) ≤ θ * lam) (f : σ → ℂ) :
    (1 - θ) * (star f ⬝ᵥ (Φ₀ *ᵥ f)).re ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re := by
  have e : (star f ⬝ᵥ (Φ *ᵥ f)).re = (star f ⬝ᵥ (Φ₀ *ᵥ f)).re + (star f ⬝ᵥ ((Φ - Φ₀) *ᵥ f)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring
  have h1 : -(star f ⬝ᵥ ((Φ - Φ₀) *ᵥ f)).re ≤ entrySum (Φ - Φ₀) * √(sqLen f) * √(sqLen f) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_pairing_le _ f f))
  have h2 : √(sqLen f) * √(sqLen f) = sqLen f := Real.mul_self_sqrt (sqLen_nonneg f)
  have h3 : entrySum (Φ - Φ₀) * sqLen f ≤ θ * lam * sqLen f := mul_le_mul_of_nonneg_right hD (sqLen_nonneg f)
  have h4 : θ * (lam * sqLen f) ≤ θ * (star f ⬝ᵥ (Φ₀ *ᵥ f)).re := mul_le_mul_of_nonneg_left (hco f) hθ
  rw [mul_assoc, h2] at h1
  rw [e]
  linarith only [h1, h3, h4]

/-- The entrywise size of `A k - A₀` tends to `0` along `A k → A₀`. -/
lemma tendsto_entrySum_sub {α : Type*} {l : Filter α} {A : α → Matrix σ σ ℂ} {A₀ : Matrix σ σ ℂ}
    (hA : Tendsto A l (𝓝 A₀)) : Tendsto (fun k => entrySum (A k - A₀)) l (𝓝 0) := by
  have h : Tendsto (fun k => ∑ i, ∑ j, ‖A k i j - A₀ i j‖) l (𝓝 (∑ i : σ, ∑ j : σ, ‖A₀ i j - A₀ i j‖)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((((continuous_apply j).comp (continuous_apply i)).tendsto A₀).comp hA).sub_const _ |>.norm
  simp only [sub_self, norm_zero, Finset.sum_const_zero] at h
  exact h

/-- **Upper semicontinuity of the relative norm at a coercive form**, along any filter. -/
theorem relNorm_eventually_lt {α : Type*} {l : Filter α} {Φ Y : α → Matrix σ σ ℂ} {Φ₀ Y₀ : Matrix σ σ ℂ}
    (hΦ : Tendsto Φ l (𝓝 Φ₀)) (hY : Tendsto Y l (𝓝 Y₀)) {lam : ℝ} (hlam : 0 < lam)
    (hco : ∀ f, lam * sqLen f ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) {y : ℝ≥0∞} (hy : relNorm Φ₀ Y₀ < y) :
    ∀ᶠ k in l, relNorm (Φ k) (Y k) < y := by
  have hr : relNorm Φ₀ Y₀ ≤ ENNReal.ofReal (entrySum Y₀ / lam) := by
    simpa using relNorm_le_of_coercive hlam hco Y₀
  have hfin : relNorm Φ₀ Y₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  set e := (relNorm Φ₀ Y₀).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hre : relNorm Φ₀ Y₀ = ENNReal.ofReal e := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨y', -, hy1, hy2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hey : e < y' := by
    rw [hre] at hy1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he0).1 hy1
  set γ := y' - e with hγd
  have hγ : 0 < γ := by linarith only [hey, hγd]
  have hy'0 : 0 < y' := by linarith only [hey, he0]
  set θ := γ / (2 * y') with hθd
  have hθ0 : 0 < θ := by positivity
  have hθy : θ * y' = γ / 2 := by rw [hθd]; field_simp
  have hθ1 : 0 < 1 - θ := by nlinarith only [hθy, hγd, he0, hy'0]
  have hev1 := (tendsto_entrySum_sub hΦ).eventually (gt_mem_nhds (mul_pos hθ0 hlam))
  have hev2 := (tendsto_entrySum_sub hY).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < lam * γ / 2))
  filter_upwards [hev1, hev2] with k h1 h2
  have hYk : relNorm Φ₀ (Y k) ≤ ENNReal.ofReal (e + γ / 2) := by
    have e' : Y k = Y₀ + (Y k - Y₀) := by abel
    have hd : entrySum (Y k - Y₀) / lam ≤ γ / 2 := by
      rw [div_le_iff₀ hlam]; linarith only [h2]
    rw [e', ENNReal.ofReal_add he0 (by positivity), ← hre]
    exact (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans
      (add_le_add le_rfl ((relNorm_le_of_coercive hlam hco _).trans (ENNReal.ofReal_le_ofReal hd)))
  have hform : ∀ f, (star f ⬝ᵥ (Φ₀ *ᵥ f)).re ≤ (1 - θ)⁻¹ * (star f ⬝ᵥ (Φ k *ᵥ f)).re := fun f =>
    (le_inv_mul_iff₀ hθ1).2 (form_le_of_near hco hθ0.le h1.le f)
  have hk := relNorm_le_of_form_le (inv_nonneg.2 hθ1.le) (by positivity) hYk hform
  refine hk.trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hy2)
  rw [← div_eq_mul_inv, div_le_iff₀ hθ1]
  nlinarith only [hθy, hγd]

/-- A strict bound on `a + c` with `a → a₀` finite and `c` eventually below any level above `c₀` holds eventually. -/
lemma add_eventually_lt {α : Type*} {l : Filter α} {a c : α → ℝ≥0∞} {a₀ c₀ y : ℝ≥0∞} (ha : Tendsto a l (𝓝 a₀))
    (ha₀ : a₀ ≠ ⊤) (hc : ∀ y', c₀ < y' → ∀ᶠ k in l, c k < y') (hy : a₀ + c₀ < y) : ∀ᶠ k in l, a k + c k < y := by
  have hcan := ENNReal.cancel_of_ne ha₀
  obtain ⟨c', hc1, hc2⟩ := exists_between ((hcan.lt_tsub_iff_left).2 hy)
  have hy' : a₀ + c' < y := (hcan.lt_tsub_iff_left).1 hc2
  have hev : ∀ᶠ k in l, a k + c' < y := ((ha.add tendsto_const_nhds).eventually (gt_mem_nhds hy'))
  filter_upwards [hev, hc c' hc1] with k h1 h2
  exact (add_le_add_right h2.le _).trans_lt h1

variable [DecidableEq σ]

/-- `⟨f, λ f⟩ = λ ∑ |fᵢ|²` (real part). -/
lemma re_dot_algebraMap (lam : ℝ) (f : σ → ℂ) :
    (star f ⬝ᵥ (algebraMap ℝ (Matrix σ σ ℂ) lam *ᵥ f)).re = lam * sqLen f := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.smul_re,
    smul_eq_mul, sqLen, dotProduct, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The energy form `ℰ_{τ,a}` is coercive for `a > 0`**: `a/(a+τ) ∑ |fᵢ|² ≤ ⟨f, ℰ f⟩`. -/
lemma energyForm_coercive {S : Matrix σ σ ℝ} (hL : (1 - cplx S).PosSemidef) {τ a : ℝ} (hτ : 0 ≤ τ) (ha : 0 < a)
    (f : σ → ℂ) : a / (a + τ) * sqLen f ≤ (star f ⬝ᵥ (energyForm S τ a *ᵥ f)).re := by
  have hb : 0 < a + τ := by linarith only [hτ, ha]
  have hE : energyForm S τ a = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) :=
    (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hb).2
  have hle : cfc (fun _ : ℝ => a / (a + τ)) (1 - cplx S) ≤ cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) := by
    refine cfc_mono (fun x hx => ?_) ((Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn _)
      ((Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn _)
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
    rw [div_le_div_iff₀ hb (by linarith only [hx0, hb])]
    nlinarith only [mul_nonneg hx0 hτ]
  have hc : cfc (fun _ : ℝ => a / (a + τ)) (1 - cplx S) = algebraMap ℝ (Matrix σ σ ℂ) (a / (a + τ)) :=
    cfc_const (R := ℝ) (a / (a + τ)) (1 - cplx S) hL.isHermitian
  rw [hc, Matrix.le_iff] at hle
  have h0 := (Complex.le_def.1 ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hle).2 f)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, re_dot_algebraMap, Complex.zero_re] at h0
  rw [hE]
  linarith only [h0]


/-- **A strict bound on `dist_τ` of (5.28) holds eventually** along convergent data, when the energy form at the
limit is coercive. -/
theorem distOpp_eventually_lt {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (𝒬 : Matrix σ σ ℂ) {Δ vS : ℂ} {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ))
    (hpos : 0 < ‖Δ‖ + τ) (hden : Δ + τ * vS ≠ 0) {vk : α → σ → ℂ} {v : σ → ℂ} (hv : Tendsto vk l (𝓝 v))
    {Xk Kk : α → Matrix σ σ ℂ} {X K : Matrix σ σ ℂ} (hX : Tendsto Xk l (𝓝 X)) (hK : Tendsto Kk l (𝓝 K)) {lam : ℝ}
    (hlam : 0 < lam) (hco : ∀ f, lam * sqLen f ≤ (star f ⬝ᵥ (energyForm S τ ‖Δ‖ *ᵥ f)).re) {y : ℝ≥0∞}
    (hy : distOpp S 𝒬 τ Δ vS v X (fun _ => vS) K < y) :
    ∀ᶠ k in l, distOpp S 𝒬 (τk k) Δ vS (vk k) (Xk k) (fun _ => vS) (Kk k) < y := by
  have hT := tendsto_transformT 𝒬 hτ hden hv
  have hT' := tendsto_transformT 𝒬 hτ hden (vk := fun _ => fun _ => vS) tendsto_const_nhds
  have hY := (tendsto_centredC S hτ hX hT).sub (tendsto_centredC S hτ hK hT')
  have hΦ := tendsto_energyForm hSB hB (a := ‖Δ‖) hτ hpos
  have hu : Tendsto (fun k => matOpNorm (Matrix.diagonal (fun x => vk k x - vS) * 𝒬)) l
      (𝓝 (matOpNorm (Matrix.diagonal (fun x => v x - vS) * 𝒬))) := by
    refine (continuous_matOpNorm.tendsto _).comp (Tendsto.mul_const _ ?_)
    exact (((continuous_id.sub continuous_const).matrix_diagonal.tendsto v).comp hv :)
  have hw : Tendsto (fun k => (τk k + ‖Δ‖) * matOpNorm (Xk k - Kk k)) l
      (𝓝 ((τ + ‖Δ‖) * matOpNorm (X - K))) :=
    (hτ.add_const _).mul ((continuous_matOpNorm.tendsto _).comp (hX.sub hK))
  have ha := (ENNReal.tendsto_ofReal hu).add (ENNReal.tendsto_ofReal hw)
  exact add_eventually_lt ha (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    (fun y' hy' => relNorm_eventually_lt hΦ hY hlam hco hy') hy

/-- **`distOpp_eventually_lt` at a nonzero spectral gap** (an upper parameter: `‖Δ‖ > 0`), where the energy form
`ℰ_{τ,|Δ|}` is coercive (`energyForm_coercive`). -/
theorem distOpp_eventually_lt_of_gap {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B))
    (hB : ‖B‖ ≤ 1) (hL : (1 - cplx S).PosSemidef) (𝒬 : Matrix σ σ ℂ) {Δ vS : ℂ} (hΔ : 0 < ‖Δ‖) {α : Type*}
    {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ)) (hτ0 : 0 ≤ τ) (hden : Δ + τ * vS ≠ 0)
    {vk : α → σ → ℂ} {v : σ → ℂ} (hv : Tendsto vk l (𝓝 v)) {Xk Kk : α → Matrix σ σ ℂ} {X K : Matrix σ σ ℂ}
    (hX : Tendsto Xk l (𝓝 X)) (hK : Tendsto Kk l (𝓝 K)) {y : ℝ≥0∞}
    (hy : distOpp S 𝒬 τ Δ vS v X (fun _ => vS) K < y) :
    ∀ᶠ k in l, distOpp S 𝒬 (τk k) Δ vS (vk k) (Xk k) (fun _ => vS) (Kk k) < y :=
  distOpp_eventually_lt hSB hB 𝒬 hτ (by linarith only [hΔ, hτ0]) hden hv hX hK
    (div_pos hΔ (by linarith only [hΔ, hτ0])) (energyForm_coercive hL hτ0 hΔ) hy

end QD.Propagation
