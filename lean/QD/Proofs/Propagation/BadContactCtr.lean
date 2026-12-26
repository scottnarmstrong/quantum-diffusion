module

public import QD.Proofs.Propagation.BadContactUsc

/-!
# Proposition 11.1: upper semicontinuity of the relative norm at a form singular on the constants

proof of Proposition 11.1 (every inequality that could cause an exit is strict; continuity carries the state past a
contact time), at a real parameter. There the forms of `distFromWalk` and `relError` vanish on the constants, and so do the
matrices measured in them (the Ward identity). Write `ctr f = f - (mean f) 𝟙` and say that `D` *fixes* the constants
(`Fixes D`) when `⟨f, D w⟩ = ⟨ctr f, D ctr w⟩`; this holds when `D 𝟙 = Dᵀ 𝟙 = 0` (`fixes_of`). A nonnegative form whose
null vectors are constant is coercive on the centred parts (`exists_coercive_ctr`, by compactness), and the argument of
`relNorm_eventually_lt` goes through with `sqLen (ctr f)` in place of `sqLen f` (`relNorm_eventually_lt_ctr`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ENNReal

namespace QD.Propagation

open QD.Lib.RelNormForms

variable {σ : Type*} [Fintype σ]

/-- The part of `f` orthogonal to the constants, `f - (mean f) 𝟙`. -/
noncomputable def ctr (f : σ → ℂ) : σ → ℂ :=
  f - ((Fintype.card σ : ℂ)⁻¹ * ∑ j, f j) • (1 : σ → ℂ)

/-- `D` sees only the parts orthogonal to the constants. -/
def Fixes (D : Matrix σ σ ℂ) : Prop :=
  ∀ f w : σ → ℂ, star f ⬝ᵥ (D *ᵥ w) = star (ctr f) ⬝ᵥ (D *ᵥ ctr w)

lemma fixes_of {D : Matrix σ σ ℂ} (h1 : D *ᵥ (1 : σ → ℂ) = 0) (h2 : Dᵀ *ᵥ (1 : σ → ℂ) = 0) : Fixes D := by
  intro f w
  have hw : D *ᵥ ctr w = D *ᵥ w := by
    rw [ctr, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, sub_zero]
  have h3 : star (1 : σ → ℂ) ⬝ᵥ (D *ᵥ w) = 0 := by
    rw [star_one, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2, zero_dotProduct]
  rw [hw, ctr, star_sub, star_smul, sub_dotProduct, smul_dotProduct, h3, smul_zero, sub_zero]

lemma Fixes.sub {D D' : Matrix σ σ ℂ} (h : Fixes D) (h' : Fixes D') : Fixes (D - D') := fun f w => by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, h f w, h' f w]

lemma sum_ctr (f : σ → ℂ) : ∑ i, ctr f i = 0 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp
  · have hc : (Fintype.card σ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [ctr, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]

lemma sqLen_smul (c : ℂ) (u : σ → ℂ) : sqLen (c • u) = ‖c‖ ^ 2 * sqLen u := by
  simp only [sqLen, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma re_form_smul (Φ : Matrix σ σ ℂ) (c : ℂ) (u : σ → ℂ) :
    (star (c • u) ⬝ᵥ (Φ *ᵥ (c • u))).re = ‖c‖ ^ 2 * (star u ⬝ᵥ (Φ *ᵥ u)).re := by
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
  have e : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [e, Complex.re_ofReal_mul]

lemma continuous_sqLen : Continuous (sqLen (σ := σ)) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

/-- The normalized centred part `ctr f / |ctr f|` has length one and sum zero, and the form scales. -/
lemma ctr_normalize {Φ : Matrix σ σ ℂ} (hfix : Fixes Φ) (f : σ → ℂ) (hf : sqLen (ctr f) ≠ 0) :
    let u := (((√(sqLen (ctr f)))⁻¹ : ℝ) : ℂ) • ctr f
    (sqLen u = 1 ∧ ∑ i, u i = 0) ∧
      (star f ⬝ᵥ (Φ *ᵥ f)).re = sqLen (ctr f) * (star u ⬝ᵥ (Φ *ᵥ u)).re := by
  intro u
  have hs := sqLen_nonneg (ctr f)
  have hr : 0 < √(sqLen (ctr f)) := Real.sqrt_pos.2 (lt_of_le_of_ne hs (Ne.symm hf))
  have hn : ‖(((√(sqLen (ctr f)))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (sqLen (ctr f))⁻¹ := by
    rw [Complex.norm_real, norm_inv, Real.norm_of_nonneg hr.le, inv_pow, Real.sq_sqrt hs]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [sqLen_smul, hn, inv_mul_cancel₀ hf]
  · simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_ctr, mul_zero]
  · rw [re_form_smul, hn, ← mul_assoc, mul_inv_cancel₀ hf, one_mul, hfix f f]

/-- The unit centred vectors form a compact set. -/
lemma isCompact_unitCtr : IsCompact ({u : σ → ℂ | sqLen u = 1} ∩ {u | ∑ i, u i = 0}) := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq continuous_sqLen continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : σ → ℂ)) (r := 1)).subset fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have := norm_le_sqrt_sqLen u i
  rwa [hu.1, Real.sqrt_one] at this

/-- A unit centred vector is not constant. -/
lemma not_const_of_unitCtr {u : σ → ℂ} (h1 : sqLen u = 1) (h2 : ∑ i, u i = 0) (z : ℂ) : u ≠ z • (1 : σ → ℂ) := by
  intro hz
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp [sqLen] at h1
  · have hz0 : z = 0 := by
      rw [hz] at h2
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    rw [hz, hz0, zero_smul] at h1
    simp [sqLen] at h1

/-- **Coercivity on the centred parts**: a nonnegative form fixing the constants whose null vectors are constant satisfies
`λ |ctr f|² ≤ ⟨f, Φ f⟩` for some `λ > 0`. -/
theorem exists_coercive_ctr {Φ : Matrix σ σ ℂ} (hfix : Fixes Φ) (hnn : ∀ u, 0 ≤ (star u ⬝ᵥ (Φ *ᵥ u)).re)
    (hker : ∀ u, (star u ⬝ᵥ (Φ *ᵥ u)).re = 0 → ∃ z : ℂ, u = z • (1 : σ → ℂ)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re := by
  have hqc : Continuous fun u : σ → ℂ => (star u ⬝ᵥ (Φ *ᵥ u)).re := by fun_prop
  by_cases hne : ({u : σ → ℂ | sqLen u = 1} ∩ {u | ∑ i, u i = 0}).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := isCompact_unitCtr.exists_isMinOn hne hqc.continuousOn
    have hpos : 0 < (star u₀ ⬝ᵥ (Φ *ᵥ u₀)).re := by
      refine lt_of_le_of_ne (hnn u₀) fun h => ?_
      obtain ⟨z, hz⟩ := hker u₀ h.symm
      exact not_const_of_unitCtr hu₀.1 hu₀.2 z hz
    refine ⟨_, hpos, fun f => ?_⟩
    by_cases hf : sqLen (ctr f) = 0
    · rw [hf, mul_zero]
      exact hnn f
    · obtain ⟨hmem, he⟩ := ctr_normalize hfix f hf
      have hle := isMinOn_iff.1 hmin _ hmem
      rw [he, mul_comm]
      exact mul_le_mul_of_nonneg_left hle (sqLen_nonneg _)
  · refine ⟨1, one_pos, fun f => ?_⟩
    by_cases hf : sqLen (ctr f) = 0
    · rw [hf, mul_zero]
      exact hnn f
    · exact absurd ⟨_, (ctr_normalize hfix f hf).1⟩ hne

/-- At a form coercive on the centred parts, the relative norm of a matrix fixing the constants is bounded by its entrywise
size. -/
lemma relNorm_le_of_coercive_ctr {Φ₀ D : Matrix σ σ ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hco : ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) (hD : Fixes D) :
    relNorm Φ₀ D ≤ ENNReal.ofReal (entrySum D / lam) := by
  have hs : ∀ f, √lam * √(sqLen (ctr f)) ≤ formLen Φ₀ f := fun f => by
    rw [← Real.sqrt_mul hlam.le]
    exact Real.sqrt_le_sqrt (hco f)
  have hl : 0 < √lam := Real.sqrt_pos.2 hlam
  refine relNorm_le_of_norm_form_le (div_nonneg (entrySum_nonneg D) hlam.le) fun f w => ?_
  have hf : √(sqLen (ctr f)) ≤ formLen Φ₀ f / √lam := by rw [le_div_iff₀ hl, mul_comm]; exact hs f
  have hw : √(sqLen (ctr w)) ≤ formLen Φ₀ w / √lam := by rw [le_div_iff₀ hl, mul_comm]; exact hs w
  have hfw : √(sqLen (ctr f)) * √(sqLen (ctr w)) ≤ formLen Φ₀ f / √lam * (formLen Φ₀ w / √lam) :=
    mul_le_mul hf hw (Real.sqrt_nonneg _) (div_nonneg (formLen_nonneg _ _) hl.le)
  have hll : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
  calc ‖star f ⬝ᵥ (D *ᵥ w)‖ = ‖star (ctr f) ⬝ᵥ (D *ᵥ ctr w)‖ := by rw [hD f w]
    _ ≤ entrySum D * √(sqLen (ctr f)) * √(sqLen (ctr w)) := norm_pairing_le D _ _
    _ = entrySum D * (√(sqLen (ctr f)) * √(sqLen (ctr w))) := by ring
    _ ≤ entrySum D * (formLen Φ₀ f / √lam * (formLen Φ₀ w / √lam)) :=
        mul_le_mul_of_nonneg_left hfw (entrySum_nonneg D)
    _ = entrySum D / (√lam * √lam) * formLen Φ₀ f * formLen Φ₀ w := by field_simp
    _ = entrySum D / lam * formLen Φ₀ f * formLen Φ₀ w := by rw [hll]

/-- Near a form coercive on the centred parts, both fixing the constants: `(1 - θ) ⟨f, Φ₀ f⟩ ≤ ⟨f, Φ f⟩`. -/
lemma form_le_of_near_ctr {Φ Φ₀ : Matrix σ σ ℂ} {lam θ : ℝ}
    (hco : ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) (hθ : 0 ≤ θ) (hD : entrySum (Φ - Φ₀) ≤ θ * lam)
    (hΦ : Fixes Φ) (hΦ₀ : Fixes Φ₀) (f : σ → ℂ) :
    (1 - θ) * (star f ⬝ᵥ (Φ₀ *ᵥ f)).re ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re := by
  have e : (star f ⬝ᵥ (Φ *ᵥ f)).re =
      (star f ⬝ᵥ (Φ₀ *ᵥ f)).re + (star (ctr f) ⬝ᵥ ((Φ - Φ₀) *ᵥ ctr f)).re := by
    rw [← (hΦ.sub hΦ₀) f f, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring
  have h1 : -(star (ctr f) ⬝ᵥ ((Φ - Φ₀) *ᵥ ctr f)).re ≤
      entrySum (Φ - Φ₀) * √(sqLen (ctr f)) * √(sqLen (ctr f)) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_pairing_le _ _ _))
  have h2 : √(sqLen (ctr f)) * √(sqLen (ctr f)) = sqLen (ctr f) := Real.mul_self_sqrt (sqLen_nonneg _)
  have h3 : entrySum (Φ - Φ₀) * sqLen (ctr f) ≤ θ * lam * sqLen (ctr f) :=
    mul_le_mul_of_nonneg_right hD (sqLen_nonneg _)
  have h4 : θ * (lam * sqLen (ctr f)) ≤ θ * (star f ⬝ᵥ (Φ₀ *ᵥ f)).re := mul_le_mul_of_nonneg_left (hco f) hθ
  rw [mul_assoc, h2] at h1
  rw [e]
  linarith only [h1, h3, h4]

/-- **Upper semicontinuity of the relative norm at a form coercive on the centred parts**, along any filter, for forms and
matrices fixing the constants. -/
theorem relNorm_eventually_lt_ctr {α : Type*} {l : Filter α} {Φ Y : α → Matrix σ σ ℂ} {Φ₀ Y₀ : Matrix σ σ ℂ}
    (hΦ : Tendsto Φ l (𝓝 Φ₀)) (hY : Tendsto Y l (𝓝 Y₀)) {lam : ℝ} (hlam : 0 < lam)
    (hco : ∀ f, lam * sqLen (ctr f) ≤ (star f ⬝ᵥ (Φ₀ *ᵥ f)).re) (hfΦ : ∀ᶠ k in l, Fixes (Φ k)) (hfΦ₀ : Fixes Φ₀)
    (hfY : ∀ᶠ k in l, Fixes (Y k)) (hfY₀ : Fixes Y₀) {y : ℝ≥0∞} (hy : relNorm Φ₀ Y₀ < y) :
    ∀ᶠ k in l, relNorm (Φ k) (Y k) < y := by
  have hr := relNorm_le_of_coercive_ctr hlam hco hfY₀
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
  filter_upwards [hev1, hev2, hfΦ, hfY] with k h1 h2 h3 h4
  have hYk : relNorm Φ₀ (Y k) ≤ ENNReal.ofReal (e + γ / 2) := by
    have e' : Y k = Y₀ + (Y k - Y₀) := by abel
    have hd : entrySum (Y k - Y₀) / lam ≤ γ / 2 := by
      rw [div_le_iff₀ hlam]; linarith only [h2]
    rw [e', ENNReal.ofReal_add he0 (by positivity), ← hre]
    exact (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans
      (add_le_add le_rfl ((relNorm_le_of_coercive_ctr hlam hco (h4.sub hfY₀)).trans (ENNReal.ofReal_le_ofReal hd)))
  have hform : ∀ f, (star f ⬝ᵥ (Φ₀ *ᵥ f)).re ≤ (1 - θ)⁻¹ * (star f ⬝ᵥ (Φ k *ᵥ f)).re := fun f =>
    (le_inv_mul_iff₀ hθ1).2 (form_le_of_near_ctr hco hθ0.le h1.le h3 hfΦ₀ f)
  have hk := relNorm_le_of_form_le (inv_nonneg.2 hθ1.le) (by positivity) hYk hform
  refine hk.trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hy2)
  rw [← div_eq_mul_inv, div_le_iff₀ hθ1]
  nlinarith only [hθy, hγd]

end QD.Propagation
