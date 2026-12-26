module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Proposition 16.1: minimizing a coercive quadratic form over an affine family (proof of Proposition 16.1)

Let `β` be a nonnegative symmetric bilinear form on `X × H`, `H` complete, with `c‖h‖² ≤ β((0, h), (0, h)) ≤ K‖h‖²`. For fixed
`ξ ∈ X` the function `h ↦ β((ξ, h), (ξ, h))` attains its infimum ("By coercivity the unique minimizer"): a minimizing sequence is
Cauchy by the parallelogram law, and its limit is a minimizer. The minimizers are exactly the critical points. This is used for the
minimum (16.3) and for the homogenized energy (1.3).
-/

@[expose] public section

open Filter Topology

namespace QD.PHomog

variable {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {β : LinearMap.BilinForm ℝ (X × H)}

/-- The hypotheses: `β` symmetric and nonnegative, coercive and bounded in the second variable. -/
structure QuadSetting (β : LinearMap.BilinForm ℝ (X × H)) (c K : ℝ) : Prop where
  symm : ∀ x y, β x y = β y x
  nonneg : ∀ x, 0 ≤ β x x
  pos : 0 < c
  coer : ∀ h : H, c * ‖h‖ ^ 2 ≤ β (0, h) (0, h)
  bdd : ∀ h : H, β (0, h) (0, h) ≤ K * ‖h‖ ^ 2

variable {c K : ℝ} (hq : QuadSetting β c K)
include hq

lemma QuadSetting.add_self (x y : X × H) : β (x + y) (x + y) = β x x + 2 * β x y + β y y := by
  simp only [map_add, LinearMap.add_apply, hq.symm y x]
  ring

lemma QuadSetting.add_smul_self (x y : X × H) (t : ℝ) :
    β (x + t • y) (x + t • y) = β y y * (t * t) + 2 * β x y * t + β x x := by
  rw [hq.add_self]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cauchy–Schwarz inequality for `β`. -/
lemma QuadSetting.sq_le (x y : X × H) : β x y ^ 2 ≤ β x x * β y y := by
  have h := discrim_le_zero fun t => (hq.nonneg (x + t • y)).trans_eq (hq.add_smul_self x y t)
  rw [discrim] at h
  nlinarith

lemma QuadSetting.le_sqrt (x y : X × H) : β x y ≤ √(β x x * β y y) :=
  Real.le_sqrt_of_sq_le (hq.sq_le x y)

omit hq [Module ℝ X] [NormedSpace ℝ H] in
private lemma diff_eq (ξ : X) (h h' : H) : ((ξ, h) : X × H) - (ξ, h') = (0, h - h') := by
  ext1
  · exact sub_self ξ
  · rfl

omit hq in
private lemma sum_eq (ξ : X) (h h' : H) : ((ξ, h) : X × H) + (ξ, h') = (2 : ℝ) • ((ξ, (1 / 2 : ℝ) • (h + h')) : X × H) := by
  ext1
  · change ξ + ξ = (2 : ℝ) • ξ
    rw [two_smul]
  · change h + h' = (2 : ℝ) • ((1 / 2 : ℝ) • (h + h'))
    rw [smul_smul]
    norm_num

omit hq in
private lemma add_smul_eq (ξ : X) (h k : H) (t : ℝ) : ((ξ, h) : X × H) + t • ((0, k) : X × H) = (ξ, h + t • k) := by
  ext1
  · change ξ + t • (0 : X) = ξ
    rw [smul_zero, add_zero]
  · rfl

/-- **The minimum is attained.** -/
theorem QuadSetting.exists_min [CompleteSpace H] (ξ : X) : ∃ h : H, ∀ h' : H, β (ξ, h) (ξ, h) ≤ β (ξ, h') (ξ, h') := by
  set Q : H → ℝ := fun h => β (ξ, h) (ξ, h) with hQ
  set m := ⨅ h, Q h with hm
  have hb : BddBelow (Set.range Q) := ⟨0, by rintro _ ⟨h, rfl⟩; exact hq.nonneg _⟩
  have hmle : ∀ h, m ≤ Q h := fun h => ciInf_le hb h
  have hex : ∀ n : ℕ, ∃ h, Q h < m + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose hs hhs using hex
  -- the parallelogram law
  have hpar : ∀ n k, β (0, hs n - hs k) (0, hs n - hs k) ≤ 2 / ((n : ℝ) + 1) + 2 / ((k : ℝ) + 1) := by
    intro n k
    have e1 := hq.add_self ((ξ, hs n) : X × H) (ξ, hs k)
    have e2 := hq.add_self ((ξ, hs n) : X × H) (-(ξ, hs k))
    rw [← sub_eq_add_neg, diff_eq] at e2
    rw [sum_eq] at e1
    simp only [map_neg, LinearMap.neg_apply, neg_neg, map_smul, LinearMap.smul_apply, smul_eq_mul] at e1 e2
    have h1 := hmle ((1 / 2 : ℝ) • (hs n + hs k))
    have h2 := hhs n
    have h3 := hhs k
    simp only [hQ] at h1 h2 h3
    rw [e2]
    have : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    have : (2 : ℝ) / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    linarith
  have hcs : CauchySeq hs := by
    refine cauchySeq_of_le_tendsto_0 (fun K => √((4 / c) / ((K : ℝ) + 1))) (fun n k K hn hk => ?_) ?_
    · refine Real.le_sqrt_of_sq_le ?_
      have h1 := hq.coer (hs n - hs k)
      have h2 := hpar n k
      have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hn' : 2 / ((n : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_two hK (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hk' : 2 / ((k : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_two hK (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hS : c * dist (hs n) (hs k) ^ 2 ≤ 2 / ((K : ℝ) + 1) + 2 / ((K : ℝ) + 1) := by
        rw [dist_eq_norm]
        exact h1.trans (h2.trans (add_le_add hn' hk'))
      rw [div_div, le_div_iff₀ (mul_pos hq.pos hK)]
      calc dist (hs n) (hs k) ^ 2 * (c * ((K : ℝ) + 1)) = c * dist (hs n) (hs k) ^ 2 * ((K : ℝ) + 1) := by ring
        _ ≤ (2 / ((K : ℝ) + 1) + 2 / ((K : ℝ) + 1)) * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_right hS hK.le
        _ = 4 := by field_simp; ring
    · have h := ((tendsto_const_div_atTop_nhds_zero_nat (4 / c)).comp (tendsto_add_atTop_nat 1))
      have h' := (Real.continuous_sqrt.tendsto 0).comp h
      rw [Real.sqrt_zero] at h'
      refine h'.congr fun K => ?_
      simp
  obtain ⟨hl, hlim⟩ := cauchySeq_tendsto_of_complete hcs
  have he : Tendsto (fun n => ‖hl - hs n‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
    exact this.congr fun n => norm_sub_rev _ _
  have hQl : Q hl ≤ m := by
    set e := fun n => ‖hl - hs n‖ with he_def
    have hr : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1) + 2 * √((m + 1) * (K * e n ^ 2)) + K * e n ^ 2) atTop
        (𝓝 (m + 0 + 2 * √((m + 1) * (K * 0 ^ 2)) + K * 0 ^ 2)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).add (tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul (tendsto_const_nhds.mul (he.pow 2)))))).add
        (tendsto_const_nhds.mul (he.pow 2))
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.sqrt_zero] at hr
    refine ge_of_tendsto' hr fun n => ?_
    have hsplit : ((ξ, hl) : X × H) = (ξ, hs n) + (0, hl - hs n) := by
      ext1
      · exact (add_zero ξ).symm
      · exact (add_sub_cancel (hs n) hl).symm
    have hd := hq.bdd (hl - hs n)
    have hQn := hhs n
    have hcs' := hq.le_sqrt ((ξ, hs n) : X × H) (0, hl - hs n)
    have hm1 : m + 1 / ((n : ℝ) + 1) ≤ m + 1 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    have hsq : √(β ((ξ, hs n) : X × H) (ξ, hs n) * β ((0, hl - hs n) : X × H) (0, hl - hs n)) ≤
        √((m + 1) * (K * e n ^ 2)) := by
      refine Real.sqrt_le_sqrt (mul_le_mul (hQn.le.trans hm1) hd (hq.nonneg _) ?_)
      linarith [hmle (hs n), hq.nonneg ((ξ, hs n) : X × H)]
    simp only [hQ]
    rw [hsplit, hq.add_self]
    simp only [hQ] at hQn
    linarith
  exact ⟨hl, fun h' => hQl.trans (hmle h')⟩

/-- A minimizer has vanishing first variation. -/
lemma QuadSetting.crit {ξ : X} {h : H} (hm : ∀ h' : H, β (ξ, h) (ξ, h) ≤ β (ξ, h') (ξ, h')) (k : H) :
    β (ξ, h) (0, k) = 0 := by
  have hd := discrim_le_zero (a := β ((0, k) : X × H) (0, k)) (b := 2 * β ((ξ, h) : X × H) (0, k)) (c := 0)
    fun t => by
      have h1 := hm (h + t • k)
      rw [← add_smul_eq, hq.add_smul_self] at h1
      linarith
  rw [discrim] at hd
  nlinarith [sq_nonneg (β ((ξ, h) : X × H) (0, k))]

/-- A critical point is a minimizer. -/
lemma QuadSetting.min_of_crit {ξ : X} {h : H} (hc : ∀ k : H, β (ξ, h) (0, k) = 0) (h' : H) :
    β (ξ, h) (ξ, h) ≤ β (ξ, h') (ξ, h') := by
  have e : ((ξ, h') : X × H) = (ξ, h) + (1 : ℝ) • ((0, h' - h) : X × H) := by
    rw [add_smul_eq, one_smul, add_sub_cancel]
  rw [e, hq.add_smul_self, hc]
  nlinarith [hq.nonneg ((0, h' - h) : X × H)]

end QD.PHomog
