module

public import QD.Proofs.M5Block.Tail
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The norm of the Gaussian block is bounded with probability at least `1/2` (for Lemma 9.8)

Paper : "each unit quadratic form has variance at most `C/M`. A `1/4`-net of the complex unit sphere of this
subspace has at most `9^{2M}` points by volume comparison and bounds the norm by twice the maximum […] on the net. The
probability of exceeding `b` is therefore at most `2·9^{2M}e^{-cMb²}`." We use the bilinear forms `w^* H u` on pairs of net points.
-/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Volume comparison: a `1/4`-separated finite subset of the unit ball of `ℂⁿ` has at most `9^{2n}` points. -/
lemma card_le_of_separated (F : Finset (EuclideanSpace ℂ n)) (hF : ∀ x ∈ F, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 / 4 < dist x y) : F.card ≤ 9 ^ (2 * Fintype.card n) := by
  by_cases h1 : F.card ≤ 1
  · exact h1.trans (Nat.one_le_pow _ _ (by norm_num))
  push Not at h1
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.1 h1
  have : Nontrivial (EuclideanSpace ℂ n) := ⟨⟨x₀, y₀, hxy₀⟩⟩
  let _ : MeasurableSpace (EuclideanSpace ℂ n) := borel _
  have : BorelSpace (EuclideanSpace ℂ n) := ⟨rfl⟩
  set μ : Measure (EuclideanSpace ℂ n) := Measure.addHaar
  set d := Module.finrank ℝ (EuclideanSpace ℂ n) with hd'
  have hd : d = 2 * Fintype.card n := by rw [hd', finrank_real_of_complex, finrank_euclideanSpace]
  have hdisj : (F : Set (EuclideanSpace ℂ n)).PairwiseDisjoint fun x => ball x (1 / 8) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ F, ball x (1 / 8 : ℝ)) ⊆ ball (0 : EuclideanSpace ℂ n) (9 / 8) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hF x hx]
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj fun x _ => measurableSet_ball] at hmeas
  simp only [Measure.addHaar_ball μ _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
    Measure.addHaar_ball μ _ (by norm_num : (0 : ℝ) ≤ 9 / 8), Finset.sum_const, nsmul_eq_mul] at hmeas
  have hc0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hct : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hmeas
  have h2 := (ENNReal.mul_le_mul_iff_left hc0 hct).1 hmeas
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : ((F.card : ℝ)) ≤ 9 ^ d := by
    have hp : (0 : ℝ) < (1 / 8) ^ d := by positivity
    have : (9 / 8 : ℝ) ^ d = 9 ^ d * (1 / 8) ^ d := by rw [← mul_pow]; norm_num
    rw [this] at h3
    exact le_of_mul_le_mul_right h3 hp
  rw [← hd]
  exact_mod_cast h4

omit [DecidableEq n] in
/-- A `1/4`-net of the unit sphere of `ℂⁿ` with at most `9^{2n}` points. -/
lemma exists_net : ∃ N : Finset (n → ℂ), (∀ u ∈ N, nv u ≤ 1) ∧ N.card ≤ 9 ^ (2 * Fintype.card n) ∧
    ∀ x : n → ℂ, nv x = 1 → ∃ u ∈ N, nv (x - u) ≤ 1 / 4 := by
  set A : Set (EuclideanSpace ℂ n) := sphere 0 1
  set K := 9 ^ (2 * Fintype.card n)
  have hsep : ∀ {x y : EuclideanSpace ℂ n}, (((1 / 4 : ℝ≥0)) : ℝ≥0∞) < edist x y → 1 / 4 < dist x y := by
    intro x y h
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at h
    have : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [this] at h
    exact h.1
  have hbound : ∀ C ⊆ A, IsSeparated (((1 / 4 : ℝ≥0)) : ℝ≥0∞) C → C.encard ≤ K := by
    intro C hCA hC
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htC, htcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
    have hcard : htfin.toFinset.card = K + 1 := by
      have := htfin.encard_eq_coe_toFinset_card
      rw [htcard] at this
      exact_mod_cast this.symm
    have := card_le_of_separated htfin.toFinset (fun x hx => by
        have := hCA (htC ((Set.Finite.mem_toFinset htfin).1 hx))
        rw [mem_sphere_zero_iff_norm] at this
        exact this.le)
      (fun x hx y hy hxy => hsep (hC (htC ((Set.Finite.mem_toFinset htfin).1 hx))
        (htC ((Set.Finite.mem_toFinset htfin).1 hy)) hxy))
    omega
  have hpack : packingNumber (1 / 4) A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top K) ?_
    unfold packingNumber
    exact iSup_le fun C => iSup_le fun hC => iSup_le fun hs => hbound C hC hs
  set N0 := maximalSeparatedSet (1 / 4) A
  have hN0enc : N0.encard ≤ K := by
    rw [encard_maximalSeparatedSet hpack]
    unfold packingNumber
    exact iSup_le fun C => iSup_le fun hC => iSup_le fun hs => hbound C hC hs
  have hN0fin : N0.Finite := Set.finite_of_encard_le_coe hN0enc
  have hcov := isCover_maximalSeparatedSet hpack
  refine ⟨hN0fin.toFinset.image WithLp.ofLp, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
    have := maximalSeparatedSet_subset ((Set.Finite.mem_toFinset hN0fin).1 hy)
    rw [mem_sphere_zero_iff_norm] at this
    unfold nv
    rw [WithLp.toLp_ofLp, this]
  · refine Finset.card_image_le.trans ?_
    have := hN0fin.encard_eq_coe_toFinset_card
    rw [this] at hN0enc
    exact_mod_cast hN0enc
  · intro x hx
    have hxA : WithLp.toLp 2 x ∈ A := by
      rw [mem_sphere_zero_iff_norm]
      exact hx
    obtain ⟨y, hy, hxy⟩ := hcov hxA
    refine ⟨y.ofLp, Finset.mem_image.2 ⟨y, (Set.Finite.mem_toFinset hN0fin).2 hy, rfl⟩, ?_⟩
    have hxy' : edist (WithLp.toLp 2 x) y ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hxy'
    have h14 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [h14, dist_eq_norm] at hxy'
    unfold nv
    rw [WithLp.toLp_sub, WithLp.toLp_ofLp]
    exact hxy'

lemma nv_mulVec_le_norm (H : Matrix n n ℂ) (x : n → ℂ) : nv (H *ᵥ x) ≤ ‖H‖ * nv x :=
  Matrix.l2_opNorm_mulVec H (WithLp.toLp 2 x)

omit [DecidableEq n] in
lemma eq_zero_of_nv {x : n → ℂ} (h : nv x = 0) : x = 0 := by
  unfold nv at h
  rw [norm_eq_zero] at h
  have := congrArg WithLp.ofLp h
  simpa using this

/-- The net bounds the operator norm by twice the maximum of the bilinear forms on it. -/
lemma nv_mulVec_le_of_net {N : Finset (n → ℂ)} (hN1 : ∀ u ∈ N, nv u ≤ 1)
    (hcov : ∀ x : n → ℂ, nv x = 1 → ∃ u ∈ N, nv (x - u) ≤ 1 / 4) {H : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ N, ∀ w ∈ N, ‖star w ⬝ᵥ (H *ᵥ u)‖ ≤ t) (x : n → ℂ) : nv (H *ᵥ x) ≤ 2 * t * nv x := by
  have hunit : ∀ y x : n → ℂ, nv y = 1 → nv x = 1 → ‖star y ⬝ᵥ (H *ᵥ x)‖ ≤ t + ‖H‖ / 2 := by
    intro y x hy hx
    obtain ⟨u, hu, hxu⟩ := hcov x hx
    obtain ⟨w, hw, hyw⟩ := hcov y hy
    have e : star y ⬝ᵥ (H *ᵥ x) = star w ⬝ᵥ (H *ᵥ u) + star (y - w) ⬝ᵥ (H *ᵥ x) + star w ⬝ᵥ (H *ᵥ (x - u)) := by
      rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
      ring
    rw [e]
    have a1 := h u hu w hw
    have a2 := QD.Lib.dot_le H (y - w) x
    have a3 := QD.Lib.dot_le H w (x - u)
    have hH := norm_nonneg H
    have b2 : ‖H‖ * nv (y - w) * nv x ≤ ‖H‖ / 4 := by
      rw [hx, mul_one]
      nlinarith
    have b3 : ‖H‖ * nv w * nv (x - u) ≤ ‖H‖ / 4 := by
      have := hN1 w hw
      have h0 := nv_nonneg w
      have h1 := nv_nonneg (x - u)
      nlinarith [mul_le_mul this hxu h1 zero_le_one]
    calc ‖star w ⬝ᵥ (H *ᵥ u) + star (y - w) ⬝ᵥ (H *ᵥ x) + star w ⬝ᵥ (H *ᵥ (x - u))‖
        ≤ ‖star w ⬝ᵥ (H *ᵥ u)‖ + ‖star (y - w) ⬝ᵥ (H *ᵥ x)‖ + ‖star w ⬝ᵥ (H *ᵥ (x - u))‖ :=
          norm_add₃_le
      _ ≤ t + ‖H‖ / 2 := by linarith
  have hall : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (H *ᵥ w)‖ ≤ (t + ‖H‖ / 2) * nv f * nv w := by
    intro f w
    have hC : 0 ≤ t + ‖H‖ / 2 := by positivity
    rcases (nv_nonneg f).eq_or_lt with hf | hf
    · rw [eq_zero_of_nv hf.symm]
      simp only [star_zero, zero_dotProduct, norm_zero]
      exact mul_nonneg (mul_nonneg hC (nv_nonneg _)) (nv_nonneg _)
    rcases (nv_nonneg w).eq_or_lt with hw | hw
    · rw [eq_zero_of_nv hw.symm]
      simp only [Matrix.mulVec_zero, dotProduct_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC (nv_nonneg _)) (nv_nonneg _)
    set f' := ((nv f)⁻¹ : ℂ) • f
    set w' := ((nv w)⁻¹ : ℂ) • w
    have hf' : nv f' = 1 := by
      rw [nv_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf, inv_mul_cancel₀ hf.ne']
    have hw' : nv w' = 1 := by
      rw [nv_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, inv_mul_cancel₀ hw.ne']
    have hff : f = ((nv f : ℝ) : ℂ) • f' := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hf.ne'), one_smul]
    have hww : w = ((nv w : ℝ) : ℂ) • w' := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hw.ne'), one_smul]
    have e : star f ⬝ᵥ (H *ᵥ w) = ((nv f * nv w : ℝ) : ℂ) * (star f' ⬝ᵥ (H *ᵥ w')) := by
      conv_lhs => rw [hff, hww]
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hf hw)]
    have := hunit f' w' hf' hw'
    calc nv f * nv w * ‖star f' ⬝ᵥ (H *ᵥ w')‖ ≤ nv f * nv w * (t + ‖H‖ / 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (t + ‖H‖ / 2) * nv f * nv w := by ring
  have hnorm := QD.Lib.norm_le_of_dot (by positivity) hall
  have h2 : ‖H‖ ≤ 2 * t := by linarith
  exact (nv_mulVec_le_norm H x).trans (mul_le_mul_of_nonneg_right h2 (nv_nonneg x))

/-- The bound for the operator norm used in Step 1. -/
noncomputable def opB (K : ℝ) : ℝ := 2 * √(208 * K)

/-- With probability at least `1/2`, `‖H v‖ ≤ b ‖v‖` for all `v`. -/
lemma noise_bad_le {K : ℝ} (hK : 0 < K) (hM : 3 ≤ Fintype.card n) {s : ℝ} (hs : s ≠ 0)
    (hsK : s ^ 2 ≤ K / Fintype.card n) :
    noise n {g | ∃ x, opB K * nv x < nv (gue s g *ᵥ x)} ≤ 1 / 2 := by
  obtain ⟨N, hN1, hNc, hcov⟩ := exists_net (n := n)
  set t := √(208 * K)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsub : {g | ∃ x, opB K * nv x < nv (gue s g *ᵥ x)} ⊆
      ⋃ u ∈ N, ⋃ w ∈ N, {g : n × n → ℝ | t ≤ ‖star w ⬝ᵥ (gue s g *ᵥ u)‖} := by
    intro g hg
    obtain ⟨x, hx⟩ := hg
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have := nv_mulVec_le_of_net hN1 hcov ht (fun u hu w hw => (hcon u hu w hw).le) x
    unfold opB at hx
    linarith
  have hM0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast (by omega : 0 < Fintype.card n)
  have hs2 : 0 < s ^ 2 := by positivity
  set c := 4 * Real.exp (-(t ^ 2) / (16 * s ^ 2))
  have hc : 0 ≤ c := by positivity
  have hstep : noise n {g | ∃ x, opB K * nv x < nv (gue s g *ᵥ x)} ≤ (N.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal c := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun u _ => measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw =>
      tail_form hs (hN1 u hu) (hN1 w hw) ht).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
  refine hstep.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  set M := Fintype.card n
  have ht2 : t ^ 2 = 208 * K := Real.sq_sqrt (by positivity)
  have hKs : (M : ℝ) ≤ K / s ^ 2 := by
    rw [le_div_iff₀ hs2]
    rw [le_div_iff₀ hM0] at hsK
    linarith
  have hexp : Real.exp (-(t ^ 2) / (16 * s ^ 2)) ≤ Real.exp (-13 * M) := by
    refine Real.exp_le_exp.2 ?_
    rw [ht2, show -(208 * K) / (16 * s ^ 2) = -13 * (K / s ^ 2) by field_simp; ring]
    linarith
  have hcard : ((N.card : ℝ)) ^ 2 ≤ 6561 ^ M := by
    have : (N.card : ℝ) ≤ 9 ^ (2 * M) := by exact_mod_cast hNc
    calc (N.card : ℝ) ^ 2 ≤ ((9 : ℝ) ^ (2 * M)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = 6561 ^ M := by rw [← pow_mul, show 2 * M * 2 = 4 * M by ring, pow_mul]; norm_num
  have he1 : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have h12 : (6561 : ℝ) ≤ Real.exp 12 := by
    have : Real.exp 12 = Real.exp (1 / 2) ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (6561 : ℝ) ≤ 1.5 ^ 24 := by norm_num
      _ ≤ Real.exp (1 / 2) ^ 24 := pow_le_pow_left₀ (by norm_num) he1 24
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp (1 / 2) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (8 : ℝ) ≤ 1.5 ^ 6 := by norm_num
      _ ≤ Real.exp (1 / 2) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
  have hkey : (6561 : ℝ) ^ M * Real.exp (-13 * M) ≤ Real.exp (-M) := by
    have : Real.exp (-13 * M) = Real.exp (-13) ^ M := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this, ← mul_pow, show Real.exp (-(M : ℝ)) = Real.exp (-1) ^ M by rw [← Real.exp_nat_mul]; ring_nf]
    refine pow_le_pow_left₀ (by positivity) ?_ M
    have : Real.exp (-13) = Real.exp (-1) * (Real.exp 12)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; norm_num
    rw [this]
    have hp := Real.exp_pos 12
    calc (6561 : ℝ) * (Real.exp (-1) * (Real.exp 12)⁻¹) = Real.exp (-1) * (6561 / Real.exp 12) := by ring
      _ ≤ Real.exp (-1) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [div_le_one hp]
          exact h12
      _ = Real.exp (-1) := mul_one _
  have hM3 : Real.exp (-(M : ℝ)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have he3 : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  calc (N.card : ℝ) ^ 2 * c ≤ 6561 ^ M * (4 * Real.exp (-13 * M)) :=
        mul_le_mul hcard (by simp only [c]; linarith) hc (by positivity)
    _ = 4 * (6561 ^ M * Real.exp (-13 * M)) := by ring
    _ ≤ 4 * (1 / 8) := by linarith
    _ = 1 / 2 := by norm_num

end QD.M5Block
