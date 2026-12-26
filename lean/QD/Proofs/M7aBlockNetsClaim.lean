module

public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Proofs.M7aBlockNetsClaim.Gauss
public import QD.Lib.Direction
public import QD.Lib.Lattice
public import QD.Lib.ItoTools
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proof of the claim `M7aBlockNetsClaim`

Gaussian bound on block increments: a lattice net of the unit sphere of `ℂ^M`, the variance `≤ S_{xy}/M` of a scalar test of a
block increment, and the Gaussian maximal inequality.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal ComplexConjugate

namespace QD.M7aBlockNetsClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The test `u^* Z v`. -/
def test (u v : Fin M → ℂ) (Z : Matrix (Fin M) (Fin M) ℂ) : ℂ := ∑ p, ∑ q, conj (u p) * Z p q * v q

/-- The sum of the squares of the moduli. -/
noncomputable def sqSum (u : Fin M → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma sum_test_sq (cf : Cond) (T : Matrix Λ Λ ℝ) (hT0 : ∀ x y, 0 ≤ T x y) (hTs : ∀ x y, T x y = T y x)
    (hbond : ∀ x y : Λ, x ≠ y → T x y = cf.bond x.1 y.1) (u v : Fin M → ℂ) (x y : Λ) :
    ∑ ι : CubeDirection Λ M, (test u v (block (direction T ι) x y)).re ^ 2 ≤ T x y / M * (sqSum u * sqSum v) := by
  set z : CubeDirection Λ M → ℂ := fun ι => test u v (block (direction T ι) x y) with hz
  have key : ∑ ι, z ι * conj (z ι) = ((T x y / M * (sqSum u * sqSum v) : ℝ) : ℂ) := by
    have hcontr : ∀ a b c d : Fin M,
        ∑ ι : CubeDirection Λ M, direction T ι (x, a) (y, b) * direction T ι (y, d) (x, c) =
          if d = b ∧ c = a then (T x y : ℂ) / M else 0 := by
      intro a b c d
      rw [← Finset.sum_fiberwise Finset.univ CubeDirection.root]
      simp only [QD.Lib.Direction.sum_direction_mul T hT0 hTs, Prod.mk.injEq, true_and]
      split_ifs with h
      · have hs := congrFun (congrFun (QD.Lib.Direction.sum_rootMatrix cf T hbond) x) y
        rw [Matrix.sum_apply] at hs
        rw [← Finset.sum_div, ← Complex.ofReal_sum, hs]
      · exact Finset.sum_const_zero
    have hconj : ∀ ι : CubeDirection Λ M, conj (z ι) = ∑ c, ∑ d, u c * direction T ι (y, d) (x, c) * conj (v d) := by
      intro ι
      simp only [hz, test, map_sum, map_mul, Complex.conj_conj]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have h := (QD.Lib.Direction.isHermitian_direction T ι).apply (y, d) (x, c)
      rw [← Complex.star_def,
        show block (direction T ι) x y c d = direction T ι (x, c) (y, d) from rfl, h]
    have hexp : ∀ ι : CubeDirection Λ M, z ι * conj (z ι) = ∑ a, ∑ b, ∑ c, ∑ d,
        (conj (u a) * v b * u c * conj (v d)) * (direction T ι (x, a) (y, b) * direction T ι (y, d) (x, c)) := by
      intro ι
      rw [hconj]
      simp only [hz, test, block, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    have hswap : ∑ ι, z ι * conj (z ι) = ∑ a, ∑ b, ∑ c, ∑ d,
        (conj (u a) * v b * u c * conj (v d)) * (if d = b ∧ c = a then (T x y : ℂ) / M else 0) := by
      simp only [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, hcontr]
    have hn : ∀ w : ℂ, ((‖w‖ : ℂ)) ^ 2 = conj w * w := fun w => (Complex.conj_mul' w).symm
    rw [hswap]
    simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [sqSum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_pow, hn]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hre : ∑ ι, Complex.normSq (z ι) = T x y / M * (sqSum u * sqSum v) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← key]
    exact Finset.sum_congr rfl fun ι _ => (Complex.mul_conj _).symm
  rw [← hre]
  refine Finset.sum_le_sum fun ι _ => ?_
  rw [pow_two]
  exact Complex.re_sq_le_normSq _

/-- A lattice point of `ℂ^M` with mesh `1/h`. -/
noncomputable def point (h : ℝ) (k : Fin M × Bool → ℤ) : Fin M → ℂ :=
  fun p => ⟨k (p, false) / h, k (p, true) / h⟩

/-- A net of the unit sphere of `ℂ^M` with at most `K^M` points. -/
lemma exists_grid : ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℕ, 1 ≤ M → ∃ N : Finset (Fin M → ℂ), (N.card : ℝ) ≤ K ^ M ∧
    (∀ w ∈ N, sqSum w ≤ 81 / 64) ∧ ∀ u : Fin M → ℂ, sqSum u = 1 → ∃ w ∈ N, sqSum (u - w) ≤ 1 / 64 := by
  have hsum : Summable fun k : ℤ => Real.exp (-(k : ℝ) ^ 2) := by
    have h : Summable fun n : ℕ => Real.exp (-(n : ℝ) ^ 2) := by
      refine Real.summable_exp_neg_nat.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact_mod_cast Nat.le_self_pow two_ne_zero n
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [Int.cast_natCast] using h
    · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using h
  set θ := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2) with hθ
  have hθ1 : 1 ≤ θ := by
    have h := hsum.le_tsum 0 fun k _ => (Real.exp_pos _).le
    simpa using h
  refine ⟨Real.exp 257 * θ ^ 2, one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hθ1),
    fun M hM => ?_⟩
  classical
  set h : ℝ := 8 * √(2 * M) with hh
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hh0 : 0 < h := by
    have : (0 : ℝ) < 2 * M := by linarith
    positivity
  have hh2 : h ^ 2 = 128 * M := by
    rw [hh, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  set I : Finset ℤ := Finset.Icc (-(257 * M : ℤ)) (257 * M) with hI
  set G : Finset (Fin M × Bool → ℤ) :=
    (Fintype.piFinset fun _ => I).filter fun k => ∑ i, (k i : ℝ) ^ 2 ≤ 257 * M with hG
  have hcard : (G.card : ℝ) ≤ (Real.exp 257 * θ ^ 2) ^ M := by
    have h1 : (G.card : ℝ) ≤ ∑ k ∈ G, Real.exp (257 * M) * ∏ i, Real.exp (-(k i : ℝ) ^ 2) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← Real.exp_sum, ← Real.exp_add, Nat.cast_one]
      refine Real.one_le_exp ?_
      rw [Finset.sum_neg_distrib]
      linarith [(Finset.mem_filter.1 hk).2]
    have h2 : ∑ k ∈ G, ∏ i, Real.exp (-(k i : ℝ) ^ 2) ≤ θ ^ (2 * M) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
        Finset.prod_nonneg fun i _ => (Real.exp_pos _).le).trans ?_
      rw [← Finset.prod_univ_sum (fun _ : Fin M × Bool => I) fun _ k => Real.exp (-(k : ℝ) ^ 2), Finset.prod_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm M 2]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
        (hsum.sum_le_tsum I fun k _ => (Real.exp_pos _).le) _
    refine h1.trans ?_
    rw [← Finset.mul_sum, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hsq : ∀ w : Fin M → ℂ, sqSum w = ∑ p, ((w p).re ^ 2 + (w p).im ^ 2) := fun w =>
    Finset.sum_congr rfl fun p _ => by
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  refine ⟨(G.image (point h)).filter fun w => sqSum w ≤ 81 / 64, ?_, ?_, ?_⟩
  · refine le_trans ?_ hcard
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  · exact fun w hw => (Finset.mem_filter.1 hw).2
  intro u hu
  set x : Fin M × Bool → ℝ := fun i => if i.2 then (u i.1).im else (u i.1).re with hx
  set k : Fin M × Bool → ℤ := fun i => round (h * x i) with hk
  have hr : ∀ i, |h * x i - k i| ≤ 1 / 2 := fun i => abs_sub_round _
  have hxsum : ∑ i, x i ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, ← hu, hsq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp [hx]
  have hksum : ∑ i, (k i : ℝ) ^ 2 ≤ 257 * M := by
    have h1 : ∀ i, (k i : ℝ) ^ 2 ≤ 2 * h ^ 2 * x i ^ 2 + 1 / 2 := by
      intro i
      have h2 := abs_le.1 (hr i)
      have h3 : (h * x i - k i) ^ 2 ≤ 1 / 4 := by nlinarith [h2.1, h2.2]
      nlinarith [sq_nonneg (h * x i + (h * x i - k i))]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, hh2, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hkG : k ∈ G := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hksum⟩
    have h1 : (k i : ℝ) ^ 2 ≤ 257 * M :=
      (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hksum
    have h2 : k i ^ 2 ≤ 257 * (M : ℤ) := by exact_mod_cast h1
    have h3 := (Int.le_self_sq (k i)).trans h2
    have h4 := (Int.le_self_sq (-k i)).trans ((neg_sq (k i)).trans_le h2)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcoord : ∀ i, (x i - k i / h) ^ 2 ≤ 1 / (4 * h ^ 2) := by
    intro i
    have h2 := abs_le.1 (hr i)
    have h3 : (h * x i - k i) ^ 2 ≤ 1 / 4 := by nlinarith [h2.1, h2.2]
    have e : x i - k i / h = (h * x i - k i) / h := by
      field_simp
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg h]
  have herr : sqSum (u - point h k) ≤ 1 / 256 := by
    have e : sqSum (u - point h k) = ∑ i, (x i - k i / h) ^ 2 := by
      rw [hsq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_bool, add_comm]
      simp [hx, point]
    rw [e]
    refine (Finset.sum_le_sum fun i _ => hcoord i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, hh2]
    have : (M : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨point h k, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hkG, ?_⟩, herr.trans (by norm_num)⟩
  have h1 : ∀ p, ‖point h k p‖ ^ 2 ≤ 17 / 16 * ‖u p‖ ^ 2 + 17 * ‖(u - point h k) p‖ ^ 2 := by
    intro p
    have h2 : ‖point h k p‖ ≤ ‖u p‖ + ‖(u - point h k) p‖ := by
      rw [Pi.sub_apply]
      exact norm_le_norm_add_norm_sub _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖u p‖ - 16 * ‖(u - point h k) p‖)]
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun p _ => h1 p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  change sqSum (point h k) ≤ 17 / 16 * sqSum u + 17 * sqSum (u - point h k) at h4
  linarith

lemma inner_toEuclideanCLM (Z : Matrix (Fin M) (Fin M) ℂ) (u v : EuclideanSpace ℂ (Fin M)) :
    inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) Z v) = test u.ofLp v.ofLp Z := by
  rw [PiLp.inner_apply]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, RCLike.inner_apply, test]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma sqSum_eq (u : EuclideanSpace ℂ (Fin M)) : sqSum u.ofLp = ‖u‖ ^ 2 := (EuclideanSpace.norm_sq_eq u).symm

/-- A net bounds the operator norm. -/
lemma matOpNorm_le_of_net (N : Finset (Fin M → ℂ)) (hN : ∀ w ∈ N, sqSum w ≤ 81 / 64)
    (hnet : ∀ u : Fin M → ℂ, sqSum u = 1 → ∃ w ∈ N, sqSum (u - w) ≤ 1 / 64)
    (Z : Matrix (Fin M) (Fin M) ℂ) {a : ℝ} (ha : 0 < a) (h : ∀ w ∈ N, ∀ w' ∈ N, (test w w' Z).re ≤ a / 2) :
    matOpNorm Z ≤ a := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) Z with hT
  change ‖T‖ ≤ a
  have hb : ∀ u v : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖v‖ = 1 →
      (inner ℂ u (T v)).re ≤ a / 2 + 17 / 64 * ‖T‖ := by
    intro u v hu hv
    obtain ⟨w, hw, hwu⟩ := hnet u.ofLp (by rw [sqSum_eq, hu, one_pow])
    obtain ⟨w', hw', hwv⟩ := hnet v.ofLp (by rw [sqSum_eq, hv, one_pow])
    set p : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 w with hp
    set q : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 w' with hq
    have h1 : ‖u - p‖ ≤ 1 / 8 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← sqSum_eq]
      exact hwu.trans (by norm_num)
    have h2 : ‖v - q‖ ≤ 1 / 8 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← sqSum_eq]
      exact hwv.trans (by norm_num)
    have h3 : ‖p‖ ≤ 9 / 8 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [← sqSum_eq]
      exact (hN w hw).trans (by norm_num)
    have e : inner ℂ u (T v) = inner ℂ p (T q) + (inner ℂ (u - p) (T v) + inner ℂ p (T (v - q))) := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    have e1 : ‖inner ℂ (u - p) (T v)‖ ≤ 1 / 8 * ‖T‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) (by norm_num))
      simpa [hv] using T.le_opNorm v
    have e2 : ‖inner ℂ p (T (v - q))‖ ≤ 9 / 8 * (‖T‖ * (1 / 8)) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul h3 ?_ (norm_nonneg _) (by norm_num))
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have e3 : (inner ℂ p (T q)).re ≤ a / 2 := by
      rw [hT, inner_toEuclideanCLM]
      exact h w hw w' hw'
    rw [e, Complex.add_re, Complex.add_re]
    have e4 := (Complex.re_le_norm _).trans e1
    have e5 := (Complex.re_le_norm _).trans e2
    linarith [norm_nonneg T]
  have hle : ‖T‖ ≤ a / 2 + 17 / 64 * ‖T‖ := by
    have h0 : 0 ≤ a / 2 + 17 / 64 * ‖T‖ := by positivity
    refine ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun v hv => ?_
    by_cases hz : T v = 0
    · rw [hz, norm_zero]
      exact h0
    have hn : ‖T v‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hu : ‖((‖T v‖⁻¹ : ℝ) : ℂ) • T v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h1 := hb _ v hu hv
    have h2 : (inner ℂ (((‖T v‖⁻¹ : ℝ) : ℂ) • T v) (T v)).re = ‖T v‖ := by
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        show (inner ℂ (T v) (T v)).re = ‖T v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (T v), pow_two,
        inv_mul_cancel_left₀ hn]
    rwa [h2] at h1
  linarith

theorem proof : QD.M7aBlockNetsClaim.Stmt := by
  obtain ⟨K, hK1, hK⟩ := exists_grid
  refine ⟨max 7 (2 * Real.log K), 1 / 16, lt_max_of_lt_left (by norm_num), by norm_num, ?_⟩
  intro n Λ hΛ cf hcf M hM Ω mΩ P ℱ W hW s₀ s₁ h01 H' hH a ha A hA
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set t : ℝ := (s₁ : ℝ) - s₀ with ht
  have ht0 : 0 < t := sub_pos.2 (NNReal.coe_lt_coe.2 h01)
  obtain ⟨N, hNc, hNn, hNnet⟩ := hK M hM
  set S := walkMatrix cf Λ with hS
  set T : Matrix Λ Λ ℝ := fun x y => max (S x y) 0 with hT
  have hTs : ∀ x y, T x y = T y x := fun x y => by
    simp only [hT, hS, QD.Lib.Walk.walkMatrix_symm x y]
  have hbond : ∀ x y : Λ, x ≠ y → T x y = cf.bond x.1 y.1 := fun x y h => by
    simp only [hT, hS, walkMatrix, ite_eq_right h]
    exact max_eq_left (QD.Lib.Walk.bond_nonneg (fun x j => (hcf x j).1) _ _)
  have hdir : ∀ ι : CubeDirection Λ M, direction S ι = direction T ι := by
    have hs : ∀ (x y : Λ) (c : ℝ), 0 ≤ c → √(S x y / c) = √(T x y / c) := by
      intro x y c hc
      rcases le_total 0 (S x y) with h | h
      · simp only [hT, max_eq_left h]
      · simp only [hT, max_eq_right h, zero_div, Real.sqrt_zero]
        exact Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hc)
    rintro (⟨x, j⟩ | ⟨p, im⟩ | ⟨β, j, j', im⟩)
    · simp only [direction, hs x x M hM0.le]
      rfl
    · simp only [direction, hs _ _ (2 * M : ℝ) (by positivity)]
    · simp only [direction, hs _ _ (2 * M : ℝ) (by positivity)]
  have hone : ∀ x y : Λ, T x y ≤ 1 := by
    intro x y
    refine max_le ?_ zero_le_one
    by_cases h : x = y
    · simp only [hS, walkMatrix, ite_eq_left h]
      linarith [Finset.sum_nonneg (s := Λ.erase x.1) fun y' _ =>
        QD.Lib.Walk.bond_nonneg (cf := cf) (fun x j => (hcf x j).1) x.1 y']
    simp only [hS, walkMatrix, ite_eq_right h, Cond.bond]
    by_cases h1 : ∃ j, y.1 = x.1 + coordVec j
    · obtain ⟨j, hj⟩ := h1
      rw [Finset.sum_eq_single j]
      · have h2 : x.1 ≠ y.1 + coordVec j := by
          intro e
          have := congrFun (e.trans (by rw [hj])) j
          simp [coordVec] at this
          omega
        rw [ite_eq_left hj, ite_eq_right h2, add_zero]
        exact (hcf _ _).2
      · intro i _ hi
        have h2 : y.1 ≠ x.1 + coordVec i := by
          intro e
          have := congrFun (hj.symm.trans e) i
          simp [coordVec, hi] at this
        have h3 : x.1 ≠ y.1 + coordVec i := by
          intro e
          have := congrFun (e.trans (by rw [hj])) i
          simp [coordVec, hi] at this
        rw [ite_eq_right h2, ite_eq_right h3, add_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    push Not at h1
    by_cases h2 : ∃ j, x.1 = y.1 + coordVec j
    · obtain ⟨j, hj⟩ := h2
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_right (h1 j), ite_eq_left hj, zero_add]
        exact (hcf _ _).2
      · intro i _ hi
        have h3 : x.1 ≠ y.1 + coordVec i := by
          intro e
          have := congrFun (hj.symm.trans e) i
          simp [coordVec, hi] at this
        rw [ite_eq_right (h1 i), ite_eq_right h3, add_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    push Not at h2
    rw [Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h1 j), ite_eq_right (h2 j), add_zero]]
    exact zero_le_one
  -- the pairs of sites with a nonzero block
  set Q : Finset (Λ × Λ) := Finset.univ.filter fun p => T p.1 p.2 ≠ 0 with hQ
  have hQc : (Q.card : ℝ) ≤ 7 * (n : ℝ) ^ 3 := by
    have hΛc : Λ.card = n ^ 3 := by
      obtain ⟨c, rfl⟩ := hΛ
      rw [cube, box, Pi.card_Icc]
      simp only [Int.card_Icc]
      have : ∀ i : Fin 3, (c i + n + 1 - (c i + 1)).toNat = n := fun i => by omega
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let e : Option (Fin 3 × Bool) → (Fin 3 → ℤ) := fun o =>
      o.elim 0 fun p => if p.2 then coordVec p.1 else -coordVec p.1
    have hsub : Q.image (fun p => (p.1.1, p.2.1)) ⊆
        (Λ ×ˢ (Finset.univ : Finset (Option (Fin 3 × Bool)))).image fun q => (q.1, q.1 + e q.2) := by
      intro z hz
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 hz
      have hne : T x y ≠ 0 := (Finset.mem_filter.1 hp).2
      have key : ∃ o, y.1 = x.1 + e o := by
        by_cases h : x = y
        · exact ⟨none, by simp [e, h]⟩
        rw [hbond x y h, Cond.bond] at hne
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        by_cases h1 : y.1 = x.1 + coordVec j
        · exact ⟨some (j, true), h1⟩
        by_cases h2 : x.1 = y.1 + coordVec j
        · refine ⟨some (j, false), ?_⟩
          change y.1 = x.1 + -coordVec j
          rw [h2, add_neg_cancel_right]
        exact absurd (by rw [ite_eq_right h1, ite_eq_right h2, add_zero]) hj
      obtain ⟨o, ho⟩ := key
      exact Finset.mem_image.2 ⟨(x.1, o), Finset.mem_product.2 ⟨x.2, Finset.mem_univ _⟩, Prod.ext rfl ho.symm⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))] at h1
    have h2 := h1.trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, hΛc, mul_comm] at h2
    exact_mod_cast h2
  -- the scalar tests
  set V : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice with hV
  have hVb : IsBrownianFamily P ℱ V := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  set coef : Λ × Λ → (Fin M → ℂ) → (Fin M → ℂ) → CubeDirection Λ M → ℝ :=
    fun p w w' ι => (test w w' (block (direction T ι) p.1 p.2)).re with hcoef
  have htest : ∀ s, s₀ ≤ s → s ≤ s₁ → ∀ ω (p : Λ × Λ) (w w' : Fin M → ℂ),
      (test w w' (block (H' s ω - H' s₀ ω) p.1 p.2)).re = incr (coef p w w') V s₀ s ω := by
    intro s hs0 hs1 ω p w w'
    have e : block (H' s ω - H' s₀ ω) p.1 p.2 =
        ∑ ι : CubeDirection Λ M, ((V ι s ω - V ι s₀ ω : ℝ) : ℂ) • block (direction T ι) p.1 p.2 := by
      ext i j
      rw [hH.2.2 s hs0 hs1 ω, add_sub_cancel_left]
      simp only [block, Matrix.sum_apply, Matrix.smul_apply, hdir, hV]
    have e2 : test w w' (∑ ι : CubeDirection Λ M, ((V ι s ω - V ι s₀ ω : ℝ) : ℂ) • block (direction T ι) p.1 p.2) =
        ∑ ι : CubeDirection Λ M, ((V ι s ω - V ι s₀ ω : ℝ) : ℂ) * test w w' (block (direction T ι) p.1 p.2) := by
      simp only [test, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ => by ring
    rw [e, e2, Complex.re_sum, incr]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Complex.re_ofReal_mul, mul_comm]
  set q : ℝ := Real.exp (-(M * a ^ 2 / (16 * t))) with hq
  set E : Λ × Λ → (Fin M → ℂ) → (Fin M → ℂ) → Set Ω := fun p w w' =>
    A ∩ {ω | ∃ s, s₀ ≤ s ∧ s ≤ s₁ ∧ a / 2 < incr (coef p w w') V s₀ s ω} with hE
  have hEb : ∀ p, ∀ w ∈ N, ∀ w' ∈ N, P (E p w w') ≤ ENNReal.ofReal q * P A := by
    intro p w hw w' hw'
    set l : ℝ := M * (a / 2) / (2 * t) with hl
    have hl0 : 0 < l := by positivity
    refine (maximal_incr hVb (coef p w w') h01 hA hl0 (a / 2)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine Real.exp_le_exp.2 ?_
    have hv : ∑ ι, coef p w w' ι ^ 2 ≤ 2 / M := by
      refine (sum_test_sq cf T (fun _ _ => le_max_right _ _) hTs hbond w w' p.1 p.2).trans ?_
      have h1 : sqSum w * sqSum w' ≤ 2 := by
        refine (mul_le_mul (hNn w hw) (hNn w' hw') (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans
          (by norm_num)
      have h2 : T p.1 p.2 / M ≤ 1 / M := div_le_div_of_nonneg_right (hone _ _) hM0.le
      refine (mul_le_mul h2 h1 (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans (le_of_eq ?_)
      ring
    rw [← ht]
    have h1 : l ^ 2 * t * (∑ ι, coef p w w' ι ^ 2) / 2 ≤ l ^ 2 * t * (2 / M) / 2 := by
      gcongr
    have h2 : l ^ 2 * t * (2 / M) / 2 - l * (a / 2) = -(M * a ^ 2 / (16 * t)) := by
      rw [hl]
      field_simp
      ring
    linarith
  have hcover : A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ ∃ x y : Λ, a < matOpNorm (block (H' s ω - H' s₀ ω) x y)} ⊆
      ⋃ p ∈ Q, ⋃ w ∈ N, ⋃ w' ∈ N, E p w w' := by
    rintro ω ⟨hω, s, hs0, hs1, x, y, hxy⟩
    have h1 : ∃ w ∈ N, ∃ w' ∈ N, a / 2 < (test w w' (block (H' s ω - H' s₀ ω) x y)).re := by
      by_contra hc
      push Not at hc
      exact absurd hxy (not_lt.2 (matOpNorm_le_of_net N hNn hNnet _ ha hc))
    obtain ⟨w, hw, w', hw', h2⟩ := h1
    rw [htest s hs0 hs1 ω (x, y)] at h2
    have h3 : T x y ≠ 0 := by
      intro h0
      have h4 := sum_test_sq cf T (fun _ _ => le_max_right _ _) hTs hbond w w' x y
      rw [h0, zero_div, zero_mul] at h4
      have h5 : ∀ ι, coef (x, y) w w' ι = 0 := fun ι => by
        have h6 := (Finset.single_le_sum (f := fun ι => coef (x, y) w w' ι ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ ι)).trans h4
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
      simp only [incr, h5, zero_mul, Finset.sum_const_zero] at h2
      linarith
    simp only [Set.mem_iUnion]
    exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, w, hw, w', hw', hω, s, hs0, hs1, h2⟩
  have hunion : P (⋃ p ∈ Q, ⋃ w ∈ N, ⋃ w' ∈ N, E p w w') ≤
      ((Q.card * (N.card * N.card) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal q * P A) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w' hw' => hEb p w hw w' hw'
  refine (measure_mono hcover).trans (hunion.trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  set C : ℝ := max 7 (2 * Real.log K) with hC
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hKM : K ^ M * K ^ M ≤ Real.exp (C * M) := by
    have h1 : K ^ M * K ^ M = Real.exp (2 * Real.log K * M) := by
      have h2 : K ^ M = Real.exp (Real.log K * M) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hK0]
      rw [h2, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0.le)
  have h7 : (Q.card : ℝ) ≤ C * (n : ℝ) ^ 3 :=
    hQc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hexp : Real.exp (C * M - 1 / 16 * M * a ^ 2 / t) = Real.exp (C * M) * q := by
    rw [hq, ← Real.exp_add]
    congr 1
    ring_nf
  rw [hexp, Nat.cast_mul, Nat.cast_mul, ← mul_assoc (C * (n : ℝ) ^ 3)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  exact mul_le_mul h7 ((mul_le_mul hNc hNc (Nat.cast_nonneg _) (by positivity)).trans hKM) (by positivity)
    (by positivity)

end QD.M7aBlockNetsClaim
