module

public import QD.Defs.M14.Shells
public import QD.Defs.M14.Exterior
public import QD.Lib.L1Shells
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixNorms
public import QD.Lib.PosSemidefShift
public import QD.Lib.ImaginaryTools
public import QD.Lib.M9TransportShared
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Proposition 19.4: finite matrices

Lower bounds `c‖u‖ ≤ ‖Au‖` and inverse bounds, the entries and the operator norm, a lower Loewner bound under a perturbation in
norm, least singular values, and uniform limits of finite sums.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Shellbounds

open QD.Lib.L1Shells

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
lemma vecNorm2_eq_zero {u : n → ℂ} (h : vecNorm2 u = 0) : u = 0 := by
  rw [vecNorm2_eq_norm, norm_eq_zero] at h
  simpa using congrArg WithLp.ofLp h

/-- **A lower bound gives the inverse**: `c‖u‖ ≤ ‖Au‖` for all `u` makes `A` invertible with `‖A⁻¹‖ ≤ c⁻¹`. -/
lemma isUnit_of_lower {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ u, c * vecNorm2 u ≤ vecNorm2 (A *ᵥ u)) :
    IsUnit A ∧ matOpNorm A⁻¹ ≤ c⁻¹ := by
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have h1 := h (u - v)
    rw [Matrix.mulVec_sub, huv, sub_self] at h1
    have h0 : vecNorm2 (0 : n → ℂ) = 0 := by simp [vecNorm2]
    rw [h0] at h1
    have h2 : vecNorm2 (u - v) = 0 := by
      refine le_antisymm ?_ (vecNorm2_nonneg _)
      by_contra hneg
      push Not at hneg
      linarith only [mul_pos hc hneg, h1]
    exact sub_eq_zero.1 (vecNorm2_eq_zero h2)
  have hU : IsUnit A := Matrix.mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hU, matOpNorm_le_of_vecNorm2 _ (inv_nonneg.2 hc.le) fun w => ?_⟩
  have h1 := h (A⁻¹ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hU), Matrix.one_mulVec] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h1

/-- A lower bound survives a perturbation by a multiple of the identity. -/
lemma lower_sub_smul {A : Matrix n n ℂ} {c : ℝ} (h : ∀ u, c * vecNorm2 u ≤ vecNorm2 (A *ᵥ u)) (w : ℂ) (u : n → ℂ) :
    (c - ‖w‖) * vecNorm2 u ≤ vecNorm2 ((A - w • (1 : Matrix n n ℂ)) *ᵥ u) := by
  have e : A *ᵥ u = (A - w • (1 : Matrix n n ℂ)) *ᵥ u + w • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_add_cancel]
  have h1 := h u
  rw [e] at h1
  have h2 := vecNorm2_add_le ((A - w • (1 : Matrix n n ℂ)) *ᵥ u) (w • u)
  rw [vecNorm2_smul] at h2
  linarith only [h1, h2]

/-- **Entries to the operator norm**: `‖A‖ ≤ N e` when every entry is at most `e`, with `N` the size. -/
lemma matOpNorm_le_card_mul {A : Matrix n n ℂ} {e : ℝ} (he : 0 ≤ e) (h : ∀ a b, ‖A a b‖ ≤ e) :
    matOpNorm A ≤ Fintype.card n * e := by
  have h1 := QD.Lib.MatrixNorms.norm_sq_le_sum A
  have h2 : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : n, ∑ _j : n, e ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  have h3 : ∑ _i : n, ∑ _j : n, e ^ 2 = ((Fintype.card n : ℝ) * e) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h4 : matOpNorm A ^ 2 ≤ ((Fintype.card n : ℝ) * e) ^ 2 := (h1.trans h2).trans_eq h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

omit [Fintype n] [DecidableEq n] in
/-- The entries of the imaginary part. -/
lemma norm_matImPart_apply_le {A : Matrix n n ℂ} {e : ℝ} (h : ∀ a b, ‖A a b‖ ≤ e) (a b : n) : ‖matImPart A a b‖ ≤ e := by
  have h2 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
  simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, norm_mul, h2]
  have h3 := norm_sub_le (A a b) (star (A b a))
  rw [norm_star] at h3
  linarith only [h3, h a b, h b a]

/-- **A lower Loewner bound under a perturbation in norm**, seen through a map `R` with `‖Ru‖ ≤ ρ‖u‖`. -/
lemma posSemidef_perturb {X Y : Matrix n n ℂ} {R : Matrix n m ℂ} {θ ε ρ : ℝ}
    (hX : (Rᴴ * X * R - (θ : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) (hD : (Y - X).IsHermitian) (hε : matOpNorm (Y - X) ≤ ε)
    (hρ : ∀ u, vecNorm2 (R *ᵥ u) ≤ ρ * vecNorm2 u) :
    (Rᴴ * Y * R - ((θ - ρ ^ 2 * ε : ℝ) : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  set c : ℝ := ρ ^ 2 * ε with hc
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hkey : (Rᴴ * (Y - X) * R + (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · refine (Matrix.isHermitian_conjTranspose_mul_mul R hD).add ?_
      refine Matrix.IsHermitian.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    set w := R *ᵥ u with hw
    have e1 : star u ⬝ᵥ ((Rᴴ * (Y - X) * R + (c : ℂ) • (1 : Matrix m m ℂ)) *ᵥ u) =
        star w ⬝ᵥ ((Y - X) *ᵥ w) + (c : ℂ) * (star u ⬝ᵥ u) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have e2 : star u ⬝ᵥ u = ((vecNorm2 u ^ 2 : ℝ) : ℂ) := by
      rw [vecNorm2_sq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have him : (star w ⬝ᵥ ((Y - X) *ᵥ w)).im = 0 := hD.im_star_dotProduct_mulVec_self w
    have hre : -(ε * vecNorm2 w ^ 2) ≤ (star w ⬝ᵥ ((Y - X) *ᵥ w)).re := by
      have h1 := QD.Lib.dot_le (Y - X) w w
      have h2 : QD.Lib.nv w = vecNorm2 w := (vecNorm2_eq_norm w).symm
      rw [h2] at h1
      have h3 := Complex.abs_re_le_norm (star w ⬝ᵥ ((Y - X) *ᵥ w))
      have h4 : ‖Y - X‖ * vecNorm2 w * vecNorm2 w ≤ ε * vecNorm2 w ^ 2 := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right hε (sq_nonneg _)
      linarith only [neg_abs_le (star w ⬝ᵥ ((Y - X) *ᵥ w)).re, h1, h3, h4]
    have hwu : vecNorm2 w ^ 2 ≤ ρ ^ 2 * vecNorm2 u ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (vecNorm2_nonneg _) (hρ u) 2
    rw [e1, e2, ← Complex.ofReal_mul]
    refine Complex.nonneg_iff.2 ⟨?_, ?_⟩
    · rw [Complex.add_re, Complex.ofReal_re]
      have h5 : ε * vecNorm2 w ^ 2 ≤ c * vecNorm2 u ^ 2 := by
        rw [hc, mul_comm (ρ ^ 2) ε, mul_assoc]
        exact mul_le_mul_of_nonneg_left hwu hε0
      linarith only [hre, h5]
    · rw [Complex.add_im, Complex.ofReal_im, him, add_zero]
  have h := hX.add hkey
  convert h using 1
  rw [Matrix.mul_sub, Matrix.sub_mul]
  push_cast
  rw [sub_smul]
  abel

omit [DecidableEq n] [DecidableEq m] in
/-- A lower bound for the least singular value bounds every vector. -/
lemma le_of_leastSingularValue {A : Matrix m n ℂ} {s : ℝ} (hs : s ≤ leastSingularValue A) (u : n → ℂ) :
    s * vecNorm2 u ≤ vecNorm2 (A *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu
    simp [vecNorm2]
  have hpos : 0 < vecNorm2 u := (vecNorm2_nonneg u).lt_of_ne fun h => hu (vecNorm2_eq_zero h.symm)
  set u' : n → ℂ := ((vecNorm2 u)⁻¹ : ℂ) • u with hu'
  have hn : ‖((vecNorm2 u)⁻¹ : ℂ)‖ = (vecNorm2 u)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have h1 : vecNorm2 u' = 1 := by
    rw [hu', vecNorm2_smul, hn, inv_mul_cancel₀ hpos.ne']
  have h2 : leastSingularValue A ≤ vecNorm2 (A *ᵥ u') :=
    ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact vecNorm2_nonneg _⟩ (⟨u', h1⟩ : {u : n → ℂ // vecNorm2 u = 1})
  rw [hu', Matrix.mulVec_smul, vecNorm2_smul, hn] at h2
  have h3 := hs.trans h2
  rw [inv_mul_eq_div, le_div_iff₀ hpos] at h3
  exact h3

/-- **Uniform limits of finite sums.** -/
lemma tendstoUniformlyOn_sum_mul {ι : Type*} [Fintype ι] {l : Filter ℝ} {s : Set ℝ} {F : ι → ℝ → ℝ → ℂ}
    {f : ι → ℝ → ℂ} (c : ι → ℂ) (h : ∀ i, TendstoUniformlyOn (F i) (f i) l s) :
    TendstoUniformlyOn (fun q x => ∑ i, c i * F i q x) (fun x => ∑ i, c i * f i x) l s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  set C : ℝ := ∑ i, ‖c i‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hall : ∀ᶠ q in l, ∀ i, ∀ x ∈ s, dist (f i x) (F i q x) < ε / C :=
    Filter.eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1 (h i) _ (div_pos hε hC0)
  filter_upwards [hall] with q hq x hx
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (c i * f i x - c i * F i q x)‖ ≤ ∑ i, ‖c i‖ * (ε / C) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← mul_sub, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← dist_eq_norm]
        exact (hq i x hx).le
    _ = (∑ i, ‖c i‖) * (ε / C) := by rw [Finset.sum_mul]
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by linarith only [hC]) (div_pos hε hC0)
    _ = ε := by field_simp

/-- Uniform limits commute with the conjugation. -/
lemma tendstoUniformlyOn_conj {l : Filter ℝ} {s : Set ℝ} {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ}
    (h : TendstoUniformlyOn F f l s) :
    TendstoUniformlyOn (fun q x => starRingEnd ℂ (F q x)) (fun x => starRingEnd ℂ (f x)) l s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with q hq x hx
  rw [Complex.dist_conj_conj]
  exact hq x hx

end QD.Shellbounds
