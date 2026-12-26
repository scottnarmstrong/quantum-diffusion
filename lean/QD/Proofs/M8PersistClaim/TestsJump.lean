module

public import QD.Defs.M4.Tests
public import QD.Lib.BranchRegularity.Closed
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.BlockNorm
public import Mathlib.Analysis.MeanInequalities

/-!
# Perturbation of the normalized tests (§13.3)

The scalar and matrix inequalities behind "by Minkowski's inequality the fourth root of the fourth-power sum changes by at most
...", the square root of the column sum, and the weighted Schatten norm: Minkowski's inequality in `ℓ^p` for a perturbation
(`lp_sub_le`), the perturbation of the Schatten norm through the singular values (`schattenNorm_sub_le`, with the dimension
factor that (8.6) bounds), and "taking the indicated powers preserves the bound, since the initial ratios are at most one"
(`fourth_sub_le`, `sq_sub_le`). The column of a matrix through a unit vector is bounded by the norm of the matrix restricted to
the column site (`sum_columnWeight_le`, `columnWeight_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8PersistClaim

/-! ### Powers of perturbed numbers -/

/-- Taking fourth powers: `x⁴ ≤ w`, `|y - x| ≤ d` and `d⁴ ≤ ε⁴ w` with `ε ≤ 1` give `|y⁴ - x⁴| ≤ 32 ε w`. -/
lemma fourth_sub_le {x y d w ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : |y - x| ≤ d) (hxw : x ^ 4 ≤ w)
    (hd : d ^ 4 ≤ ε ^ 4 * w) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : |y ^ 4 - x ^ 4| ≤ 32 * ε * w := by
  have hw : 0 ≤ w := (by positivity : (0 : ℝ) ≤ x ^ 4).trans hxw
  set r := √(√w) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ 4 = w := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hw]
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hxy
  have hxr : x ≤ r := by
    rw [← hr4] at hxw
    exact (pow_le_pow_iff_left₀ hx hr0 (by norm_num)).1 hxw
  have hdr : d ≤ ε * r := by
    rw [← hr4, ← mul_pow] at hd
    exact (pow_le_pow_iff_left₀ hd0 (by positivity) (by norm_num)).1 hd
  have hyr : y ≤ 2 * r := by
    have := (abs_le.1 hxy).2
    nlinarith
  have e : y ^ 4 - x ^ 4 = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by ring
  have h1 : y ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hy hyr 3
  have h2 : y ^ 2 * x ≤ (2 * r) ^ 2 * r := mul_le_mul (pow_le_pow_left₀ hy hyr 2) hxr hx (by positivity)
  have h3 : y * x ^ 2 ≤ (2 * r) * r ^ 2 :=
    mul_le_mul hyr (pow_le_pow_left₀ hx hxr 2) (by positivity) (by positivity)
  have h4 : x ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hx hxr 3
  have hS : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ 32 * r ^ 3 := by
    have : 0 ≤ r ^ 3 := by positivity
    linarith
  have hS0 : 0 ≤ y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 := by positivity
  rw [e, abs_mul, abs_of_nonneg hS0]
  calc |y - x| * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) ≤ d * (32 * r ^ 3) :=
        mul_le_mul hxy hS hS0 hd0
    _ ≤ (ε * r) * (32 * r ^ 3) := mul_le_mul_of_nonneg_right hdr (by positivity)
    _ = 32 * ε * w := by rw [← hr4]; ring

/-- Taking squares: `x² ≤ c`, `|y - x| ≤ d` and `d² ≤ ε² c` with `ε ≤ 1` give `|y² - x²| ≤ 3 ε c`. -/
lemma sq_sub_le {x y d c ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : |y - x| ≤ d) (hxc : x ^ 2 ≤ c)
    (hd : d ^ 2 ≤ ε ^ 2 * c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : |y ^ 2 - x ^ 2| ≤ 3 * ε * c := by
  have hc : 0 ≤ c := (sq_nonneg x).trans hxc
  set r := √c with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hxy
  have hxr : x ≤ r := by
    rw [← hr2] at hxc
    exact (pow_le_pow_iff_left₀ hx hr0 (by norm_num)).1 hxc
  have hdr : d ≤ ε * r := by
    rw [← hr2, ← mul_pow] at hd
    exact (pow_le_pow_iff_left₀ hd0 (by positivity) (by norm_num)).1 hd
  have hyr : y ≤ 2 * r := by
    have := (abs_le.1 hxy).2
    nlinarith
  have e : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y + x)]
  calc |y - x| * (y + x) ≤ d * (3 * r) := mul_le_mul hxy (by linarith) (by positivity) hd0
    _ ≤ (ε * r) * (3 * r) := mul_le_mul_of_nonneg_right hdr (by positivity)
    _ = 3 * ε * c := by rw [← hr2]; ring

/-! ### Minkowski's inequality for a perturbation -/

/-- `|‖f'‖_p - ‖f‖_p| ≤ ‖d‖_p` when `|f' - f| ≤ d` pointwise, for nonnegative `f, f'` and `p ≥ 1`. -/
lemma lp_sub_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p) {f f' d : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, 0 ≤ f' i) (hd : ∀ i, |f' i - f i| ≤ d i) :
    |(∑ i ∈ s, f' i ^ p) ^ (1 / p) - (∑ i ∈ s, f i ^ p) ^ (1 / p)| ≤ (∑ i ∈ s, d i ^ p) ^ (1 / p) := by
  have hd0 : ∀ i, 0 ≤ d i := fun i => (abs_nonneg _).trans (hd i)
  have hp0 : 0 < p := by linarith
  have key : ∀ u v : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, v i ≤ u i + d i) →
      (∑ i ∈ s, v i ^ p) ^ (1 / p) ≤ (∑ i ∈ s, u i ^ p) ^ (1 / p) + (∑ i ∈ s, d i ^ p) ^ (1 / p) := by
    intro u v hu hv hle
    refine le_trans ?_ (Real.Lp_add_le_of_nonneg s hp (fun i _ => hu i) (fun i _ => hd0 i))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hv i) _)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hv i) (hle i) hp0.le) (by positivity)
  rw [abs_le]
  constructor
  · have := key f' f hf' hf fun i => by linarith [(abs_le.1 (hd i)).1]
    linarith
  · have := key f f' hf hf' fun i => by linarith [(abs_le.1 (hd i)).2]
    linarith

/-- The Schatten norm moves by at most `(dim)^{1/p}` times the operator norm of the change (the singular values are
`1`-Lipschitz). -/
lemma schattenNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {p : ℝ} (hp : 1 ≤ p)
    (X Y : Matrix m n ℂ) :
    |schattenNorm p X - schattenNorm p Y| ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖X - Y‖ := by
  have hp0 : 0 < p := by linarith
  rw [QD.Lib.SchattenNorm.schattenNorm_eq_sum_sv hp0 X le_rfl, QD.Lib.SchattenNorm.schattenNorm_eq_sum_sv hp0 Y le_rfl]
  refine (lp_sub_le _ hp (QD.Lib.SchattenNorm.sv_nonneg Y) (QD.Lib.SchattenNorm.sv_nonneg X)
    (d := fun _ => ‖X - Y‖) fun k => ?_).trans (le_of_eq ?_)
  · rw [abs_le]
    constructor
    · have := QD.Lib.BranchRegularity.sv_sub_le Y X k
      rw [← norm_neg, neg_sub] at this
      linarith
    · exact QD.Lib.BranchRegularity.sv_sub_le X Y k
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-! ### Columns through a unit vector -/

/-- `‖A v‖² ≤ ‖A‖² ‖v‖²` in the Euclidean norms. -/
lemma euclidNormSq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (v : n → ℂ) :
    M3.euclidNormSq (A *ᵥ v) ≤ ‖A‖ ^ 2 * M3.euclidNormSq v := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℂ).symm v)
  have e1 : M3.euclidNormSq (A *ᵥ v) = ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have e2 : M3.euclidNormSq v = ‖(EuclideanSpace.equiv n ℂ).symm v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1, e2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The vector `ψ` placed at the site `x₀`. -/
def atSite (x₀ : σ) (ψ : Fin M → ℂ) : σ × Fin M → ℂ := fun q => if q.1 = x₀ then ψ q.2 else 0

lemma euclidNormSq_atSite (x₀ : σ) (ψ : Fin M → ℂ) : M3.euclidNormSq (atSite x₀ ψ) = M3.euclidNormSq ψ := by
  unfold M3.euclidNormSq atSite
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀ (fun y _ hy => by simp [hy]) (by simp)]
  simp

lemma mulVec_atSite_apply (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ) (ψ : Fin M → ℂ) (x : σ) (a : Fin M) :
    ((Z * siteProj M x₀) *ᵥ atSite x₀ ψ) (x, a) = (block Z x x₀ *ᵥ ψ) a := by
  have hP : siteProj M x₀ *ᵥ atSite x₀ ψ = atSite x₀ ψ := by
    funext q
    simp only [siteProj, Matrix.mulVec_diagonal, atSite]
    split_ifs <;> simp
  rw [← Matrix.mulVec_mulVec, hP]
  simp only [Matrix.mulVec, dotProduct, atSite, block, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- The column of `Z` at `x₀` through a unit vector: `∑ₓ ‖Z_{x x₀} ψ‖² ≤ ‖Z P_{x₀}‖²`. -/
lemma sum_columnWeight_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) :
    ∑ x, M3.columnWeight Z x₀ ψ x ≤ ‖Z * siteProj M x₀‖ ^ 2 := by
  have h := euclidNormSq_mulVec_le (Z * siteProj M x₀) (atSite x₀ ψ)
  rw [euclidNormSq_atSite, hψ, mul_one] at h
  refine le_of_eq_of_le ?_ h
  unfold M3.columnWeight M3.euclidNormSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by rw [mulVec_atSite_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- One entry of the column through a unit vector: `‖Z_{x x₀} ψ‖² ≤ ‖Z_{x x₀}‖²`. -/
lemma columnWeight_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ x : σ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) :
    M3.columnWeight Z x₀ ψ x ≤ ‖block Z x x₀‖ ^ 2 := by
  have h := euclidNormSq_mulVec_le (block Z x x₀) ψ
  rwa [hψ, mul_one] at h

end QD.M8PersistClaim
