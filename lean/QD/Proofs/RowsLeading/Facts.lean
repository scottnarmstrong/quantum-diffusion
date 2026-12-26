module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Solution
public import QD.Lib.ColumnWeightOne
public import QD.Lib.DiagonalForms
public import QD.Lib.M9CellsTools
public import QD.Lib.M9RemovalBlocks
public import QD.Lib.SampleSum
public import QD.Lib.SupDist
public import QD.Lib.Walk

/-!
# Lemma 18.7: facts on the cube used by the proof

`|Im g| ≤ u^E`; the sampled points of two sites joined by `S`; the value of `v_*(E)`; the time-one resolvents; the real test as
a complex one.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace QD.RowsLeading

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Im g_x ≤ u^E_x` in modulus, for the trace field `g` of `G` (proof of Lemma 18.7 "Since
`Im g_{s_J,x}(E) ≤ u^E_x`"). -/
lemma abs_im_le_columnWeightU (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (hg : ∀ x, g x = siteTrace G x)
    (x : Λ) : |(g x).im| ≤ M7.columnWeightU G x := by
  have e : siteTrace (matImPart G) x = (((g x).im : ℝ) : ℂ) := by
    have h1 : ∀ a : Fin M, matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) := by
      intro a
      rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def,
        Complex.sub_conj]
      push_cast
      field_simp
    rw [hg x]
    simp only [siteTrace, h1]
    rw [show ((M : ℂ))⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_sum]
  have h := QD.Lib.M9RemovalBlocks.norm_siteTrace_le (matImPart G) x
  rw [e, Complex.norm_real, Real.norm_eq_abs, QD.Lib.DiagonalForms.block_matImPart] at h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- `(S |Im g|)_x ≤ w_x` and `1 ≤ w_x` for the weight `w = 𝟙 + w^E + u^E + S u^E`. -/
lemma weight_bounds {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (hg : ∀ x, g x = siteTrace G x) (hpos : ∀ x, 0 < (S *ᵥ fun y => (g y).im) x) (x : Λ) :
    1 ≤ M7.columnWeightW S g G x ∧ ∑ y, S x y * |(g y).im| ≤ M7.columnWeightW S g G x := by
  have h1 := QD.Lib.ColumnWeightOne.one_le_columnWeightU G x
  have h2 : ∑ y, S x y * |(g y).im| ≤ (S *ᵥ M7.columnWeightU G) x :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (abs_im_le_columnWeightU G g hg y) (hS x y)
  have h3 : 0 ≤ (S *ᵥ M7.columnWeightU G) x :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (abs_nonneg _)).trans h2
  have h4 := hpos x
  unfold M7.columnWeightW
  constructor <;> linarith

/-- `|y/r - x₀/r| ≤ 2(1 + |x - x₀|_∞)/r` when `S_{xy} ≠ 0` (`S` has range one). -/
lemma norm_sample_points_le {c : Cond} {r : ℝ} (hr : 0 < r) {x y x₀ : Λ} (hxy : walkMatrix c Λ x y ≠ 0) :
    ‖r⁻¹ • Site.toE y.1 - r⁻¹ • Site.toE x₀.1‖ ≤ 2 * (1 + (supDist x.1 x₀.1 : ℝ)) / r := by
  have e : Site.toE y.1 - Site.toE x₀.1 = Site.toE (y.1 - x₀.1) := by
    ext i
    simp [Site.toE]
  have h1 : supDist y.1 x₀.1 ≤ 1 + supDist x.1 x₀.1 := by
    refine (QD.Lib.Walk.supDist_triangle y.1 x.1 x₀.1).trans (Nat.add_le_add_right ?_ _)
    rw [QD.Lib.SupDist.supDist_comm]
    exact QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y hxy
  have h2 : Site.norm (y.1 - x₀.1) ≤ 2 * (1 + (supDist x.1 x₀.1 : ℝ)) :=
    (QD.Lib.SampleSum.siteNorm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) zero_le_two)
  rw [← smul_sub, e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h2 hr.le

/-- `v_*(E) > 0` in the bulk. -/
lemma vStarReal_pos_of_bulk {E : ℝ} (h1 : -2 < E) (h2 : E < 2) : 0 < vStarReal E := by
  have e : vStarReal E = Real.sqrt (4 - E ^ 2) / 2 := by simp [vStarReal, mscBoundary, div_eq_inv_mul]
  rw [e]
  have : 0 < 4 - E ^ 2 := by nlinarith
  exact div_pos (Real.sqrt_pos.2 this) two_pos

/-- At time one the signed resolvent of a branch is the resolvent of `H` at the signed parameter. -/
lemma signedRes_one (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (up : Bool) (z : ℂ)
    (g : Λ → ℂ) :
    M13.signedRes up (shiftedResolvent H S 1 z g) =
      (H - M13.signedParam up z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ := by
  rw [QD.Lib.M9CellsTools.shiftedResolvent_one]
  cases up
  · change ((H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ = (H - (conj z) • 1)⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq, Complex.star_def]
  · rfl

/-- `Im g - v_b` is small when both trace fields `g_a`, `g_b` are close to `g` (proof of Lemma
18.7). -/
lemma norm_im_sub_le {g ga gb : ℂ} {δ : ℝ} (ha : ‖ga - g‖ ≤ δ) (hb : ‖gb - g‖ ≤ δ) :
    ‖((g.im : ℝ) : ℂ) - (ga - conj gb) / (2 * Complex.I)‖ ≤ δ := by
  have e1 : ((g.im : ℝ) : ℂ) - (ga - conj gb) / (2 * Complex.I) =
      (conj (gb - g) - (ga - g)) / (2 * Complex.I) := by
    rw [Complex.im_eq_sub_conj, map_sub]
    ring
  have e2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [e1, norm_div, e2, div_le_iff₀ two_pos, mul_two]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ha)
  rw [RCLike.norm_conj]
  exact hb

/-- A listed real test is a test function of Proposition 16.2. -/
lemma isTestFunctionWithin_ofReal {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall 0 K) (hd : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) :
    IsTestFunctionWithin K (fun x => (f x : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hf, ?_, fun k hk x => ?_⟩
  · have e : Function.support (fun x => (f x : ℂ)) = Function.support f := by
      ext x
      simp
    rw [tsupport, e]
    exact hs
  · have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := x) (n := ∞) hf.contDiffAt
      (i := k) (by exact_mod_cast le_top)
    exact h.le.trans (hd k hk x)

end QD.RowsLeading
