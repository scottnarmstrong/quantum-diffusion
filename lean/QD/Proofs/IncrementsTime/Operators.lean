module

public import QD.Lib.ColumnParseval
public import QD.Lib.DistanceMultiplier
public import QD.Lib.MatrixCalculus
public import QD.Defs.M1.Matrices
public import QD.Defs.M13.Multiplier
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lemma 20.4: columns of bounded operators and the distance cutoff

The columns of a bounded operator `T` on `ℓ²(ℤ³ × Fin M)`, and the operator `T_{≤R}` with
blocks `ζ((x - y)/R) T_{xy}`, of norm at most `‖ζ̂‖_{L¹} ‖T‖` (Fourier inversion: an integral of unitary conjugations by
characters).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff RealInnerProductSpace FourierTransform

namespace QD.IncrementsTime

open QD.Lib.ColumnParseval QD.Lib.MatrixCalculus

variable {M : ℕ}

/-- The matrix entry `⟨e_a, T e_b⟩`. -/
noncomputable def ent (T : Hil M →L[ℂ] Hil M) (a b : Site × Fin M) : ℂ :=
  ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ

lemma inner_eq_ent (T : Hil M →L[ℂ] Hil M) (x y : Site) (o o' : Fin M) :
    ⟪basisVec x o, T (basisVec y o')⟫_ℂ = ent T (x, o) (y, o') := rfl

lemma norm_basisVec (x : Site) (o : Fin M) : ‖(basisVec x o : Hil M)‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num)]
  exact norm_one

lemma summable_column (T : Hil M →L[ℂ] Hil M) (y : Site) :
    Summable fun x : Site => hsNorm (siteBlock M T x y) ^ 2 :=
  (hasSum_column T y).summable

/-- The normalized column sum of a bounded operator is at most its squared norm. -/
lemma column_le (T : Hil M →L[ℂ] Hil M) (y : Site) :
    (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M T x y) ^ 2 ≤ ‖T‖ ^ 2 := by
  rw [(hasSum_column T y).tsum_eq]
  have h : ∑ o' : Fin M, ‖T (basisVec y o')‖ ^ 2 ≤ (M : ℝ) * ‖T‖ ^ 2 := by
    refine (Finset.sum_le_sum fun o' _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have k := T.le_opNorm (basisVec y o')
    rw [norm_basisVec, mul_one] at k
    exact pow_le_pow_left₀ (norm_nonneg _) k 2
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0
    simp
  · rw [inv_mul_le_iff₀ (by exact_mod_cast h0)]
    exact h

/-! ### Measurability of operators through their entries -/

variable {X : Type*} [MeasurableSpace X] {T T' : X → Hil M →L[ℂ] Hil M}

lemma measurable_hsNorm_sq (hT : EntryMeasurable T) (x y : Site) :
    Measurable fun s => hsNorm (siteBlock M (T s) x y) ^ 2 := by
  simp only [hsNorm_siteBlock_sq, inner_eq_ent]
  exact Finset.measurable_fun_sum _ fun o _ => Finset.measurable_fun_sum _ fun o' _ =>
    (hT (x, o) (y, o')).norm.pow_const 2

lemma measurable_siteBlock (hT : EntryMeasurable T) (x y : Site) : Measurable fun s => siteBlock M (T s) x y :=
  Measurable.of_eval fun o => Measurable.of_eval fun o' => hT (x, o) (y, o')

lemma entryMeas_sub (hT : EntryMeasurable T) (hT' : EntryMeasurable T') : EntryMeasurable fun s => T s - T' s := fun a b => by
  simp only [sub_apply, inner_sub_right]
  exact (hT a b).sub (hT' a b)

lemma hasSum_ent_comp (A B : Hil M →L[ℂ] Hil M) (a b : Site × Fin M) :
    HasSum (fun c : Site × Fin M => ent B c b * ent A a c) (ent (A ∘L B) a b) := by
  have h := lp.hasSum_single (p := 2) (by norm_num) (B (basisVec b.1 b.2))
  have h2 := (((innerSL ℂ (basisVec a.1 a.2)).comp A).hasSum h)
  refine h2.congr_fun fun c => ?_
  have e : lp.single 2 c ((B (basisVec b.1 b.2) : Site × Fin M → ℂ) c) =
      ((B (basisVec b.1 b.2) : Site × Fin M → ℂ) c) • basisVec c.1 c.2 := by
    have e2 : (basisVec c.1 c.2 : Hil M) = lp.single (E := fun _ : Site × Fin M => ℂ) 2 c (1 : ℂ) := rfl
    rw [e2, ← lp.single_smul, smul_eq_mul, mul_one]
  change ent B c b * ent A a c = ⟪basisVec a.1 a.2, A (lp.single 2 c _)⟫_ℂ
  rw [e, map_smul, inner_smul_right, ent, inner_basisVec_left]
  rfl

/-! ### The distance cutoff -/

/-- The smooth radial cutoff: one on the unit ball, zero outside the ball of radius two. -/
noncomputable def zeta : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The weight of the cutoff between the sites `x` and `y`. -/
noncomputable def cutW (R : ℝ) (x y : Site) : ℝ :=
  zeta (R⁻¹ • (Site.toE x - Site.toE y))

lemma toE_add (x y : Site) : Site.toE (x + y) = Site.toE x + Site.toE y := by
  ext i
  simp [Site.toE]

lemma cutW_shift (R : ℝ) (v x y : Site) : cutW R (x + v) (y + v) = cutW R x y := by
  rw [cutW, cutW, toE_add, toE_add, add_sub_add_right_eq_sub]

lemma cutW_eq_one {R : ℝ} (hR : 0 < R) {x y : Site} (h : ‖Site.toE x - Site.toE y‖ ≤ R) : cutW R x y = 1 := by
  refine zeta.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  change R⁻¹ * _ ≤ 1
  rw [inv_mul_le_iff₀ hR, mul_one]
  exact h

lemma lt_of_cutW_ne_zero {R : ℝ} (hR : 0 < R) {x y : Site} (h : cutW R x y ≠ 0) :
    ‖Site.toE x - Site.toE y‖ < 2 * R := by
  by_contra k
  refine h (zeta.zero_of_le_dist ?_)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  change (2 : ℝ) ≤ R⁻¹ * _
  rw [le_inv_mul_iff₀ hR, mul_comm]
  exact not_lt.1 k

lemma cutW_mem (R : ℝ) (x y : Site) : 0 ≤ cutW R x y ∧ cutW R x y ≤ 1 :=
  ⟨zeta.nonneg, zeta.le_one⟩

/-- **The distance cutoff of a bounded operator** is a bounded operator, with a norm bound independent of `R`. -/
lemma exists_cut : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M,
    ‖C‖ ≤ K * ‖T‖ ∧ ∀ a b : Site × Fin M, ent C a b = (cutW R a.1 b.1 : ℂ) * ent T a b :=
  QD.Lib.DistanceMultiplier.exists_multiplier (m := fun v => (zeta v : ℂ))
    (Complex.ofRealCLM.contDiff.comp zeta.contDiff) (zeta.hasCompactSupport.comp_left Complex.ofReal_zero)

end QD.IncrementsTime
