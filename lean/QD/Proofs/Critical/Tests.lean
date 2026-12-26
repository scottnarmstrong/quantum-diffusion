module

public import QD.Lib.ScaledBump
public import QD.Proofs.Critical.Algebra
public import QD.Defs.Observables.Laws

/-!
# Proposition 22.2, Step 1: the test functions `ζ(R(· - u))²`

The tests of Lemma 22.5 at scale `R` are smooth, bounded by one, supported in the ball of
radius `3R`, with derivatives of order at most `12` bounded by `C R^{12}`; so they are admissible for Proposition 21.4 once
`R ≤ J^σ` and `C R^{12} ≤ J^{12σ}`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Critical

/-- The test `x ↦ ζ(R(x - u))²`. -/
noncomputable def testFn (ζ : R3 → ℝ) (R : ℝ) (u : R3) (x : R3) : ℝ :=
  ζ (R • (x - u)) ^ 2

variable {ζ : R3 → ℝ}

lemma contDiff_testFn (hζ : ContDiff ℝ ∞ ζ) (R : ℝ) (u : R3) : ContDiff ℝ ∞ (testFn ζ R u) := by
  unfold testFn
  have hlin : ContDiff ℝ ∞ fun x : R3 => R • (x - u) := (contDiff_id.sub contDiff_const).const_smul R
  exact (hζ.comp hlin).pow 2

lemma testFn_nonneg (R : ℝ) (u x : R3) : 0 ≤ testFn ζ R u x :=
  sq_nonneg _

lemma testFn_le_one (hζ1 : ∀ x, |ζ x| ≤ 1) (R : ℝ) (u x : R3) : testFn ζ R u x ≤ 1 := by
  unfold testFn
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hζ1 _)

lemma abs_testFn_le (hζ1 : ∀ x, |ζ x| ≤ 1) (R : ℝ) (u x : R3) : |testFn ζ R u x| ≤ 1 := by
  rw [abs_of_nonneg (testFn_nonneg R u x)]
  exact testFn_le_one hζ1 R u x

lemma tsupport_testFn_subset (R : ℝ) (u : R3) :
    tsupport (testFn ζ R u) ⊆ tsupport fun x : R3 => ζ (R • (x - u)) := by
  have h : testFn ζ R u = (fun x : R3 => ζ (R • (x - u))) * fun x : R3 => ζ (R • (x - u)) := by
    funext x
    simp [testFn, sq]
  rw [h]
  exact tsupport_mul_subset_left

/-- The derivative bound of the tests, uniform in the centre. -/
lemma exists_bound_testFn (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ u x : R3, ∀ i ≤ 12, ‖iteratedFDeriv ℝ i (testFn ζ R u) x‖ ≤ C * R ^ 12 :=
  QD.Lib.ScaledBump.exists_bound_iteratedFDeriv_scaled (g := fun y => ζ y ^ 2) (hζ.pow 2)
    (hc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) 12

/-- The tests are Lipschitz with the bound of their first derivative. -/
lemma abs_testFn_sub_le (hζ : ContDiff ℝ ∞ ζ) {C R : ℝ} (hb : ∀ u x : R3, ‖iteratedFDeriv ℝ 1 (testFn ζ R u) x‖ ≤ C)
    (u x y : R3) : |testFn ζ R u x - testFn ζ R u y| ≤ C * ‖x - y‖ :=
  abs_sub_le_of_iteratedFDeriv_one (contDiff_testFn hζ R u) (hb u) x y

end QD.Critical
