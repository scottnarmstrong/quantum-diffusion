module

public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6MonotoneClaim
public import QD.Lib.BlockRunProfAt
public import QD.Lib.BlockRunNumeric
public import QD.Lib.SupDist
public import QD.Lib.Resolvent
public import QD.Lib.InitialShared
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 10.3: the profile inputs of Steps 1–2 along the path

The one-step shift of the profile (`M6MonotoneClaim`), the convolutions and the square sums over the cube (Lemma 10.4), the
row bounds `√(∑_w |F_w|²) ≤ c √C √h` from an entrywise bound `|F_w| ≤ c f(·, w)`, and `|X⁺_{xy}| = Re X⁺_{xy}`.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun Set
open scoped Matrix

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The one-step shift of the profile along the path (`M6MonotoneClaim`, second clause). -/
lemma profAt_shift (hMono : QD.M6MonotoneClaim.Stmt) {Cpr q η u : ℝ} (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hu : 0 ≤ u)
    (hη1 : η ≤ 1) (hb : 0 < 1 - u + η) (w v b : Λ) (hwv : supDist w.1 v.1 ≤ 1) :
    profAt Cpr q η v.1 b.1 u ≤ 2 * Real.exp (√2 / Cpr) * profAt Cpr q η w.1 b.1 u := by
  have hvw : supDist v.1 w.1 ≤ 1 := by rw [QD.Lib.SupDist.supDist_comm]; exact hwv
  exact ((hMono Cpr hCpr).2.1 q _ hq (inv_sqrt_two_le hu hη1 hb) v.1 w.1 b.1 hvw).1

/-- The convolution of the profile over the cube, as a sum over its sites. -/
lemma sum_profAt_eq (Cpr q η u : ℝ) (x y : Λ) :
    ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u =
      ∑ w ∈ Λ, M6.sqProfile Cpr q (heightLength (1 - u) η) x.1 w * M6.sqProfile Cpr q (heightLength (1 - u) η) w y.1 :=
  Finset.sum_coe_sort Λ (fun w => M6.sqProfile Cpr q (heightLength (1 - u) η) x.1 w *
    M6.sqProfile Cpr q (heightLength (1 - u) η) w y.1)

/-- A row bound from an entrywise bound by the profile and the square sum `∑_w f(x,w)² ≤ C h`. -/
lemma sqrt_sum_le_of_le {F : Λ → ℂ} {f : Λ → ℝ} {c C h : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hF : ∀ w, ‖F w‖ ≤ c * f w) (hsum : ∑ w, f w ^ 2 ≤ C * h) :
    √(∑ w, ‖F w‖ ^ 2) ≤ c * √C * √h := by
  have h1 : ∑ w, ‖F w‖ ^ 2 ≤ c ^ 2 * (C * h) := by
    calc ∑ w, ‖F w‖ ^ 2 ≤ ∑ w, c ^ 2 * f w ^ 2 := Finset.sum_le_sum fun w _ => by
          have := hF w
          have h0 := norm_nonneg (F w)
          nlinarith
      _ = c ^ 2 * ∑ w, f w ^ 2 := by rw [Finset.mul_sum]
      _ ≤ c ^ 2 * (C * h) := mul_le_mul_of_nonneg_left hsum (sq_nonneg c)
  calc √(∑ w, ‖F w‖ ^ 2) ≤ √(c ^ 2 * (C * h)) := Real.sqrt_le_sqrt h1
    _ = c * √C * √h := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, Real.sqrt_mul hC, mul_assoc]

/-- The square sums of the profile along a row and a column of the cube ((10.5)). -/
lemma sum_sq_profile_le_of {Cpr q C : ℝ}
    (hPsum : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ^ 2 ≤ C * h) {h : ℝ} (hh : 1 / √2 ≤ h) :
    (∀ x : Λ, ∑ w : Λ, M6.sqProfile Cpr q h x.1 w.1 ^ 2 ≤ C * h) ∧
      ∀ y : Λ, ∑ w : Λ, M6.sqProfile Cpr q h w.1 y.1 ^ 2 ≤ C * h := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [Finset.sum_coe_sort Λ (fun w => M6.sqProfile Cpr q h x.1 w ^ 2)]
    exact hPsum h hh x.1
  · have e : ∀ w : Λ, M6.sqProfile Cpr q h w.1 y.1 = M6.sqProfile Cpr q h y.1 w.1 := fun w => QD.Lib.InitialShared.sqProfile_symm _ _ _ _ _
    simp only [e]
    rw [Finset.sum_coe_sort Λ (fun w => M6.sqProfile Cpr q h y.1 w ^ 2)]
    exact hPsum h hh y.1

end QD.Initial
