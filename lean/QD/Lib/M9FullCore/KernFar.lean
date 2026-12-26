module

public import QD.Lib.M9FullCore.Agree
public import QD.Lib.M9FullCore.Kernel
public import QD.Lib.M9FullCore.Shift

/-!
# Lemma 14.20: far and local walk-kernel entries at `z₀` (Step 2)

Source: (the tiling of the two-resolvent errors): the kernels enter `full_z0` through
* `far_entry_le`: entries beyond distance `r` are at most `C e^{-c' r/J}`, from the bound `C(1+d)⁻¹e^{-c'd/J}` of (14.32);
* `loc_err_le`: the locality error `2(s/|λ|)^L/(|λ| - s)` of `Agree.norm_walkKernel_entry_sub_le` is at most `2s^L/(1-s)` when
  `|λ| ≥ 1`;
* `one_le_norm_walkLambda_upper`: `|λ| ≥ 1` for both pairs `(m₀, m₀)`, `(m₀, m̄₀)` at `m₀ = msc(E + iη)`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.M9FullCore

/-- **Far kernel entries** from the exponential bound of (14.32). -/
lemma far_entry_le {n : Type*} {K : n → n → ℂ} {d : n → n → ℕ} {C c' J r : ℝ} (hC : 0 ≤ C) (hc' : 0 ≤ c') (hJ : 0 < J)
    (hK : ∀ x y, ‖K x y‖ ≤ C * (1 + (d x y : ℝ))⁻¹ * Real.exp (-c' * d x y / J)) :
    ∀ x y, r < (d x y : ℝ) → ‖K x y‖ ≤ C * Real.exp (-c' * r / J) := by
  intro x y hr
  refine (hK x y).trans ?_
  have hd0 : (0 : ℝ) ≤ d x y := Nat.cast_nonneg _
  have h1 : (1 + (d x y : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : Real.exp (-c' * d x y / J) ≤ Real.exp (-c' * r / J) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ hJ.le
    nlinarith
  calc C * (1 + (d x y : ℝ))⁻¹ * Real.exp (-c' * d x y / J) ≤ C * 1 * Real.exp (-c' * r / J) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-c' * r / J) := by ring

/-- **The locality error** for `|λ| ≥ 1 > s ≥ 0`. -/
lemma loc_err_le {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hl : 1 ≤ l) (L : ℕ) :
    2 * ((s / l) ^ L / (l - s)) ≤ 2 * (s ^ L / (1 - s)) := by
  have hl0 : 0 < l := by linarith
  have h1 : (s / l) ^ L ≤ s ^ L := pow_le_pow_left₀ (div_nonneg hs0 hl0.le) (div_le_self hs0 hl) L
  have h2 : (s / l) ^ L / (l - s) ≤ s ^ L / (l - s) := div_le_div_of_nonneg_right h1 (by linarith)
  have h3 : s ^ L / (l - s) ≤ s ^ L / (1 - s) := div_le_div_of_nonneg_left (pow_nonneg hs0 L) (by linarith) (by linarith)
  linarith

/-- `|λ(m₀, m₀)|, |λ(m₀, m̄₀)| ≥ 1` at `m₀ = msc(E + iη)` on the bulk. -/
lemma one_le_norm_walkLambda_upper {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1)
    (hκ : η / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) :
    1 ≤ ‖walkLambda (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩)‖ ∧
      1 ≤ ‖walkLambda (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩))‖ := by
  have hm1 : ‖scStieltjes ⟨E, η⟩‖ ≤ 1 :=
    norm_scStieltjes_le_one (by simpa using hE) hA (by simpa using hη) (by simpa using hη1)
  have hm2 : 1 / 2 ≤ ‖scStieltjes ⟨E, η⟩‖ := half_le_norm_scStieltjes hE hA hη hη1 hκ
  have hp : 0 < ‖scStieltjes ⟨E, η⟩‖ := by linarith
  exact ⟨one_le_norm_walkLambda hp hp hm1 hm1,
    one_le_norm_walkLambda hp (by rwa [Complex.norm_conj]) hm1 (by rwa [Complex.norm_conj])⟩

end QD.Lib.M9FullCore
