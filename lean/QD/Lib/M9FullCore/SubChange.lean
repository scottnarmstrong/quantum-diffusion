module

public import QD.Defs.M9.Event
public import QD.Defs.M4.Setting
public import QD.Lib.M8TailShared
public import QD.Lib.GridBoxCells
public import QD.Lib.LengthLarge
public import QD.Lib.RpowEventually

/-!
# Lemma 14.20: the hypotheses of Lemma 14.19 on a subcube at `z₀ = E` (Step 1)

proof of Lemma 14.20: "On this intersection Lemma 14.17 and Lemma 14.18 apply on each subcube … Use
Lemma 14.19 on the subcubes to pass to `E + iJ^{-10}`." The hypotheses of Lemma 14.19 at the old parameter `z₀ = E`
(positive branch `g`, `C₁ = 1`) come from the conclusions of Lemma 14.17 (blocks, imaginary parts, the two normalized changes
`τ‖X - X̃‖ ≤ J^{-1/2+γ₁}`), of Lemma 14.16 (`τ‖X̃⁺ - K⁺‖ ≤ ε`, `τ‖X̃⁺⁺ - K⁺⁺‖ ≤ C_cor((J_{-}/J)² + J_-^{-0.1})`) and of
Lemma 14.18 ((G2) on the grid cells, the displacement errors, the tails at `J^{1+γ₄/10}`):
* `tau_err_le`: the triangle inequality for normalized errors;
* `isStabilityBranch_real`: a positive branch at `E` is a stability branch at `z₀ = E`;
* `mOf_real`: the reference value `mOf(E) = msc(E + i0)`;
* `rms_cells_le`: (G2) on the cells of a grid of level `ℓ_J`;
* `eventually_sameSign_small`: `C_cor((J_{-}/J)² + J_-^{-0.1}) + J^{-1/2+γ₁} ≤ ε` at every level `j ≥ 1`, for large `M`.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The triangle inequality for normalized errors: `τ‖A - K‖ ≤ τ‖A - B‖ + τ‖B - K‖`. -/
lemma tau_err_le {n : Type*} [Fintype n] [DecidableEq n] {τ u v : ℝ} (hτ : 0 ≤ τ) {A B K : Matrix n n ℂ}
    (h₁ : τ * matOpNorm (A - B) ≤ u) (h₂ : τ * matOpNorm (B - K) ≤ v) : τ * matOpNorm (A - K) ≤ u + v := by
  have h : matOpNorm (A - K) ≤ matOpNorm (A - B) + matOpNorm (B - K) := by
    have := QD.Lib.M8TailShared.matOpNorm_add_le' (A - B) (B - K)
    rwa [sub_add_sub_cancel] at this
  nlinarith

/-- A positive branch at `E` is a stability branch at the real parameter `z₀ = E`. -/
lemma isStabilityBranch_real {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ} {g : Λ → ℂ}
    (h : IsPositiveBranch H S s E g) : M4.IsStabilityBranch H S s (E : ℂ) g :=
  Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩

/-- The reference value of Lemma 14.19 at a real parameter is `msc(E + i0)`. -/
lemma mOf_real (E : ℝ) :
    (if (E : ℂ).im = 0 then mscBoundary (E : ℂ).re else scStieltjes (E : ℂ)) = mscBoundary E := by
  simp

/-- (G2) gives the root mean square bound on the cells of a grid of level `ℓ_J`. -/
lemma rms_cells_le {S : Matrix Λ Λ ℝ} {Cemp J E a : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {𝒢 : Finpartition Λ} (h : RegularG2 S Cemp J E a H g) (hℓ : 0 < ellOf J) (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢) :
    ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a := fun Q hQ =>
  (h Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ h𝒢 hQ)).1

/-- `C_cor((J_{-}/J)² + J_-^{-0.1}) + J^{-1/2+γ₁} ≤ ε` at every level `j ≥ 1` (with `J = J_j`, `J_- = J_{j-1}`), once `M` is
large, for `B ≥ 2` and `γ₁ ≤ 0.4`. -/
lemma eventually_sameSign_small {B : ℝ} (hB : 2 ≤ B) (Ccor : ℝ) {γ₁ ε : ℝ} (hγ : γ₁ ≤ 0.4) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      Ccor * ((lengthJ M B (j - 1) / lengthJ M B j) ^ 2 + lengthJ M B (j - 1) ^ (-0.1 : ℝ)) +
        lengthJ M B j ^ (-1 / 2 + γ₁) ≤ ε := by
  have hB1 : 1 ≤ B := by linarith
  have hP := (eventually_ge_atTop (1 : ℝ)).and
    (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt (2 * |Ccor| + 1) (by norm_num : (-0.1 : ℝ) < 0) hε)
  filter_upwards [QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hP] with M hM j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hJm1, hsmall⟩ := hM i
  have hJeq : lengthJ M B (i + 1) = lengthJ M B i ^ B := rfl
  set Jm := lengthJ M B i
  set J := lengthJ M B (i + 1)
  have hJm0 : 0 < Jm := by linarith
  have hJmJ : Jm ≤ J := by
    rw [hJeq]
    calc Jm = Jm ^ (1 : ℝ) := (Real.rpow_one Jm).symm
      _ ≤ Jm ^ B := Real.rpow_le_rpow_of_exponent_le hJm1 hB1
  have hJ1 : 1 ≤ J := hJm1.trans hJmJ
  have hq : (Jm / J) ^ 2 ≤ Jm ^ (-0.1 : ℝ) := by
    have h1 : Jm / J = Jm ^ (1 - B) := by rw [hJeq, Real.rpow_sub hJm0, Real.rpow_one]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hJm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by push_cast; linarith)
  have hr : J ^ (-1 / 2 + γ₁) ≤ Jm ^ (-0.1 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hJm0 hJmJ (by norm_num))
  have hq0 : 0 ≤ (Jm / J) ^ 2 := sq_nonneg _
  have hm0 : 0 ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_nonneg hJm0.le _
  have hC : Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ≤ |Ccor| * (2 * Jm ^ (-0.1 : ℝ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (add_nonneg hq0 hm0)]
    gcongr
    linarith
  nlinarith [abs_nonneg Ccor]

end QD.Lib.M9FullCore
