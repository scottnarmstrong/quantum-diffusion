module

public import QD.Defs.M13.Level
public import QD.Defs.M13.Multiplier
public import QD.Defs.M13.Solution
public import QD.Defs.M13.Rows

/-!
# Examples for the definitions of `QD.Defs.M13` (§18)

* `IsLevelOf 1 2 (exp 300) 0`: `J₀ = e` at `M = 1` and `e^{200} ≤ e^{300} < e^{400}`.
* `HoldsWHP` for an assertion that never fails (any model).
* Exponents satisfying `RowExponents`, `M17Powers`, `BetaChoice`; a lag index (`j₀ = 1` for `B = 2`, `β = 10⁷`, `l = 0`); values
  of `D1lag`, `shellConst`, `lagLength`.
* `IsRowPair 1 1 0 0 i (-i)`, an opposite pair with `Δ = 1`; `Ψ_f = 0` for equal signs.
* `siteMultiplier M 1 = id`.
* `U(ψ) = (1 + J^{-10^{-10}}) ‖ψ‖²` for `G = i·Id` (`Im G = Id`); the row for `G₁ = G₂ = Id` is `⟨ψ₂, P_x ψ₁⟩`; the last interval at
  `r = J = 1`; `f̃ = f` at `τ = 0`.
* `quadForm 1 e₁ = 1`.
* Weak: `rowSolution` (an oscillatory integral; only `f = 0` is computed), `rowNoise`, `rowDrift` (only `G = 0`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix

namespace QD.M13Examples

/-- At `M = 1`, `B = 2`, the scale `e^{300}` has level `0` (`J₀ = e`). -/
example : IsLevelOf 1 2 (Real.exp 300) 0 := by
  have hJ : lengthJ 1 2 0 = Real.exp 1 := by simp [lengthJ]
  rw [IsLevelOf, hJ, ← Real.exp_mul, ← Real.exp_mul]
  constructor
  · exact Real.exp_le_exp.2 (by norm_num)
  · exact Real.exp_lt_exp.2 (by norm_num)

/-- An assertion that never fails holds with high probability, for every model. -/
example (Model : ∀ M : ℕ, ∀ (Ω : Type), [MeasurableSpace Ω] → Measure Ω → (Ω → Cond) → (Ω → Mat M) → Prop) :
    HoldsWHP Model fun _ _ _ _ => True := by
  refine ⟨0, fun M _ => ⟨0, fun Ω _ P c H _ r _ => ?_⟩⟩
  simp

example : RowExponents 1 0.001 0.000001 0.0005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

example : M17Powers 0.000001 0.0005 0.000000001 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

example : BetaChoice 2 0.000000001 0.00000000000001 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- For `B = 2`, `β = 10⁷`, `l = 0` the lag is `j₀ = 1`: `2^{-1} · 25 < 10⁷/10⁵`. -/
example : IsLagIndex 2 (10 ^ 7) 0 1 := by
  refine ⟨le_rfl, ?_, fun j hj hj1 => absurd hj1 (not_lt.2 hj)⟩
  rw [lagCond, Nat.cast_one, Real.rpow_neg_one]
  norm_num

example : D1lag 2 0 = 2400 := by
  norm_num [D1lag]

example : shellConst 1 = 1 := by
  simp [shellConst]

example (M : ℕ) (B : ℝ) : lagLength M B 3 3 = lengthJ M B 0 := by
  simp [lagLength]

/-- `(i, -i)` is a pair of (18.1) at `r = J = 1`, `ν₁ = 0`, `E = 0`. -/
example : IsRowPair 1 1 0 0 I (-I) := by
  refine ⟨1, one_pos, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

example : IsOppositePair I (-I) := by
  simp [IsOppositePair]

/-- `Δ = (z₊ - z₋)/(2i) = 1` for `z₁ = i`, `z₂ = -i`. -/
example : rowDelta I (-I) = 1 := by
  simp only [rowDelta, upperParam, lowerParam, I_im, zero_lt_one, ↓reduceIte]
  field_simp
  ring

/-- For equal signs `Ψ_f = 0`. -/
example (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (f : R3 → ℝ) (u : R3) : rowSolutionPair D r I I f u = 0 := by
  simp [rowSolutionPair, IsOppositePair]

/-- Weak: the solution for the zero test is zero. -/
example (D : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℂ) (u : R3) : rowSolution D κ (fun _ => 0) u = 0 := by
  simp [rowSolution, fourierR3]

/-- Multiplication by the constant `1` is the identity. -/
example (M : ℕ) (v : Hil M) : siteMultiplier M (fun _ => 1) v = v := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, ‖(fun _ => (1 : ℂ)) x‖ ≤ C := ⟨1, zero_le_one, fun _ => by simp⟩
  rw [siteMultiplier, dite_eq_left_of_eq_true (eq_true h)]
  ext a
  simp [siteMulLin]

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- For `G = i·Id` (so `Im G = Id`), `U(ψ) = (1 + J^{-10^{-10}}) ‖ψ‖²`. -/
example (J : ℝ) (ψ : Λ × Fin M → ℂ) :
    rowForm J (I • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ψ = (1 + J ^ (-(1 / 10 ^ 10 : ℝ))) * (star ψ ⬝ᵥ ψ).re := by
  have h : matImPart (I • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = 1 := by
    rw [matImPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← sub_smul, smul_smul]
    simp only [star_def, conj_I, sub_neg_eq_add]
    rw [← two_mul, inv_mul_cancel₀ (by simp), one_smul]
  rw [rowForm, h, Matrix.one_mulVec]
  ring

/-- The row for `G₁ = G₂ = Id` is `⟨ψ₂, P_x ψ₁⟩`. -/
example (ψ₂ ψ₁ : Λ × Fin M → ℂ) (x : Λ) : rowVector 1 1 ψ₂ ψ₁ x = star ψ₂ ⬝ᵥ (siteProj M x *ᵥ ψ₁) := by
  simp [rowVector]

/-- Weak: the coefficients of the row vanish for `G = 0`. -/
example (S : Matrix Λ Λ ℝ) (s : ℝ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (ι : CubeDirection Λ M) :
    rowNoise S s 0 0 ψ₂ ψ₁ ι = 0 := by
  ext x
  simp [rowNoise, resolventNoise]

example : lastLength 1 1 0 = 1 ∧ lastTau 1 1 0 0 = 1 ∧ lastTime 1 1 0 0 = 0 := by
  simp [lastTime, lastTau, lastLength]

example (S : Matrix Λ Λ ℝ) (X : Matrix Λ Λ ℂ) (f : Λ → ℂ) : adaptedTest S 0 X f = f := by
  simp [adaptedTest]

/-- `ξᵗ Id ξ = 1` at the unit vector `e₁`. -/
example : quadForm 1 (EuclideanSpace.single 0 1) = 1 := by
  simp [quadForm]

/-- Weak: the row drift vanishes for `G₁ = G₂ = 0`. -/
example (S : Matrix Λ Λ ℝ) (s : ℝ) (ψ₂ ψ₁ : Λ × Fin 1 → ℂ) : rowDrift S s 0 0 ψ₂ ψ₁ = 0 := by
  have hr : rowVector (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 0 ψ₂ ψ₁ = 0 := by
    funext y
    simp [rowVector]
  funext x
  simp [rowDrift, resolventDrift, resolventNoise, hr]

end QD.M13Examples
