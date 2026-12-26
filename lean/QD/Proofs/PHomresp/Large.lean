module

public import QD.Lib.LengthLarge
public import QD.Lib.M9CellsShared
public import QD.Defs.M9.Parameters

/-!
# Proposition 16.3: the thresholds in `M`

`one_lt_B`: admissible parameters have `B > 1`. `exists_M_large`: for `M` large every length `J_j` is at least `200`, and the
errors `K₁M^{-0.40}`, `K₂M^{-0.90}`, `K₃M^{-0.38}` of Lemma 16.5 and Proposition 16.1 are small.
-/

@[expose] public section

open Filter

namespace QD.PHomresp

lemma one_lt_B {p : M9.Params} (hp : p.Admissible) : 1 < p.B := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
  have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
  linarith

/-- **The thresholds in `M`.** -/
theorem exists_M_large {B : ℝ} (hB : 1 ≤ B) (K₁ K₂ K₃ δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 1 ≤ M ∧ (∀ j, 200 ≤ lengthJ M B j) ∧ K₁ * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 / 2 ∧
      K₂ * (M : ℝ) ^ (-(0.90 : ℝ)) ≤ 1 ∧ K₃ * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ δ₀ := by
  have e1 := QD.Lib.M9CellsShared.eventually_mul_rpow_le K₁ (p := 0.40) (μ := 1 / 2) (by norm_num) (by norm_num)
  have e2 := QD.Lib.M9CellsShared.eventually_mul_rpow_le K₂ (p := 0.90) (μ := 1) (by norm_num) one_pos
  have e3 := QD.Lib.M9CellsShared.eventually_mul_rpow_le K₃ (p := 0.38) (by norm_num) hδ₀
  have e0 := QD.Lib.LengthLarge.eventually_forall_lengthJ hB (P := fun J => 200 ≤ J) (eventually_ge_atTop 200)
  have h := (eventually_ge_atTop 1).and (e0.and (e1.and (e2.and e3)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  exact ⟨M₀, fun M hM => hM₀ M hM⟩

end QD.PHomresp
