module

public import QD.Lib.ParamsExist
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Proposition 3.5: admissible structural parameters exist at every large ratio `B`

The target `QD.Onelength.Stmt` holds at every large `B`, while its inputs Proposition 16.1 and Proposition 17.1 carry the
prefix of
Theorem 3.3. From one admissible choice (`QD.Lib.ParamsExist.exists_admissible`) every larger `B` is admissible
too, with `γ₄` lowered below the new `γ₃/100`.
-/

@[expose] public section

open Filter

namespace QD.Onelength

/-- **Admissible structural parameters exist at every large ratio `B`**, below any caps on `ν₀` and `γ₂` and above any
thresholds `Cemp₀`, `qStar₀`, `m₀`, with integer orders. -/
lemma eventually_exists_admissible (ν₀max γ₂max : ℝ) (hν : 0 < ν₀max) (hγ : 0 < γ₂max) (Cemp₀ : ℝ → ℝ → ℝ → ℝ)
    (qStar₀ m₀ : ℝ → ℝ) :
    ∀ᶠ B : ℝ in atTop, ∃ p : M9.Params, p.B = B ∧ p.Admissible ∧ (∃ k : ℕ, p.qStar = k) ∧ (∃ k : ℕ, p.m = k) ∧
      (∃ k : ℕ, p.q₀ = k) ∧ (∃ k : ℕ, p.qMid = k) ∧ p.ν₀ ≤ ν₀max ∧ p.γ₂ ≤ γ₂max ∧
      ∃ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp ∧ qStar₀ Cemp ≤ p.qStar ∧ p.qStar ≤ p.m ∧ m₀ p.qStar ≤ p.m := by
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, hC⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν₀max γ₂max hν hγ Cemp₀ qStar₀ m₀
  filter_upwards [eventually_ge_atTop p.B] with B hB
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, -⟩ := hp
  have hb₃ : 0 < 1000 * p.b₃ := by linarith only [a4]
  have hB0 : 0 < B := by
    have := hb₃.trans_le ((le_max_left _ _).trans (le_max_right (300 * 10 ^ 9 * p.b₁ * p.b₃)
      (max (1000 * p.b₃) (max (1000 * p.b₅) (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ)))))
    linarith only [this, a13, hB]
  have hmin : 0 < min p.γ₂ (min (1 / (10 * B)) 0.1) :=
    lt_min a12 (lt_min (by positivity) (by norm_num))
  have hm : 0 < min ((1 / 10) * min p.γ₂ (min (1 / (10 * B)) 0.1) / 100) (10 ^ (-6 : ℤ) / 201) :=
    lt_min (by positivity) (by positivity)
  refine ⟨{ p with B := B, γ₄ := min ((1 / 10) * min p.γ₂ (min (1 / (10 * B)) 0.1) / 100) (10 ^ (-6 : ℤ) / 201) / 2 },
    rfl, ?_, h1, h2, h3, h4, h5, h6, hC⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13.trans_le hB, half_pos hm, ?_⟩
  exact half_lt_self hm

end QD.Onelength
