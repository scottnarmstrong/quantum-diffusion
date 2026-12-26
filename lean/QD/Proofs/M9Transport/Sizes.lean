module

public import QD.Defs.M9.Parameters

/-!
# Lemma 14.8: the numerical consequences of (14.3) used by the transport (proof of Lemma 14.8)

"By `B > 1000b₅` we have `J_-^{90} ≤ n' ≤ J_-^{B³}`, `(J_-^{b₄})^{20} ≤ n'` and both imaginary parts are in
`[(n')^{-2}, J_-^{-10b₄}]`." `SizeFacts p` collects the inequalities between the exponents that these size bounds need; they
follow from `p.Admissible` (`size_facts`).
-/

@[expose] public section

namespace QD.M9Transport

/-- The inequalities between the exponents used in the transport. -/
structure SizeFacts (p : M9.Params) : Prop where
  ν₀_pos : 0 < p.ν₀
  ν₀_le : p.ν₀ ≤ 10 ^ (-16 : ℝ)
  b_pos : 0 < p.b
  b₀_ge : 1 ≤ p.b₀
  b₀_ν₀ : 10 ^ 5 ≤ p.b₀ * p.ν₀
  b₀_b : 100 * p.b ≤ p.b₀
  b₄_ge : 100 ≤ p.b₄
  b₀_b₄ : 10 ≤ p.b₀ * p.b₄
  b₅_b₄ : 5 * p.b₄ ≤ p.b₅
  b₅_ge : 100 ≤ p.b₅
  B_b₅ : 1000 * p.b₅ ≤ p.B
  B_ge : 2 ≤ p.B
  B_cube : 100 * p.b₅ * p.B + 2 ≤ p.B ^ 3
  b₁_ge : 2 ≤ p.b₁
  b₁_le : p.b₁ ≤ p.b₂
  Bb₁_le : p.B * p.b₁ ≤ p.b₂
  q₀_pos : 0 < p.q₀

/-- **The size facts from `p.Admissible`**. -/
theorem size_facts {p : M9.Params} (hp : p.Admissible) (hq : 0 ≤ p.qStar) : SizeFacts p := by
  obtain ⟨hν, hν', hb, -, hq₀, hb₀, hb₄, hb₅, -, -, -, -, hB, -, -⟩ := hp
  have hBs : 100 ≤ p.Bs := by
    have : 0 ≤ p.q₀ := by
      have := le_max_left p.qStar p.m
      nlinarith
    unfold M9.Params.Bs M9.Params.B₀
    nlinarith
  have hν1 : p.ν₀ ≤ 1 := hν'.trans (by norm_num)
  have hbpos : 0 < p.b := lt_trans (by positivity) hb
  have hbν : 10 ^ 3 < p.b * p.ν₀ := by rwa [div_lt_iff₀ hν] at hb
  have hb4 : 100 ≤ p.b₄ := by nlinarith
  have hb5 : 100 ≤ p.b₅ := by nlinarith
  have hB5 : 1000 * p.b₅ ≤ p.B := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB.le)
  have hb0 : 1 ≤ p.b₀ := by
    have : 1000 < p.b := by nlinarith
    linarith
  have hb1 : 2 ≤ p.b₁ := by unfold M9.Params.b₁; nlinarith
  have hB2 : 2 ≤ p.B := by nlinarith
  refine ⟨hν, ?_, hbpos, hb0, by nlinarith, hb₀.le, hb4, by nlinarith, by nlinarith, hb5, hB5, hB2, ?_, hb1, ?_, ?_,
    by nlinarith [le_max_left p.qStar p.m]⟩
  · have : (10 : ℝ) ^ (-16 : ℝ) = 10 ^ (-16 : ℤ) := by
      rw [← Real.rpow_intCast]; norm_num
    rw [this]; exact hν'
  · have h1 : 100 * p.b₅ * p.B ≤ p.B * p.B / 10 := by nlinarith
    have h2 : p.B * p.B / 10 + 2 ≤ p.B * p.B * p.B := by nlinarith
    calc 100 * p.b₅ * p.B + 2 ≤ p.B * p.B * p.B := by linarith
      _ = p.B ^ 3 := by ring
  · unfold M9.Params.b₂; nlinarith
  · unfold M9.Params.b₂; nlinarith

end QD.M9Transport
