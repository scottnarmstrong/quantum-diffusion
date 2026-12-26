module

public import QD.Defs.M9.Parameters

/-!
# Library: the parameter prefix of Theorem 3.3 restricted to the L1 block

the statements of §§16–17 (Proposition 16.1, Proposition 17.1, `M12rangeClaim`, Proposition 17.2, `DMIdentifyClaim`, …) open with
the prefix
`∃ ν₀max γ₂max > 0, ∃ C_emp₀ q_*₀ m₀, ∀ p admissible …, ∀ C_emp ≥ C_emp₀ …`. `L1 Q` is that prefix followed by `Q p`; two prefixes
combine (`L1.and`) by taking minima of the caps and maxima of the thresholds.
-/

@[expose] public section

namespace QD.Lib.L1Prefix

/-- A conclusion `Q p` under the parameter prefix of Theorem 3.3 restricted to the L1 block. -/
def L1 (Q : M9.Params → Prop) : Prop :=
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m → Q p

lemma L1.and {Q Q' : M9.Params → Prop} (h : L1 Q) (h' : L1 Q') : L1 fun p => Q p ∧ Q' p := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  obtain ⟨ν', γ', hν', hγ', C', q', m', k'⟩ := h'
  refine ⟨min ν ν', min γ γ', lt_min hν hν', lt_min hγ hγ', fun x y z => max (C x y z) (C' x y z),
    fun t => max (q t) (q' t), fun t => max (m t) (m' t),
    fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ?_⟩
  exact ⟨k p hp h1 h2 h3 h4 (hpν.trans (min_le_left _ _)) (hpγ.trans (min_le_left _ _)) Cemp
      ((le_max_left _ _).trans hC) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm),
    k' p hp h1 h2 h3 h4 (hpν.trans (min_le_right _ _)) (hpγ.trans (min_le_right _ _)) Cemp
      ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)⟩

lemma L1.mono {Q Q' : M9.Params → Prop} (h : L1 Q) (hQ : ∀ p : M9.Params, p.Admissible → (∃ k : ℕ, p.qStar = k) → Q p → Q' p) :
    L1 Q' := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  exact ⟨ν, γ, hν, hγ, C, q, m, fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq' hqm hm =>
    hQ p hp h1 (k p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq' hqm hm)⟩

end QD.Lib.L1Prefix
