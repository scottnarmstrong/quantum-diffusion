module

public import QD.Defs.M9.Parameters

/-!
# Lemma 14.20: the common quantifier prefix of the statements of §14

The statements Lemma 14.19, Lemma 14.16, Lemma 14.9, Lemma 14.17, Lemma 14.18 and Lemma 14.20 share one
prefix: the energy window `[a, b]`, the conductance floor `c_*`, the constants `C_pr, C_bulk` above thresholds, the caps
`ν₀max, γ₂max`, the thresholds `C_emp₀, q_*₀, m₀`, the parameters `p` and `C_emp`. `QD.Lib.M9FullCore.M9Prefix T` is that prefix
followed by `T`; prefixes combine (`M9Prefix.and`) by taking maxima of the thresholds and minima of the caps.
-/

@[expose] public section

namespace QD.Lib.M9FullCore

/-- The common prefix of the statements of §14, followed by `T`. -/
def M9Prefix (T : ℝ → ℝ → ℝ → ℝ → ℝ → M9.Params → ℝ → Prop) : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  T a b cstar Cpr Cbulk p Cemp

/-- The standing facts available after the prefix. -/
def PrefixFacts (a b cstar Cpr Cbulk : ℝ) (p : M9.Params) (Cemp : ℝ) : Prop :=
  -2 < a ∧ a ≤ b ∧ b < 2 ∧ 0 < cstar ∧ cstar ≤ 1 / 12 ∧ 1 ≤ Cpr ∧ 1 ≤ Cbulk ∧ p.Admissible ∧
    (∃ k : ℕ, p.qStar = k) ∧ (∃ k : ℕ, p.m = k) ∧ (∃ k : ℕ, p.q₀ = k) ∧ (∃ k : ℕ, p.qMid = k) ∧
    p.qStar ≤ p.m ∧ 1 ≤ Cemp

lemma M9Prefix.and {T₁ T₂ : ℝ → ℝ → ℝ → ℝ → ℝ → M9.Params → ℝ → Prop} (h₁ : M9Prefix T₁) (h₂ : M9Prefix T₂) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp => T₁ a b cstar Cpr Cbulk p Cemp ∧ T₂ a b cstar Cpr Cbulk p Cemp := by
  intro a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₁, Cbulk₁, h₁⟩ := h₁ a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₂, Cbulk₂, h₂⟩ := h₂ a b ha hab hb cstar hc0 hc1
  refine ⟨max Cpr₁ Cpr₂, max Cbulk₁ Cbulk₂, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, E₁, q₁, m₁, h₁⟩ := h₁ Cpr Cbulk (le_of_max_le_left hCpr) (le_of_max_le_left hCbulk)
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, E₂, q₂, m₂, h₂⟩ := h₂ Cpr Cbulk (le_of_max_le_right hCpr) (le_of_max_le_right hCbulk)
  refine ⟨min ν₁ ν₂, min γ₁ γ₂, lt_min hν₁ hν₂, lt_min hγ₁ hγ₂, fun ν b b₃ => max (E₁ ν b b₃) (E₂ ν b b₃),
    fun C => max (q₁ C) (q₂ C), fun q => max (m₁ q) (m₂ q), fun p hp k1 k2 k3 k4 hν hγ Cemp hE hq hqm hm => ?_⟩
  exact ⟨h₁ p hp k1 k2 k3 k4 (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp (le_of_max_le_left hE)
      ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm),
    h₂ p hp k1 k2 k3 k4 (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) Cemp (le_of_max_le_right hE)
      ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)⟩

lemma M9Prefix.mono {T T' : ℝ → ℝ → ℝ → ℝ → ℝ → M9.Params → ℝ → Prop}
    (himp : ∀ a b cstar Cpr Cbulk p Cemp, PrefixFacts a b cstar Cpr Cbulk p Cemp →
      T a b cstar Cpr Cbulk p Cemp → T' a b cstar Cpr Cbulk p Cemp) (h : M9Prefix T) : M9Prefix T' := by
  intro a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₀, Cbulk₀, h⟩ := h a b ha hab hb cstar hc0 hc1
  refine ⟨max Cpr₀ 1, max Cbulk₀ 1, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν, γ, hν, hγ, E₀, q₀, m₀, h⟩ := h Cpr Cbulk (le_of_max_le_left hCpr) (le_of_max_le_left hCbulk)
  refine ⟨ν, γ, hν, hγ, fun ν b b₃ => max (E₀ ν b b₃) 1, q₀, m₀,
    fun p hp k1 k2 k3 k4 hν' hγ' Cemp hE hq hqm hm => ?_⟩
  exact himp a b cstar Cpr Cbulk p Cemp ⟨ha, hab, hb, hc0, hc1, le_of_max_le_right hCpr, le_of_max_le_right hCbulk, hp,
    k1, k2, k3, k4, hqm, le_of_max_le_right hE⟩ (h p hp k1 k2 k3 k4 hν' hγ' Cemp (le_of_max_le_left hE) hq hqm hm)

end QD.Lib.M9FullCore
