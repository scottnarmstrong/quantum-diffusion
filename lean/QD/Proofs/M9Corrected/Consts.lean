module

public import QD.Defs.M9.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The constants of Lemma 14.16

The bound `A = (6 + max |a| |b|)/4 < 2` of the energies of `I_j` (the interval `[-A, A]` of Lemma 14.6,
Proposition 11.1, Proposition 11.6 and of the bound `|E| ≤ A` of Lemma 14.12), and the consequences of the admissibility of
the parameters used in the proof (§14.1).
-/

@[expose] public section

namespace QD.M9Corrected

/-- The bound `A` of the energies. -/
lemma A_facts {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    0 ≤ max |a| |b| ∧ max |a| |b| < 2 ∧ (6 + max |a| |b|) / 4 < 2 ∧ 0 < (6 + max |a| |b|) / 4 ∧
      -2 < -((6 + max |a| |b|) / 4) ∧ -((6 + max |a| |b|) / 4) ≤ (6 + max |a| |b|) / 4 ∧
      0 < 4 - ((6 + max |a| |b|) / 4) ^ 2 ∧ 0 < √(4 - ((6 + max |a| |b|) / 4) ^ 2) / 2 ∧
      √(4 - ((6 + max |a| |b|) / 4) ^ 2) / 2 ≤ 1 ∧ 0 < 1 / 2 - max |a| |b| / 4 := by
  have hmx2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hmx0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hA2 : (6 + max |a| |b|) / 4 < 2 := by linarith
  have hK : 0 < 4 - ((6 + max |a| |b|) / 4) ^ 2 := by
    have := sq_lt_sq' (by linarith) hA2
    linarith
  have hs : √(4 - ((6 + max |a| |b|) / 4) ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [sq_nonneg ((6 + max |a| |b|) / 4)]⟩
  exact ⟨hmx0, hmx2, hA2, by linarith, by linarith, by linarith, hK, by positivity, by linarith, by linarith⟩

/-- The consequences of the admissibility of `p` used in the proof. -/
lemma adm_facts {p : M9.Params} (hp : p.Admissible) {k kq : ℕ} (hk : p.qStar = k) (hkq : p.q₀ = kq)
    (hk15 : (10 : ℝ) ^ 15 ≤ p.qStar) :
    1000 ≤ p.B ∧ 0 < p.γ₃ ∧ 0 < p.ν₀ ∧ p.ν₀ ≤ 10 ^ (-16 : ℝ) ∧ p.ν₀ ≤ 1 / 100 ∧ p.ν₀ ≤ 10 ^ (-16 : ℤ) ∧
      (10 : ℝ) ^ (8 : ℕ) < 10 ^ (-6 : ℤ) * k ∧ (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq ∧ 0 < p.q₀ := by
  obtain ⟨hν0, hν16, -, hb₃, hq0big, -, -, -, -, -, -, -, hBbig, hγ₄, hγ₄'⟩ := hp
  have hB1000 : 1000 ≤ p.B := by
    have : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBbig
    linarith
  have hγ₃ : 0 < p.γ₃ := by
    have := hγ₄'.trans_le (min_le_left _ _)
    linarith
  have h16 : (10 : ℝ) ^ (-16 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k : ℝ) ≤ max p.qStar p.m := hk ▸ le_max_left _ _
  refine ⟨hB1000, hγ₃, hν0, h16 ▸ hν16, hν16.trans (by norm_num), hν16, ?_, ?_, by linarith⟩
  · have : (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 := by norm_num
    rw [this]
    rw [hk] at hk15
    linarith
  · rw [← hkq]
    linarith

end QD.M9Corrected
