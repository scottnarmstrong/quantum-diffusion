module

public import QD.Defs.M6.Initial
public import QD.Defs.M7.Continuation
public import QD.Lib.BranchRegularity.Margin
public import QD.Proofs.FContinuation.Heights
public import QD.Lib.CubeBox

/-!
# Proposition 11.5: the setting of the statement in the form used by the proof

§11 (the setting of §11) and. The cube of side `n ≥ 1` is a box (`QD.Lib.CubeBox`); the energies in
`[a, b] ⊂ (-2, 2)` keep a uniform margin `δ` in the stability condition and a uniform lower bound on `Im m_sc(E + i0)`
(`exists_margin`); the conditions `M6.IsInitialSetup` and the two cases of the parameters give `J ≥ 2`, `n ≥ 1`, `M ≤ J^{ν₀}`,
`0 ≤ η ≤ J^{-10}`, `η = 0` or `n^{-2} ≤ η`, and `Im z = η` on `U` (`setting_facts`).
-/

@[expose] public section

open QD.Lib.BranchRegularity

namespace QD.FContinuation

/-- **The margins on `[a, b]`.** For `-2 < a ≤ b < 2` there are `δ > 0` and `m > 0` with `E² < 4`,
`1/2 + δ ≤ ‖(m_sc(E)²)⁻¹ - 1/2‖` and `m ≤ Im m_sc(E + i0)` for every `E ∈ [a, b]`. -/
lemma exists_margin {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧ ∀ E ∈ Set.Icc a b, E ^ 2 < 4 ∧
      1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ ∧ m ≤ (mscBoundary E).im := by
  set K : ℝ := max (a ^ 2) (b ^ 2) with hK
  have hK4 : K < 4 := max_lt (by nlinarith) (by nlinarith)
  have hK0 : 0 ≤ K := le_max_of_le_left (sq_nonneg a)
  have hsq : ∀ E ∈ Set.Icc a b, E ^ 2 ≤ K := by
    intro E hE
    rcases le_or_gt 0 E with h | h
    · exact (pow_le_pow_left₀ h hE.2 2).trans (le_max_right _ _)
    · have : E ^ 2 ≤ a ^ 2 := by nlinarith [hE.1]
      exact this.trans (le_max_left _ _)
  have hq : (1 / 2 : ℝ) < √(9 / 4 - K / 2) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine ⟨√(9 / 4 - K / 2) - 1 / 2, √(4 - K) / 2, by linarith, by positivity, fun E hE => ?_⟩
  have hEK := hsq E hE
  have hE4 : E ^ 2 ≤ 4 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have e := norm_lam_sub_half_sq hE4
    have : √(9 / 4 - K / 2) ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg ((mscBoundary E * mscBoundary E)⁻¹ - 1 / 2)), e]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [mscBoundary_im]
    have : √(4 - K) ≤ √(4 - E ^ 2) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- **The setting facts.** From `M6.IsInitialSetup` and the two cases of the parameters. -/
lemma setting_facts {ν₀ J : ℝ} {n M : ℕ} (hset : M6.IsInitialSetup ν₀ J n M) {η : ℝ} {U : List ℂ}
    (hU : (η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) :
    2 ≤ J ∧ 0 < ν₀ ∧ ν₀ ≤ 10 ^ (-16 : ℝ) ∧ 1 ≤ n ∧ (M : ℝ) ≤ J ^ ν₀ ∧ Real.log (n + M) ≤ J ^ ν₀ ∧
      0 ≤ η ∧ η ≤ J ^ (-10 : ℝ) ∧ (η = 0 ∨ (n : ℝ) ^ (-2 : ℝ) ≤ η) ∧ (∀ z ∈ U, z.im = η) ∧
      (η = 0 → ∀ z ∈ U, ∀ z₂ ∈ U, z = z₂) := by
  obtain ⟨hJ2, hν0, hν1, hn, hmax⟩ := hset
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1 (by norm_num)) hn
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  refine ⟨hJ2, hν0, hν1, hn1', (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax, ?_⟩
  rcases hU with ⟨h0, E, rfl⟩ | ⟨hpos, ⟨hlen, η', h1, h2, hU', -⟩, hU⟩
  · refine ⟨h0.ge, h0 ▸ (Real.rpow_nonneg (by linarith) _), Or.inl h0, fun z hz => ?_, fun _ z hz z₂ hz₂ => ?_⟩
    · rw [List.mem_singleton.1 hz, h0, Complex.ofReal_im]
    · rw [List.mem_singleton.1 hz, List.mem_singleton.1 hz₂]
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∈ U := by
      rcases hlen with h | h <;> exact List.exists_mem_of_length_pos (by omega)
    have e : η' = η := (hU' z₀ hz₀).symm.trans (hU z₀ hz₀)
    subst e
    exact ⟨hpos.le, h2, Or.inr h1, hU, fun h => absurd h hpos.ne'⟩

end QD.FContinuation
