module

public import QD.Defs.M9.Parameters

/-!
# Library: admissible structural parameters exist

The statements that carry the prefix of Theorem 3.3 quantify over every admissible `p : M9.Params` above the
thresholds. A statement without that prefix in its conclusion (Lemma 15.6) has to choose one such `p`, with `C_emp`, in the
order of the paper.
-/

@[expose] public section

namespace QD.Lib.ParamsExist

/-- **Admissible structural parameters exist** below any caps on `ν₀` and `γ₂` and above any thresholds `Cemp₀`, `qStar₀`, `m₀`,
with integer orders. -/
lemma exists_admissible (ν₀max γ₂max : ℝ) (hν : 0 < ν₀max) (hγ : 0 < γ₂max) (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ) :
    ∃ p : M9.Params, p.Admissible ∧ (∃ k : ℕ, p.qStar = k) ∧ (∃ k : ℕ, p.m = k) ∧ (∃ k : ℕ, p.q₀ = k) ∧
      (∃ k : ℕ, p.qMid = k) ∧ p.ν₀ ≤ ν₀max ∧ p.γ₂ ≤ γ₂max ∧
      ∃ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp ∧ qStar₀ Cemp ≤ p.qStar ∧ p.qStar ≤ p.m ∧ m₀ p.qStar ≤ p.m := by
  obtain ⟨ν, hνd⟩ : ∃ t : ℝ, t = min ν₀max (10 ^ (-16 : ℤ)) := ⟨_, rfl⟩
  have hν0 : 0 < ν := hνd ▸ lt_min hν (by positivity)
  obtain ⟨b, hbd⟩ : ∃ t : ℝ, t = 10 ^ 3 / ν + 1 := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃d⟩ : ∃ t : ℝ, t = 26000 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨Cemp, hCd⟩ : ∃ t : ℝ, t = Cemp₀ ν b b₃ := ⟨_, rfl⟩
  obtain ⟨qS, hqS⟩ := exists_nat_ge (qStar₀ Cemp)
  obtain ⟨m, hm⟩ := exists_nat_ge (max (qS : ℝ) (m₀ qS))
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (10 ^ 13 * (1 + max (qS : ℝ) (m : ℝ)))
  obtain ⟨b₀, hb₀d⟩ : ∃ t : ℝ, t = 100 * b + 1 := ⟨_, rfl⟩
  obtain ⟨Bs, hBsd⟩ : ∃ t : ℝ, t = 4 * (10 ^ 6 * ((q₀ : ℝ) + 201)) + 100 := ⟨_, rfl⟩
  obtain ⟨b₄, hb₄d⟩ : ∃ t : ℝ, t = 10 ^ 7 * Bs + 1 := ⟨_, rfl⟩
  obtain ⟨b₅, hb₅d⟩ : ∃ t : ℝ, t = 100 * b₄ + 1 := ⟨_, rfl⟩
  obtain ⟨qM, hqM⟩ := exists_nat_ge (4 * ((q₀ : ℝ) + 210))
  obtain ⟨γ₁, hγ₁d⟩ : ∃ t : ℝ, t = 10 ^ (-6 : ℤ) * ν / 2 := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ t : ℝ, t = max (300 * 10 ^ 9 * (b₀ * b₅) * b₃)
      (max (1000 * b₃) (max (1000 * b₅) (100 * (Bs + 100) * ((qM : ℝ) + 100) / (γ₁ / 10 ^ 5)))) + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    have h3 : 0 ≤ 1000 * b₃ := by rw [hb₃d]; positivity
    have := h3.trans ((le_max_left _ _).trans (le_max_right (300 * 10 ^ 9 * (b₀ * b₅) * b₃)
      (max (1000 * b₃) (max (1000 * b₅) (100 * (Bs + 100) * ((qM : ℝ) + 100) / (γ₁ / 10 ^ 5))))))
    linarith only [this, hBd]
  obtain ⟨μ, hμd⟩ : ∃ t : ℝ, t = min ((1 / 10) * min γ₂max (min (1 / (10 * B)) 0.1) / 100) (10 ^ (-6 : ℤ) / 201) :=
    ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    have h1 : 0 < min γ₂max (min (1 / (10 * B)) 0.1) := lt_min hγ (lt_min (by positivity) (by norm_num))
    rw [hμd]
    exact lt_min (by positivity) (by positivity)
  have hγ₁0 : 0 < γ₁ := by rw [hγ₁d]; positivity
  refine ⟨M9.Params.mk ν b b₃ qS m q₀ b₀ b₄ b₅ qM γ₁ γ₂max B (μ / 2), ?_, ⟨qS, rfl⟩, ⟨m, rfl⟩, ⟨q₀, rfl⟩, ⟨qM, rfl⟩, hνd ▸ min_le_left _ _,
    le_rfl, Cemp, hCd ▸ le_rfl, hqS, (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  simp only [M9.Params.Admissible, M9.Params.Bs, M9.Params.B₀, M9.Params.b₁, M9.Params.γ, M9.Params.γ₃]
  refine ⟨hν0, hνd ▸ min_le_right _ _, ?_, ?_, hq₀, ?_, ?_, ?_, hqM, hγ₁0, ?_, hγ, ?_, half_pos hμ0, ?_⟩
  · linarith only [hbd]
  · linarith only [hb₃d]
  · linarith only [hb₀d]
  · linarith only [hb₄d, hBsd]
  · linarith only [hb₅d]
  · rw [hγ₁d]
    exact half_lt_self (mul_pos (zpow_pos (by norm_num) _) hν0)
  · rw [← hBsd]
    linarith only [hBd]
  · rw [← hμd]
    exact half_lt_self hμ0

end QD.Lib.ParamsExist
