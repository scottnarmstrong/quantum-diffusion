module

public import QD.Proofs.Propagation.Intervals
public import QD.Proofs.Propagation.Exponents
public import QD.Defs.Model.Semicircle
public import QD.Lib.M8TailShared

/-!
# Proposition 11.1: the block changes on the whole interval

"Summation of Proposition 11.5 (a) from `s_J` gives a bound `CJ^{0.00003}h(s_J)^{-1/2}` on the
change of each block". From (a) of `QD.FContinuation.Stmt` on every doubling interval up to the stop, every block of `G` changes
between `s_J ≤ s₁ ≤ s₂ ≤ σ` by at most `5J^{0.00003}h(s₁)^{-1/2}`, hence (for large `J`) by at most `J^{0.00004}h(s₁)^{-1/2}` and
by at most `J^{-1/4}` (the additional clauses of `QD.Propagation.Stmt`).
-/

@[expose] public section

open scoped NNReal

open QD.Lib.M8TailShared

namespace QD.Propagation

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {M : ℕ}

omit [Fintype Λ] [DecidableEq Λ] in
lemma block_add (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (A + B) x y = block A x y + block B x y := rfl

omit [Fintype Λ] [DecidableEq Λ] in
/-- **Summed block changes.** If every block changes by at most `c h(s_a)^{-1/2}` on each doubling interval `[s_a, s_b]` up to
`σ` (the form of Proposition 11.5 (a)), then it changes by at most `5c h(s₁)^{-1/2}` between `s_J ≤ s₁ ≤ s₂ ≤ σ`. -/
theorem block_change_le {η c : ℝ} {sJ sF σ : ℝ≥0} (G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hc : 0 ≤ c)
    (hF : 0 < 1 - (sF : ℝ) + η) (hJσ : sJ ≤ σ) (hσ : σ ≤ sF)
    (ha : ∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF →
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
      ∀ s₁ s₂ : ℝ≥0, sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sb → s₂ ≤ σ → ∀ x y : Λ,
        matOpNorm (block (G s₂ - G s₁) x y) ≤ c * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ))) :
    ∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ σ → ∀ x y : Λ,
      matOpNorm (block (G s₂ - G s₁) x y) ≤ 5 * c * heightLength (1 - (s₁ : ℝ)) η ^ (-(1 / 2 : ℝ)) := by
  intro s₁ s₂ h1 h12 h2 x y
  set hJ := heightLength (1 - (sJ : ℝ)) η with hhJ
  let d : ℝ → ℝ → ℝ := fun a b => matOpNorm (block (G b.toNNReal - G a.toNNReal) x y)
  have hσF : (σ : ℝ) ≤ sF := hσ
  have hJpos : 0 < 1 - (sJ : ℝ) + η := by
    have : (sJ : ℝ) ≤ sF := hJσ.trans hσ
    linarith
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  have htri : ∀ a b e : ℝ, a ≤ b → b ≤ e → e ≤ σ → d a e ≤ d a b + d b e := by
    intro a b e _ _ _
    have : G e.toNNReal - G a.toNNReal = (G b.toNNReal - G a.toNNReal) + (G e.toNNReal - G b.toNNReal) := by abel
    simp only [d]
    rw [this, block_add]
    exact matOpNorm_add_le' _ _
  have hstep : ∀ k a b, dTime η hJ k ≤ a → a ≤ b → b ≤ dTime η hJ (k + 1) → b ≤ σ →
      d a b ≤ c * ((2 : ℝ) ^ k * hJ) ^ (-(1 / 2 : ℝ)) := by
    intro k a b hka hab hbk hbσ
    obtain ⟨hsa, hJsa, hsbF, hsb, hha, hhb⟩ := doubling_interval (η := η) hF (hJσ.trans hσ) k
    set sa : ℝ≥0 := (dTime η hJ k).toNNReal
    set sb : ℝ≥0 := min (dTime η hJ (k + 1)).toNNReal sF
    have ha0 : 0 ≤ a := le_trans (by rw [← hsa]; exact sa.2) hka
    have hb0 : 0 ≤ b := ha0.trans hab
    have hsa1 : sa ≤ a.toNNReal := by
      rw [← NNReal.coe_le_coe, hsa, Real.coe_toNNReal _ ha0]
      exact hka
    have hab' : a.toNNReal ≤ b.toNNReal := Real.toNNReal_le_toNNReal hab
    have hbsb : b.toNNReal ≤ sb := by
      rw [← NNReal.coe_le_coe, hsb, Real.coe_toNNReal _ hb0]
      exact le_min hbk (hbσ.trans hσF)
    have hbσ' : b.toNNReal ≤ σ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb0]
      exact hbσ
    have := ha k sa sb hJsa hsbF hha hhb a.toNNReal b.toNNReal hsa1 hab' hbsb hbσ' x y
    rw [hha] at this
    exact this
  have hmain := le_of_doubling_steps (sJ := sJ) (sF := sF) (σ := σ) hc hF hσF htri hstep s₁ s₂ h1 h12 h2
  simpa [d] using hmain

/-- **The additional block bounds.** For `J ≥ 8^{100000}`, a change of at most `5J^{0.00003}h(s₁)^{-1/2}` with `h(s₁) ≥ J/2` is at
most
`J^{0.00004}h(s₁)^{-1/2}` and at most `J^{-1/4}`. -/
theorem block_bounds_of_le {J h b : ℝ} (hJ : (8 : ℝ) ^ (100000 : ℕ) ≤ J) (hh : J / 2 ≤ h)
    (hb : b ≤ 5 * J ^ (0.00003 : ℝ) * h ^ (-(1 / 2 : ℝ))) :
    b ≤ J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) ∧ b ≤ J ^ (-(1 / 4 : ℝ)) := by
  have h16 : (16 : ℝ) ≤ J :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 8 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hJ
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by norm_num) h16
  have hh0 : 0 < h := lt_of_lt_of_le (half_pos hJ0) hh
  have h1 : b ≤ J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) :=
    hb.trans (mul_le_mul_of_nonneg_right (five_mul_le hJ) (Real.rpow_nonneg hh0.le _))
  exact ⟨h1, h1.trans (rpow_mul_le_quarter h16 hh)⟩

end QD.Propagation
