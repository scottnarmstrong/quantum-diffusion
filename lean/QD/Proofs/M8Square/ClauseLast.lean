module

public import QD.Proofs.M8Square.ClausePath

/-!
# Lemma 13.10: the clause stop of one stretch and the last reached side (G1'-c, second part)

§13.2. `clauseStop … a b` is the first failure on `[a, b]` of `clauseW` (the clauses along the
regularized path, `ClausePath.lean`). Off the null set, on initialized samples whose right side of `a` is reached:
`clauseStop` is the `τ` of `last_stretch` (`clauseStop_facts`), so the last reached side below a target of the stretch has time
`min s τ` and input `Ĥ + C` there (`last_clauseStop`), and the reached right sides of the stretch are those before `τ`
(`rr_iff_lt_clauseStop`), which bounds the stop `σ` of `exists_stretchStop` from below (`clauseStop_le_of_reached`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

/-- The stop of the stretch `[a, b]`: the first failure of the clauses along the regularized path. -/
noncomputable def clauseStop (c : Cond) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ)
    (W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a b : ℝ≥0) :
    Ω → ℝ≥0 :=
  firstFail a b fun u ω => clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω

variable {ℓ ℓin : ℝ} {W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The clauses along the regularized path hold on a relatively open set of times of `[a, b]`. -/
lemma clauseW_open (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ)
    (hℓ : 0 < ℓ) (hL : 1 ≤ ℓin) (qpol qstar : ℕ) {a b : ℝ≥0} (hb : (b : ℝ) < 1)
    (hW'c : ∀ ω i, Continuous fun t => W' i t ω) (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    (ω : Ω) : ∃ U : Set ℝ≥0, IsOpen U ∧
      ∀ u ∈ Icc a b, (clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω ↔ u ∈ U) :=
  clauses_open hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ (zero_lt_one.trans_le hL) qpol qstar _ hb _ _
    (continuous_clausePath hW'c ω).continuousOn fun u => isHermitian_clausePath hL hYH u ω

variable {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
  {g₀ : Ω → ℕ → Λ → ℂ}

/-- **The stop of the stretch is the `τ` of `last_stretch`**: off the null set, on initialized samples, the clauses of the
stretch hold before it and fail at it if it is before `b`. -/
theorem clauseStop_facts (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hℓ : 0 < ℓ)
    (hL : 1 ≤ ℓin) {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ) < 1)
    (hW'c : ∀ ω i, Continuous fun t => W' i t ω) (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    {ω : Ω} (hoff : ∀ i t, W' i t ω = What i t ω)
    (hRL : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (hatPath (walkMatrix c Λ) What ω)
      (Ytilde ω) (g₀ ω) (M8.startTime ℓin)) :
    let τ := clauseStop c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a b ω
    (a : ℝ) ≤ τ ∧ (τ : ℝ) ≤ b ∧
      (∀ u : ℝ, (a : ℝ) ≤ u → u < τ →
        clauseAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) (g₀ ω) a u) ∧
      ((τ : ℝ) < b →
        ¬ clauseAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) (g₀ ω) a τ) := by
  intro τ
  have hiff := clauseW_iff (W' := W') (sa := (a : ℝ)) hstab hc0 hc1 hbox hc hdeg hM hL hoff hRL
  refine ⟨NNReal.coe_le_coe.2 (le_firstFail hab ω), NNReal.coe_le_coe.2 (firstFail_le ω), fun u hau hut => ?_,
    fun hτb => ?_⟩
  · have hu0 : 0 ≤ u := a.2.trans hau
    have h := holds_of_lt_firstFail (C := fun u ω => clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω)
      (u := u.toNNReal) (Real.le_toNNReal_iff_coe_le hu0 |>.2 hau) (Real.toNNReal_lt_iff_lt_coe hu0 |>.2 hut)
    rw [Real.coe_toNNReal _ hu0] at h
    exact (hiff u).1 h
  · rw [← hiff]
    exact not_holds_firstFail (clauseW_open hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hL qpol qstar hb hW'c hYH)
      (NNReal.coe_lt_coe.1 hτb)

end QD.M8Square
