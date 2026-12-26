module

public import QD.Proofs.M8Square.ClauseLast

/-!
# Lemma 13.10: the events of the chain are known at the grid times (G4'-c)

proof of Lemma 13.10 (the expectations are taken on events known at the start of each stretch). The clauses along
the regularized path at one time `u ∈ [a, t]` form an event of `ℱ_t` (`measurableSet_clauseW`), and so does
"the stretch `[a, b]` ran to its end", `{clauseStop = b}`, for `t ≥ b` (`measurableSet_clauseStop_eq`). With these,
`E'_i = (E_i ∩ {clauseW_i a_i}) \ N_i` and `E_{i+1} = E'_i ∩ {τ_i = a_{i+1}} ∩ {clauseW_i a_{i+1}}` are events of
`filt₂ a_i`, `filt₂ a_{i+1}` (null sets: `QD.Lib.RegularStop.measurableSet_filt₂_of_null`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.ClauseSetOpen

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {ℓ ℓin : ℝ}
  {W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **The clauses along the regularized path at one time `u ∈ [a, t]` form an event of `ℱ_t`.** -/
theorem measurableSet_clauseW (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) (hℓ : 0 < ℓ) (hL : 1 ≤ ℓin) (qpol qstar : ℕ) {ℱ₂ : Filtration ℝ≥0 mΩ}
    {a t : ℝ≥0} {u : ℝ} (hau : (a : ℝ) ≤ u) (hut : u ≤ t) (hu1 : u < 1) (hs0a : M8.startTime ℓin ≤ a)
    (hW'm : ∀ i t, Measurable[ℱ₂ t] (W' i t)) (hW'c : ∀ ω i, Continuous fun t => W' i t ω)
    (hK : Measurable[ℱ₂ a] (corrConst (walkMatrix c Λ) ℓ ℓin What Ytilde a))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) :
    MeasurableSet[ℱ₂ t] {ω | clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω} := by
  have hs0 : 0 ≤ M8.startTime ℓin := startTime_nonneg hL
  have hs1 : M8.startTime ℓin ≤ 1 := by
    unfold M8.startTime
    linarith [Real.rpow_nonneg (zero_le_one.trans hL) (-2 : ℝ)]
  have hat : a ≤ t := NNReal.coe_le_coe.1 (hau.trans hut)
  have hH₀m : Measurable[ℱ₂ t] fun ω => hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω :=
    measurable_hermitianBM _ fun i => (hW'm i _).mono (ℱ₂.mono ((Real.toNNReal_le_iff_le_coe.2 hs0a).trans hat)) le_rfl
  have hH₀H : ∀ ω, (hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω).IsHermitian := fun ω =>
    isHermitian_hermitianBM _ W' _ ω
  have e : {ω | clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω} = {ω | ∀ v ∈ Icc u u,
      clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a v ω} := by
    ext ω
    simp only [mem_ofPred_eq, Icc_self, mem_singleton_iff, forall_eq]
  rw [e]
  let _ : MeasurableSpace Ω := ℱ₂ t
  exact measurableSet_forall_stopClauses hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ (zero_lt_one.trans_le hL) qpol qstar _
    (a.2.trans hau) hu1 hH₀m
    (fun j => @measurable_branchSel _ _ hstab cstar hc0 hc1 hbox c hc hdeg hM _ ⟨hs0, hs1⟩ _ Ω (ℱ₂ t) _ hH₀m hH₀H)
    (fun v hv => measurable_clausePath hW'm hK hat (hv.2.trans hut))
    (fun ω => (continuous_clausePath hW'c ω).continuousOn) fun v ω => isHermitian_clausePath hL hYH v ω

/-- **"The stretch ran to its end" is an event of `ℱ_t` for `t ≥ b`.** -/
theorem measurableSet_clauseStop_eq (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) (hℓ : 0 < ℓ) (hL : 1 ≤ ℓin) (qpol qstar : ℕ) {ℱ₂ : Filtration ℝ≥0 mΩ}
    {a b t : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ) < 1) (hbt : b ≤ t) (hs0a : M8.startTime ℓin ≤ a)
    (hW'm : ∀ i t, Measurable[ℱ₂ t] (W' i t)) (hW'c : ∀ ω i, Continuous fun t => W' i t ω)
    (hK : Measurable[ℱ₂ a] (corrConst (walkMatrix c Λ) ℓ ℓin What Ytilde a))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) :
    MeasurableSet[ℱ₂ t] {ω | clauseStop c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a b ω = b} := by
  have hτ := isStoppingTime_clauseW hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hL qpol qstar hab hb hs0a hW'm hW'c hK hYH
  have e : {ω | clauseStop c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a b ω = b} =
      {ω | ((clauseStop c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a b ω : ℝ≥0) : WithTop ℝ≥0) = (b : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_inj]
  rw [e]
  exact ℱ₂.mono hbt _ (hτ.measurableSet_eq b)

end QD.M8Square
