module

public import QD.Proofs.M8Square.ClauseStop
public import QD.Proofs.M8Square.StretchSide
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.BranchSel

/-!
# Lemma 13.10: the clause stop of one stretch along the regularized path (G1'-c, first part)

§13.2. On the stretch from `s_a`, the clauses are checked along `Ĥ_u + C` (`clauseAt`). `Ĥ` is
continuous only almost surely, so the stop is taken along the regularized family `W'` of `exists_stretchStop` (continuous for
every `ω`, equal to `Ŵ` off a null set): `clausePath u ω = hermitianBM S W' u ω + corrConst … s_a ω`, with the initial data of
`hermitianBM S W' s₀` and its upper solutions `branchSel` (measurable, unlike the statement's `g₀`). `clauseW` is the resulting
clause predicate: its first failure is a stopping time (`isStoppingTime_clauseW`), and off the null set on initialized samples
it is `clauseAt` (`clauseW_iff`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

/-- The input `Ĥ_u + C` of the stretch from `s_a` along the regularized family `W'`. -/
noncomputable def clausePath (S : Matrix Λ Λ ℝ) (ℓ ℓin : ℝ) (W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa u : ℝ) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  hermitianBM S W' u.toNNReal ω + corrConst S ℓ ℓin What Ytilde sa ω

/-- The clauses of the stop of the stretch from `s_a` at `u` along `clausePath`, with the initial data of `W'`. -/
def clauseW (c : Cond) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ) (W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa u : ℝ) (ω : Ω) : Prop :=
  M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω)
    (fun j => branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
      (hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω)) u
    (clausePath (walkMatrix c Λ) ℓ ℓin W' What Ytilde sa u ω) (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa))

variable {S : Matrix Λ Λ ℝ} {ℓ ℓin : ℝ} {W' What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
  {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sa : ℝ}

lemma continuous_hermitianBM_comp (hW'c : ∀ ω i, Continuous fun t => W' i t ω) (ω : Ω) :
    Continuous fun u : ℝ => hermitianBM S W' u.toNNReal ω :=
  continuous_finsetSum _ fun _ _ =>
    (Complex.continuous_ofReal.comp ((hW'c ω _).comp continuous_real_toNNReal)).smul continuous_const

lemma continuous_clausePath (hW'c : ∀ ω i, Continuous fun t => W' i t ω) (ω : Ω) :
    Continuous fun u => clausePath S ℓ ℓin W' What Ytilde sa u ω :=
  (continuous_hermitianBM_comp hW'c ω).add continuous_const

lemma isHermitian_clausePath (hL : 1 ≤ ℓin) (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) (u : ℝ)
    (ω : Ω) : (clausePath S ℓ ℓin W' What Ytilde sa u ω).IsHermitian :=
  (isHermitian_hermitianBM S W' _ ω).add ((isHermitian_comparisonPath hL
    (fun _ => isHermitian_hermitianBM S What _ ω) (hYH ω) sa).sub (isHermitian_hermitianBM S What _ ω))

lemma clausePath_eq {ω : Ω} (hoff : ∀ i t, W' i t ω = What i t ω) (u : ℝ) :
    clausePath S ℓ ℓin W' What Ytilde sa u ω = hatPath S What ω u +
      (M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) sa - hatPath S What ω sa) := by
  simp only [clausePath, corrConst, hatPath]
  congr 1
  simp only [hermitianBM, hoff]

lemma measurable_clausePath {mΩ : MeasurableSpace Ω} {ℱ₂ : Filtration ℝ≥0 mΩ} {sa' t : ℝ≥0}
    (hW'm : ∀ i t, Measurable[ℱ₂ t] (W' i t)) (hK : Measurable[ℱ₂ sa'] (corrConst S ℓ ℓin What Ytilde sa))
    (hst : sa' ≤ t) {u : ℝ} (hut : u ≤ t) : Measurable[ℱ₂ t] (clausePath S ℓ ℓin W' What Ytilde sa u) := by
  have h1 : Measurable[ℱ₂ t] fun ω => hermitianBM S W' u.toNNReal ω :=
    measurable_hermitianBM S fun i => (hW'm i _).mono (ℱ₂.mono (Real.toNNReal_le_iff_le_coe.2 hut)) le_rfl
  have h2 := hK.mono (ℱ₂.mono hst) le_rfl
  refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ₂ t) _ fun a b => ?_
  exact (@Measurable.eval_matrix _ _ ℂ _ Ω (ℱ₂ t) a b _ h1).add (@Measurable.eval_matrix _ _ ℂ _ Ω (ℱ₂ t) a b _ h2)

/-- The clauses only read the trace fields `g₀ j` with `j ≤ j_fin`. -/
lemma stopClausesAt_congr {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E μ : ℝ} {qpol qstar qmax : ℕ}
    {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g₀' : ℕ → Λ → ℂ} {t : ℝ} (h : ∀ j ≤ M8.jFin ℓ ℓin, g₀ j = g₀' j) :
    M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H qmax ↔ M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀' t H qmax := by
  unfold M8.StopClausesAt
  exact forall₂_congr fun j hj => by rw [h j hj]

/-- **Off the null set, on initialized samples, `clauseW` is `clauseAt`.** -/
theorem clauseW_iff (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ} {g₀ : Ω → ℕ → Λ → ℂ} {ω : Ω}
    (hoff : ∀ i t, W' i t ω = What i t ω)
    (hRL : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (hatPath (walkMatrix c Λ) What ω)
      (Ytilde ω) (g₀ ω) (M8.startTime ℓin)) (u : ℝ) :
    clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde sa u ω ↔
      clauseAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) (g₀ ω) sa u := by
  have hH₀ : hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω =
      hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) := by
    simp only [hatPath, hermitianBM, hoff]
  have hs0 : 0 ≤ M8.startTime ℓin := startTime_nonneg hL
  have hs1 : M8.startTime ℓin ≤ 1 := by
    unfold M8.startTime
    linarith [Real.rpow_nonneg (zero_le_one.trans hL) (-2 : ℝ)]
  rw [clauseW, clauseAt, clausePath_eq hoff, hH₀]
  refine stopClausesAt_congr fun j hj => ?_
  exact branchSel_eq hstab hc0 hc1 hbox hc hdeg hM (isHermitian_hermitianBM _ What _ ω) hs0 hs1 (Or.inl (hRL.2.1 j hj))

/-- **The first failure of `clauseW` on a stretch is a stopping time.** -/
theorem isStoppingTime_clauseW (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) (hℓ : 0 < ℓ) (hL : 1 ≤ ℓin) (qpol qstar : ℕ) {mΩ : MeasurableSpace Ω}
    {ℱ₂ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ) < 1) (hs0a : M8.startTime ℓin ≤ a)
    (hW'm : ∀ i t, Measurable[ℱ₂ t] (W' i t)) (hW'c : ∀ ω i, Continuous fun t => W' i t ω)
    (hK : Measurable[ℱ₂ a] (corrConst (walkMatrix c Λ) ℓ ℓin What Ytilde a))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) :
    IsStoppingTime ℱ₂ fun ω =>
      (firstFail a b (fun u ω => clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde a u ω) ω : WithTop ℝ≥0) := by
  have hs0 : 0 ≤ M8.startTime ℓin := startTime_nonneg hL
  have hs1 : M8.startTime ℓin ≤ 1 := by
    unfold M8.startTime
    linarith [Real.rpow_nonneg (zero_le_one.trans hL) (-2 : ℝ)]
  have hH₀m : Measurable[ℱ₂ a] fun ω => hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω :=
    measurable_hermitianBM _ fun i => (hW'm i _).mono (ℱ₂.mono (Real.toNNReal_le_iff_le_coe.2 hs0a)) le_rfl
  have hH₀H : ∀ ω, (hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω).IsHermitian := fun ω =>
    isHermitian_hermitianBM _ W' _ ω
  exact isStoppingTime_clauses hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ (zero_lt_one.trans_le hL) qpol qstar _ hab hb hH₀m
    (fun j => @measurable_branchSel _ _ hstab cstar hc0 hc1 hbox c hc hdeg hM _ ⟨hs0, hs1⟩ _ Ω (ℱ₂ a) _ hH₀m hH₀H)
    (fun t u hau hut => measurable_clausePath hW'm hK (NNReal.coe_le_coe.1 (hau.trans hut)) hut)
    (fun ω => (continuous_clausePath hW'c ω).continuousOn) fun u ω => isHermitian_clausePath hL hYH u ω

end QD.M8Square
