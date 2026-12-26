module

public import QD.Proofs.M8Square.Events
public import QD.Proofs.M8Square.GridEvents
public import QD.Proofs.M8Square.Hyp

/-!
# Lemma 13.10, item (1''): the concrete events of the grid

For a setting `X`, a grid `a` and the regularized families `W' i` of the stretches `[a_i, a_{i+1}]` (from
`exists_stretchStop`, one per stretch, all for the filtration `ℱ₂ = filt₂ P' ℱ'`):
* `gridC i` = the clauses at the start `a_i` along `W' i` (`clauseW_i a_i`): `E'_i = E_i ∩ gridC i`;
* `gridD i` = "stretch `i` ran to its end" and the clauses at its end `a_{i+1}⁻` (`clauseW_i a_{i+1}`);
* `gridL₀` = the clauses at the left side of `s₀` (input `Ĥ_{s₀}`, the selected upper solutions of `Ĥ_{s₀}`, the top order
  of the left side); `gridE₀ = initEvent ∩ gridL₀` (on `RL s₀` this is `UL s₀`, so `RR s₀`; `s₀` is a correction time, so the
  clauses at `s₀⁺` (`gridC 0`) are a different event, and `E'_0 = E_0 ∩ gridC 0` as for every `i`);
* `gridE = gridEvent gridE₀ gridC gridD`.
The events do **not** require a right branch at the grid points: a reached right side need not carry one for every `j`
(only the statement's `j`, through `gst`); `Setting.xval` falls back to the left value there.
`measurableSet_gridE`: `E_i ∈ ℱ₂ a_i`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.RegularStop

variable {d : Det} (X : Setting d)

/-- The regularized families of the stretches. -/
abbrev Fam (X : Setting d) : Type := ℕ → LatticeDirection d.M → ℝ≥0 → X.Ω → ℝ

/-- The clauses at the start of stretch `i`. -/
def gridC (W' : Fam X) (a : ℕ → ℝ≥0) (i : ℕ) : Set X.Ω :=
  {ω | clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (W' i) X.What X.Ytilde (a i) (a i) ω}

/-- Stretch `i` ran to its end, with the clauses at its end. -/
def gridD (W' : Fam X) (a : ℕ → ℝ≥0) (i : ℕ) : Set X.Ω :=
  {ω | clauseStop d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (W' i) X.What X.Ytilde (a i) (a (i + 1)) ω = a (i + 1)} ∩
    {ω | clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (W' i) X.What X.Ytilde (a i) (a (i + 1)) ω}

/-- The clauses at the left side of `s₀`: the input `Ĥ_{s₀}` (no correction before `s₀`), its selected upper solutions as
the initial trace fields, the top order of the left side of `s₀`. -/
def gridL₀ : Set X.Ω :=
  {ω | M8.StopClausesAt d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (hatPath d.S X.What ω d.s₀)
    (fun j => branchSel d.S d.s₀ (M8.param d.E d.ℓ j) (hatPath d.S X.What ω d.s₀)) d.s₀ (hatPath d.S X.What ω d.s₀)
    (M8.qMax d.qStar (M8.correctionsFrom d.ℓ d.ℓin d.s₀))}

/-- The start event: the measurable initialization and the clauses at the left side of `s₀` (`a`, `W'` unused: the start
event does not depend on the stretches). -/
def gridE₀ (_W' : Fam X) (_a : ℕ → ℝ≥0) : Set X.Ω :=
  initEvent d.c d.𝒬 d.Cpr d.qin d.μ₀ d.E d.ℓ d.ℓin d.Λobs X.What ∩ gridL₀ X

/-- The events of the grid. -/
def gridE (W' : Fam X) (a : ℕ → ℝ≥0) : ℕ → Set X.Ω :=
  gridEvent (gridE₀ X W' a) (gridC X W' a) (gridD X W' a)

lemma gridE_subset_init (W' : Fam X) (a : ℕ → ℝ≥0) :
    ∀ i, gridE X W' a i ⊆ initEvent d.c d.𝒬 d.Cpr d.qin d.μ₀ d.E d.ℓ d.ℓin d.Λobs X.What
  | 0 => fun _ h => h.1
  | i + 1 => fun _ h => gridE_subset_init W' a i h.1.1

/-- The inserted corrections of a setting are Hermitian. -/
lemma Setting.hYH : ∀ ω s, M8.IsCorrectionTime d.ℓ d.ℓin s → (X.Ytilde ω s).IsHermitian :=
  fun ω _ hs => isHermitian_Ytilde (X.hrule ω) hs

/-- The constant of a stretch is known at its start, for `ℱ₂`. -/
lemma Setting.measurable_corrConst (hL : 1 ≤ d.ℓin) (hLℓ : d.ℓin ≤ d.ℓ) (s : ℝ≥0) :
    Measurable[filt₂ X.P' X.ℱ' s] (corrConst (walkMatrix d.c d.Λ) d.ℓ d.ℓin X.What X.Ytilde s) :=
  (QD.Lib.M8Stretch.measurable_corrConst (Hh := hatPath (walkMatrix d.c d.Λ) X.What) X.ℱ' hL hLℓ X.hY s).mono
    (le_filt₂ X.P' X.ℱ' s) le_rfl

/-- `Ĥ_{s₀}` is known at every time after `s₀`, for `ℱ₂`. -/
lemma Setting.measurable_hat_start {t : ℝ≥0} (ht : d.s₀ ≤ t) :
    Measurable[filt₂ X.P' X.ℱ' t] fun ω => hatPath (walkMatrix d.c d.Λ) X.What ω d.s₀ := by
  have hle : d.s₀.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 ht
  exact measurable_hermitianBM _ fun i =>
    ((X.hLaw.2.1.2.2.2.1 i _).mono (X.ℱ'.mono hle) le_rfl).mono (le_filt₂ X.P' X.ℱ' t) le_rfl

/-- The clauses at the left side of `s₀` are known at every time after `s₀`. -/
lemma measurableSet_gridL₀ (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hbox : IsBox d.Λ) (hM : 0 < d.M)
    (hℓ : 0 < d.ℓ) (hL : 1 ≤ d.ℓin) {t : ℝ≥0} (ht : d.s₀ ≤ t) :
    MeasurableSet[filt₂ X.P' X.ℱ' t] (gridL₀ X) := by
  have hs0 : 0 ≤ d.s₀ := startTime_nonneg hL
  have hs1 : d.s₀ < 1 := by
    change M8.startTime d.ℓin < 1
    unfold M8.startTime
    linarith [Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-2 : ℝ)]
  let _ : MeasurableSpace X.Ω := filt₂ X.P' X.ℱ' t
  have hH₀m : Measurable fun ω => hatPath d.S X.What ω d.s₀ := X.measurable_hat_start ht
  have hH₀H : ∀ ω, (hatPath d.S X.What ω d.s₀).IsHermitian := fun ω => isHermitian_hermitianBM _ X.What _ ω
  have e : gridL₀ X = {ω | ∀ u ∈ Set.Icc d.s₀ d.s₀, M8.StopClausesAt d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar
      (hatPath d.S X.What ω d.s₀) (fun j => branchSel d.S d.s₀ (M8.param d.E d.ℓ j) (hatPath d.S X.What ω d.s₀)) u
      (hatPath d.S X.What ω d.s₀) (M8.qMax d.qStar (M8.correctionsFrom d.ℓ d.ℓin d.s₀))} := by
    ext ω
    simp only [gridL₀, Set.mem_ofPred_eq, Set.Icc_self, Set.mem_singleton_iff, forall_eq]
  rw [e]
  exact QD.Lib.ClauseSetOpen.measurableSet_forall_stopClauses hstab hD.hc0 hD.hc1 hbox hD.hcond hD.hdeg hM d.𝒬 d.E
    d.μ hℓ (zero_lt_one.trans_le hL) d.qpol d.qStar _ hs0 hs1 hH₀m
    (fun j => measurable_branchSel hstab hD.hc0 hD.hc1 hbox hD.hcond hD.hdeg hM ⟨hs0, hs1.le⟩ hH₀m hH₀H)
    (fun _ _ => hH₀m) (fun _ => continuousOn_const) fun _ ω => hH₀H ω

/-- **The events of the grid are known at the grid times.** -/
theorem measurableSet_gridE (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hbox : IsBox d.Λ) (hM : 0 < d.M)
    (hℓ : 0 < d.ℓ) (hL : 1 ≤ d.ℓin) (hLℓ : d.ℓin ≤ d.ℓ) (hη : ∀ j, 0 < M8.eta d.ℓ j) {W' : Fam X}
    (hW'm : ∀ i k t, Measurable[filt₂ X.P' X.ℱ' t] (W' i k t)) (hW'c : ∀ i ω k, Continuous fun t => W' i k t ω)
    {a : ℕ → ℝ≥0} (ha : Monotone a) (hs0 : ∀ i, d.s₀ ≤ a i) (ha1 : ∀ i, (a i : ℝ) < 1) :
    ∀ i, MeasurableSet[filt₂ X.P' X.ℱ' (a i)] (gridE X W' a i) := by
  have hC : ∀ i, MeasurableSet[filt₂ X.P' X.ℱ' (a i)] (gridC X W' a i) := fun i =>
    measurableSet_clauseW hstab hD.hc0 hD.hc1 hbox hD.hcond hD.hdeg hM d.𝒬 d.E d.μ hℓ hL d.qpol d.qStar le_rfl le_rfl
      (ha1 i) (hs0 i) (hW'm i) (hW'c i) (X.measurable_corrConst hL hLℓ (a i)) X.hYH
  have hDm : ∀ i, MeasurableSet[filt₂ X.P' X.ℱ' (a (i + 1))] (gridD X W' a i) := fun i =>
    (measurableSet_clauseStop_eq hstab hD.hc0 hD.hc1 hbox hD.hcond hD.hdeg hM d.𝒬 d.E d.μ hℓ hL d.qpol d.qStar
      (ha (Nat.le_succ i)) (ha1 (i + 1)) le_rfl (hs0 i) (hW'm i) (hW'c i) (X.measurable_corrConst hL hLℓ (a i))
      X.hYH).inter
    (measurableSet_clauseW hstab hD.hc0 hD.hc1 hbox hD.hcond hD.hdeg hM d.𝒬 d.E d.μ hℓ hL d.qpol d.qStar
      (NNReal.coe_le_coe.2 (ha (Nat.le_succ i))) le_rfl (ha1 (i + 1)) (hs0 i) (hW'm i) (hW'c i)
      (X.measurable_corrConst hL hLℓ (a i)) X.hYH)
  have h0 : MeasurableSet[filt₂ X.P' X.ℱ' (a 0)] (gridE₀ X W' a) :=
    (measurableSet_initEvent (m := filt₂ X.P' X.ℱ' (a 0)) d.c d.𝒬 d.Cpr d.qin d.μ₀ d.E d.ℓ d.ℓin d.Λobs hη
      (X.measurable_hat_start (hs0 0))).inter (measurableSet_gridL₀ X hstab hD hbox hM hℓ hL (hs0 0))
  exact measurableSet_gridEvent ha h0 hC hDm

end QD.M8Square
