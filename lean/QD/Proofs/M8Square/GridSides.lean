module

public import QD.Proofs.M8Square.GridBuild

/-!
# Lemma 13.10, item (1''): the events of the grid are the reached sides

On initialized samples (`RL s₀`) off the null set `N₀`, for the concrete grid of a `GridData`:
* `mem_gridE_zero_iff`: `E_0 = initEvent ∩ gridL₀` is `RR s₀` (`RL s₀` carries the initialization, and on it `gridL₀` is the
  left clauses at `s₀`, `UL s₀`: `comparisonPathLeft s₀ = Ĥ_{s₀}`, the selected upper solutions are the `g₀`);
* per stretch `i < K`, with `τ_i` the clause stop (`clauseStop_facts`): `RL t ↔ t ≤ τ_i` on `(a_i, a_{i+1}]` given `RR a_i`
  (`rl_iff_le`, the clauses of the stretch are `UR` on `[a_i, a_{i+1})` and `UL` on `(a_i, a_{i+1}]`);
* `rr` by induction (`E_{i+1} = E_i ∩ {clauses at a_i⁺} ∩ {τ_i = a_{i+1}} ∩ {clauses at a_{i+1}⁻}`), `run` (`t ≤ ρ_i ≤ τ_i`),
  `stop` (on `E'_i` `ρ_i = τ_i`, `gridRho_eq_stop`; off `gridC i` `τ_i = a_i`): **`GridData.sideFacts`**, and so
  **`grid_claim`**: `GridClaim FullHyp` from the inputs.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.BranchSel QD.Lib.M8SquareShared

variable {d : Det} {Kc : DriftConsts} {X : Setting d}

/-- On initialized samples the selected upper solutions at `s₀` are the statement's `g₀`. -/
lemma branchSel_start_eq (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {ω : X.Ω}
    (hRL : X.RL ω d.s₀) {j : ℕ} (hj : j ≤ d.jfin) :
    branchSel d.S d.s₀ (M8.param d.E d.ℓ j) (hatPath d.S X.What ω d.s₀) = X.g₀ ω j := by
  have hL := hn.one_le_ℓin
  have hs0 : 0 ≤ d.s₀ := startTime_nonneg hL
  have hs1 : d.s₀ ≤ 1 := by
    change M8.startTime d.ℓin ≤ 1
    unfold M8.startTime
    linarith [Real.rpow_nonneg (zero_le_one.trans hL) (-2 : ℝ)]
  exact branchSel_eq hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM (isHermitian_hermitianBM _ X.What _ ω) hs0 hs1
    (Or.inl (hRL.2.1 j hj))

/-- On initialized samples `gridL₀` is the left clauses at `s₀`. -/
lemma mem_gridL₀_iff (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {ω : X.Ω} (hRL : X.RL ω d.s₀) :
    ω ∈ gridL₀ X ↔ M8.UnstoppedLeft d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) d.s₀ := by
  have e : M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) d.s₀ = hatPath d.S X.What ω d.s₀ :=
    QD.Lib.M8Path.comparisonPathLeft_startTime hn.one_le_ℓin hn.hLℓ
  rw [M8.UnstoppedLeft, e]
  exact stopClausesAt_congr fun j hj => branchSel_start_eq hstab hD hn hRL hj

/-- **The start event is the right side of `s₀`** on initialized samples. -/
lemma mem_gridE₀_iff (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) (W' : Fam X) {ω : X.Ω}
    (hRL : X.RL ω d.s₀) : ω ∈ gridE₀ X W' (gridA d) ↔ X.RR ω d.s₀ := by
  have hinit : ω ∈ initEvent d.c d.𝒬 d.Cpr d.qin d.μ₀ d.E d.ℓ d.ℓin d.Λobs X.What := by
    refine ⟨hRL.1, fun j hj => ?_⟩
    rw [branchSel_start_eq hstab hD hn hRL hj]
    exact hRL.2.1 j hj
  change (_ ∧ ω ∈ gridL₀ X) ↔ (X.RL ω d.s₀ ∧ _)
  rw [mem_gridL₀_iff hstab hD hn hRL]
  exact ⟨fun h => ⟨hRL, h.2⟩, fun h => ⟨hinit, h.2⟩⟩

variable (X) in
/-- The clauses of stretch `i` at `u` for the statement's path. -/
abbrev gridClause (ω : X.Ω) (i : ℕ) (u : ℝ) : Prop :=
  clauseAt d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω) (X.Ytilde ω) (X.g₀ ω) (gridA d i) u

namespace GridData

variable (g : GridData X Kc) (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc)

include hstab hD hn

/-- The clause stop of stretch `i` (`clauseStop_facts`, off the null set, on initialized samples). -/
lemma stop_facts {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) (i : ℕ) :
    ((gridA d i : ℝ) ≤ gridStop X g.W' i ω) ∧ ((gridStop X g.W' i ω : ℝ) ≤ gridA d (i + 1)) ∧
      (∀ u : ℝ, (gridA d i : ℝ) ≤ u → u < gridStop X g.W' i ω → gridClause X ω i u) ∧
      ((gridStop X g.W' i ω : ℝ) < gridA d (i + 1) → ¬ gridClause X ω i (gridStop X g.W' i ω)) :=
  clauseStop_facts (Λobs := d.Λobs) (Cpr := d.Cpr) (qin := d.qin) (μ₀ := d.μ₀) hstab hD.hc0 hD.hc1 hn.hbox hD.hcond
    hD.hdeg hn.hM (by linarith [hn.one_le_ℓin, hn.hLℓ]) hn.one_le_ℓin (gridA_mono (Nat.le_succ i))
    (gridA_lt_one hn (i + 1)) (g.hF i).cont X.hYH (𝒬 := d.𝒬) (E := d.E) (μ := d.μ) (qpol := d.qpol)
    (qstar := d.qStar) (g.off hN i) hRL

/-- The regularized clauses of stretch `i` are the clauses of the statement's path. -/
lemma clauseW_iff' {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) (i : ℕ) (u : ℝ) :
    clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (g.W' i) X.What X.Ytilde (gridA d i) u ω ↔ gridClause X ω i u :=
  clauseW_iff (Λobs := d.Λobs) (Cpr := d.Cpr) (qin := d.qin) (μ₀ := d.μ₀) hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg
    hn.hM hn.one_le_ℓin (g.off hN i) hRL u

/-- **On stretch `i`, `RL t ↔ t ≤ τ_i`** given `RR a_i`. -/
lemma rl_iff {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) {i : ℕ} (hRRa : X.RR ω (gridA d i)) {t : ℝ}
    (htb : t ≤ gridA d (i + 1)) : X.RL ω t ↔ t ≤ gridStop X g.W' i ω := by
  obtain ⟨h1, -, h3, h4⟩ := g.stop_facts hstab hD hn hRL hN i
  exact rl_iff_le reachedLeft_iff (fun _ => Iff.rfl) (gridA_Icc hn i).1 hRRa
    (fun u hu hub => clauseAt_iff_right hn.one_le_ℓin (gridA_hcons hn i) hu hub)
    (fun u hu hub => clauseAt_iff_left hn.one_le_ℓin (gridA_hcons hn i) hu hub) h1 h3 h4 htb

/-- `E_{i+1}` is `RR a_{i+1}` given that `E_i` is `RR a_i`. -/
lemma rr_succ {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) {i : ℕ} (hi : i < gridK d)
    (ih : ω ∈ g.E i ↔ X.RR ω (gridA d i)) : ω ∈ g.E (i + 1) ↔ X.RR ω (gridA d (i + 1)) := by
  have hlt := gridA_lt_succ hn hi
  have hL := hn.one_le_ℓin
  have hcr : gridClause X ω i (gridA d i) ↔ M8.UnstoppedRight d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω)
      (X.Ytilde ω) (X.g₀ ω) (gridA d i) := clauseAt_iff_right hL (gridA_hcons hn i) le_rfl (NNReal.coe_lt_coe.2 hlt)
  have hcl : gridClause X ω i (gridA d (i + 1)) ↔ M8.UnstoppedLeft d.S d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (X.Hhat ω)
      (X.Ytilde ω) (X.g₀ ω) (gridA d (i + 1)) := clauseAt_iff_left hL (gridA_hcons hn i) (NNReal.coe_lt_coe.2 hlt) le_rfl
  have hτb := (g.stop_facts hstab hD hn hRL hN i).2.1
  change ((ω ∈ g.E i ∧ clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (g.W' i) X.What X.Ytilde (gridA d i) (gridA d i) ω) ∧
    (gridStop X g.W' i ω = gridA d (i + 1) ∧
      clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (g.W' i) X.What X.Ytilde (gridA d i) (gridA d (i + 1)) ω)) ↔ _
  rw [g.clauseW_iff' hstab hD hn hRL hN, g.clauseW_iff' hstab hD hn hRL hN, hcr, hcl, ih]
  constructor
  · rintro ⟨⟨hRRa, -⟩, hτ, hUL⟩
    refine ⟨(g.rl_iff hstab hD hn hRL hN hRRa le_rfl).2 ?_, hUL⟩
    rw [hτ]
  · rintro ⟨hRLb, hUL⟩
    have hRRa : X.RR ω (gridA d i) :=
      rr_of_rl reachedLeft_iff (fun _ => Iff.rfl) hRLb (gridA_Icc hn i).1 (NNReal.coe_lt_coe.2 hlt)
    have hge := (g.rl_iff hstab hD hn hRL hN hRRa le_rfl).1 hRLb
    refine ⟨⟨hRRa, (hRLb.2.2 _ (gridA_Icc hn i).1 (NNReal.coe_lt_coe.2 hlt)).2⟩, ?_, hUL⟩
    exact NNReal.coe_injective (le_antisymm hτb hge)

/-- **The events are the reached right sides** (`rr`). -/
lemma rr {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) : ∀ i ≤ gridK d, (ω ∈ g.E i ↔ X.RR ω (gridA d i))
  | 0, _ => by
    have h0 : ((gridA d 0 : ℝ≥0) : ℝ) = d.s₀ := by rw [gridA_coe hn, grid_gridSet_zero hn.one_le_ℓin hn.hs₀F.le]
    rw [h0]
    exact mem_gridE₀_iff hstab hD hn g.W' hRL
  | i + 1, hi => g.rr_succ hstab hD hn hRL hN (by omega) (rr hRL hN i (by omega))

/-- **Before the stop the left sides are reached** (`run`). -/
lemma run {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) {i : ℕ} (hi : i < gridK d) (hω : ω ∈ g.E' i) (t : ℝ≥0)
    (_ht : gridA d i < t) (htρ : t ≤ g.ρ i ω) : X.RL ω t := by
  have hRRa := (g.rr hstab hD hn hRL hN i hi.le).1 hω.1
  have hρτ := (((g.hρ i).2.1 hi).2.1 ω).2
  refine (g.rl_iff hstab hD hn hRL hN hRRa (NNReal.coe_le_coe.2 (htρ.trans ((g.hρ i).1 ω).2))).2 ?_
  exact NNReal.coe_le_coe.2 (htρ.trans hρτ)

/-- **After the stop the left sides are not reached** (`stop`). -/
lemma stop' {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) {i : ℕ} (hi : i < gridK d) (hω : ω ∈ g.E i) (t : ℝ≥0)
    (ht : gridA d i < t) (htb : t ≤ gridA d (i + 1)) (hρ : ω ∈ g.E' i → g.ρ i ω < t) : ¬ X.RL ω t := by
  have hRRa := (g.rr hstab hD hn hRL hN i hi.le).1 hω
  rw [g.rl_iff hstab hD hn hRL hN hRRa (NNReal.coe_le_coe.2 htb), not_le]
  by_cases hC : ω ∈ gridC X g.W' (gridA d) i
  · rw [← gridRho_eq_stop X hstab hD hn g.hF hi ((g.hρ i).2.1 hi) ⟨hω, hC⟩ (g.not_mem_N hN i)]
    exact NNReal.coe_lt_coe.2 (hρ ⟨hω, hC⟩)
  · obtain ⟨h1, -, h3, -⟩ := g.stop_facts hstab hD hn hRL hN i
    rcases h1.lt_or_eq with h | h
    · exact absurd ((g.clauseW_iff' hstab hD hn hRL hN i _).2 (h3 _ le_rfl h)) hC
    · rw [← h]
      exact NNReal.coe_lt_coe.2 ht

/-- **A running stretch stops after its start, and a stop before its end fails at the right side** (`stopR`). -/
lemma stopR {ω : X.Ω} (hRL : X.RL ω d.s₀) (hN : ω ∉ g.N₀) {i : ℕ} (hi : i < gridK d) (hω : ω ∈ g.E' i) :
    gridA d i < g.ρ i ω ∧ (g.ρ i ω < gridA d (i + 1) → ¬ X.RR ω (g.ρ i ω)) := by
  have hρτ : g.ρ i ω = gridStop X g.W' i ω :=
    gridRho_eq_stop X hstab hD hn g.hF hi ((g.hρ i).2.1 hi) hω (g.not_mem_N hN i)
  obtain ⟨h1, -, -, h4⟩ := g.stop_facts hstab hD hn hRL hN i
  have hC0 : gridClause X ω i (gridA d i) := (g.clauseW_iff' hstab hD hn hRL hN i _).1 hω.2
  have hab := gridA_lt_succ hn hi
  have hlt : (gridA d i : ℝ) < gridStop X g.W' i ω := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hC0) (h4 (h ▸ NNReal.coe_lt_coe.2 hab))
  rw [hρτ]
  refine ⟨NNReal.coe_lt_coe.1 hlt, fun hb hRR => h4 (NNReal.coe_lt_coe.2 hb) ?_⟩
  exact (clauseAt_iff_left hn.one_le_ℓin (gridA_hcons hn i) hlt (NNReal.coe_le_coe.2 hb.le)).2 hRR.2

/-- **The side facts of the concrete grid.** -/
theorem sideFacts : g.SideFacts :=
  ⟨fun _ hRL hN => g.rr hstab hD hn hRL hN, fun _ hRL hN _ hi hω => g.run hstab hD hn hRL hN hi hω,
    fun _ hRL hN _ hi hω => g.stop' hstab hD hn hRL hN hi hω, fun _ hRL hN _ hi hω => g.stopR hstab hD hn hRL hN hi hω⟩

end GridData

/-- **(Grid)** The concrete grid of every setting, with its objects the statement's. -/
theorem grid_claim (hin : Inputs) : GridClaim FullHyp :=
  grid_claim_of_sides hin fun _ _ hD hn _ g => g.sideFacts hin.2.2.2.2.2.2.2.2.2.2.2.1 hD hn

end QD.M8Square
