module

public import QD.Proofs.M8Square.GridFam
public import QD.Proofs.M8Square.GridSet
public import QD.Lib.DoublingScales

/-!
# Lemma 13.10, item (1''): the stops `ρ_i` of the stretches of the concrete grid

The grid times `gridA d i = grid (gridSet d) i` (in `ℝ≥0`; monotone, in `[s₀, s_fin]`, strictly increasing before
`gridK d`). For the regularized families `W' i` of `exists_gridFam`, every stretch `i < gridK d` gets its stop `ρ_i` from
`stretch_pack` with `A = E'_i = gridE i ∩ gridC i`, `τ = clauseStop_i` (`isStoppingTime_clauseW`) and the start in
`stretchF` from `start_mem_stretchF` (the `hAF`); after `gridK d` the stretch is degenerate and `ρ_i = a_i`
(`exists_gridRho`). `PackOut` is the conclusion of `stretch_pack`, verbatim, for these data.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.M8SquareShared

/-- The grid times. -/
noncomputable def gridA (d : Det) (i : ℕ) : ℝ≥0 := (grid (gridSet d) i).toNNReal

section

variable {d : Det} {Kc : DriftConsts}

lemma NumHyp.one_le_ℓin (hn : NumHyp d Kc) : 1 ≤ d.ℓin := by linarith [hn.hL₀, hn.hL]

lemma gridA_coe (hn : NumHyp d Kc) (i : ℕ) : (gridA d i : ℝ) = grid (gridSet d) i :=
  Real.coe_toNNReal _ (by linarith [(grid_gridSet_Icc hn.one_le_ℓin hn.hs₀F.le i).1, hn.hs₀])

lemma gridA_Icc (hn : NumHyp d Kc) (i : ℕ) : d.s₀ ≤ gridA d i ∧ (gridA d i : ℝ) ≤ d.sFin := by
  rw [gridA_coe hn]
  exact grid_gridSet_Icc hn.one_le_ℓin hn.hs₀F.le i

lemma gridA_lt_one (hn : NumHyp d Kc) (i : ℕ) : (gridA d i : ℝ) < 1 := (gridA_Icc hn i).2.trans_lt hn.hsF1

lemma gridA_mono : Monotone (gridA d) := fun _ _ h => Real.toNNReal_le_toNNReal (grid_monotone h)

lemma gridA_lt_succ (hn : NumHyp d Kc) {i : ℕ} (hi : i < gridK d) : gridA d i < gridA d (i + 1) := by
  rw [← NNReal.coe_lt_coe, gridA_coe hn, gridA_coe hn]
  exact grid_lt_succ (gridSet_nonempty d).card_pos (by unfold gridK at hi; omega)

/-- The first grid point with `h_j ≥ n_obs` (or `gridK d`): the start `i₀(j)` of the chain of `j`. -/
noncomputable def gridI0 (d : Det) (j : ℕ) : ℕ :=
  open Classical in
  Nat.find (⟨gridK d, Or.inl le_rfl⟩ :
    ∃ i, gridK d ≤ i ∨ d.nobs ≤ heightLength (1 - (gridA d i : ℝ)) (M8.eta d.ℓ j))

lemma gridI0_le (d : Det) (j : ℕ) : gridI0 d j ≤ gridK d := by
  classical
  exact Nat.find_min' _ (Or.inl le_rfl)

/-- `i₀(j) ≤ i ↔ h_j(a_i) ≥ n_obs` before `gridK d` (`h_j` increases along the grid). -/
lemma gridI0_le_iff (hn : NumHyp d Kc) (j : ℕ) {i : ℕ} (hi : i < gridK d) :
    gridI0 d j ≤ i ↔ d.nobs ≤ heightLength (1 - (gridA d i : ℝ)) (M8.eta d.ℓ j) := by
  classical
  unfold gridI0
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, h | h⟩
    · omega
    · exact h.trans (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 (gridA_mono hm))
        (by linarith [gridA_lt_one hn i, hn.hη j]))
  · exact fun h => ⟨i, le_rfl, Or.inr h⟩

end

variable {d : Det} (X : Setting d)

/-- The value process of stretch `[sa, sb]` (`V` of `stretch_pack`). -/
noncomputable abbrev packV (Kc : DriftConsts) (sa : ℝ≥0) (j : ℕ) (s : ℝ≥0) (ω : X.Ω) : ℝ :=
  d.val Kc.Cf j s (freePath d.S d.ℓ d.ℓin X.What X.Ytilde sa s ω)

/-- The free path of stretch `[sa, sb]` is in `stretchF` at the time `t`. -/
abbrev freeIn (sa sb t : ℝ≥0) (ω : X.Ω) : Prop :=
  ((t : ℝ), (freePath d.S d.ℓ d.ℓin X.What X.Ytilde sa t ω : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ),
    (hatPath d.S X.What ω d.s₀ : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈
    stretchF d.c d.E d.ℓ d.ℓin d.μ (M8.sideLength d.ℓ) sa sb

/-- **The conclusion of `stretch_pack`** for the stretch `[sa, sb]`, the event `A`, the stop `τ` and the null set `N`. -/
def PackOut (Kc : DriftConsts) (N A : Set X.Ω) (sa sb : ℝ≥0) (τ ρ : X.Ω → ℝ≥0) : Prop :=
  IsStoppingTime (filt₂ X.P' X.ℱ') (fun ω => (ρ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ ρ ω ∧ ρ ω ≤ τ ω) ∧
    (∀ ω ∈ A, ω ∉ N → (∀ t, sa ≤ t → t ≤ τ ω → freeIn X sa sb t ω) → ρ ω = τ ω) ∧
    (∀ ω ∈ A, ω ∉ N → ∀ t, sa ≤ t → t ≤ ρ ω → freeIn X sa sb t ω) ∧
    ∀ j ≤ d.jfin, ∀ t, sa ≤ t → t ≤ sb →
      Integrable (A.indicator fun ω => if t ≤ ρ ω then packV X Kc sa j t ω else 0) X.P' ∧
      Integrable (A.indicator fun ω => packV X Kc sa j (min t (ρ ω)) ω) X.P' ∧
      ∀ B, 0 ≤ B → (∀ s, sa < s → s ≤ t →
          ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then packV X Kc sa j s ω else 0) ω ∂X.P' ≤ B) →
        ∫ ω, A.indicator (fun ω => packV X Kc sa j (min t (ρ ω)) ω) ω ∂X.P' ≤
          ∫ ω, A.indicator (packV X Kc sa j sa) ω ∂X.P' +
            (timeIntegral (stretchDrift Kc.Cf Kc.Ck (M8.radius d.ℓin) (M8.eta d.ℓ j) d.Λobs.card) sa t +
              B * timeIntegral (stretchRate Kc.Cf (beta0 d Kc) (M8.eta d.ℓ j)) sa t)

/-- The clause stop of stretch `i` of the grid. -/
noncomputable abbrev gridStop (W' : Fam X) (i : ℕ) : X.Ω → ℝ≥0 :=
  clauseStop d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (W' i) X.What X.Ytilde (gridA d i) (gridA d (i + 1))

/-- `E'_i ∈ ℱ₂ a_i`. -/
lemma measurableSet_gridE' (hstab : QD.Stability.Stmt) (hD : DetHyp d) {Kc : DriftConsts} (hn : NumHyp d Kc)
    {N : ℕ → Set X.Ω} {W' : Fam X} (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) (i : ℕ) :
    MeasurableSet[filt₂ X.P' X.ℱ' (gridA d i)] (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) := by
  have hL := hn.one_le_ℓin
  have hℓ : 0 < d.ℓ := by linarith [hn.hLℓ]
  have hM : 0 < d.M := hn.hM
  refine (measurableSet_gridE X hstab hD hn.hbox hM hℓ hL hn.hLℓ hn.hη (fun i => (hF i).brown.2.2.2.1)
    (fun i => (hF i).cont) gridA_mono (fun i => (gridA_Icc hn i).1) (gridA_lt_one hn) i).inter ?_
  exact measurableSet_clauseW hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hM d.𝒬 d.E d.μ hℓ hL d.qpol d.qStar le_rfl
    le_rfl (gridA_lt_one hn i) (gridA_Icc hn i).1 ((hF i).brown.2.2.2.1) ((hF i).cont)
    (X.measurable_corrConst hL hn.hLℓ (gridA d i)) X.hYH

/-- On `E'_i` off `N i` the start state of stretch `i` is in `stretchF` (the `hAF` of `stretch_pack`). -/
lemma start_mem_gridF (hstab : QD.Stability.Stmt) (hD : DetHyp d) {Kc : DriftConsts} (hn : NumHyp d Kc)
    {N : ℕ → Set X.Ω} {W' : Fam X} (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) {i : ℕ}
    (hi : i < gridK d) : ∀ ω ∈ gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i, ω ∉ N i →
      ((gridA d i : ℝ), (M8.comparisonPath d.ℓ d.ℓin (hatPath d.S X.What ω) (X.Ytilde ω) (gridA d i) :
        d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ), (hatPath d.S X.What ω d.s₀ : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈
        stretchF d.c d.E d.ℓ d.ℓin d.μ (M8.sideLength d.ℓ) (gridA d i) (gridA d (i + 1)) := by
  intro ω hω hN
  have hL := hn.one_le_ℓin
  have hCq : 0 ≤ d.Cpr * (d.qin : ℝ) * d.ℓin := by
    have := hD.hCpr
    positivity
  have h1 := gridA_Icc hn i
  have h2 := gridA_Icc hn (i + 1)
  exact start_mem_stretchF hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM hL hCq (Nat.cast_nonneg _) hn.hη
    hn.hη1 hn.hre hn.hA' (by linarith [hD.hμ16]) hn.hRb hn.hRi hn.hlog hn.hθ (gridA_lt_succ hn hi)
    (gridA_lt_one hn (i + 1)).le (fun j hj u hu1 hu2 => hn.hhn j hj u (h1.1.trans hu1) (hu2.trans h2.2))
    (fun j hj u hu1 hu2 => hn.hhL j hj u (h1.1.trans hu1) (hu2.trans h2.2)) ((hF i).off ω hN) (X.hYH ω)
    (gridE_subset_init X W' (gridA d) i hω.1) hω.2

/-- **The stop of one stretch of the grid** (`stretch_pack` with `A = E'_i`, `τ = clauseStop_i`). -/
lemma exists_packOut (hin : QD.M2Ito.Stmt ∧ QD.ItoFormula.Stmt ∧ QD.ItoIntegralExists.Stmt ∧ QD.ItoIsometry.Stmt)
    (hstab : QD.Stability.Stmt) (hD : DetHyp d) {Kc : DriftConsts} (hn : NumHyp d Kc) {N : ℕ → Set X.Ω} {W' : Fam X}
    (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) {i : ℕ} (hi : i < gridK d) :
    ∃ ρ, PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i) (gridA d (i + 1))
      (gridStop X W' i) ρ := by
  have := X.isProbabilityMeasure_P'
  have hL := hn.one_le_ℓin
  have hℓ : 0 < d.ℓ := by linarith [hn.hLℓ]
  have hab : gridA d i ≤ gridA d (i + 1) := gridA_mono (Nat.le_succ i)
  have hτ := isStoppingTime_clauseW (ℱ₂ := filt₂ X.P' X.ℱ') hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM d.𝒬
    d.E d.μ hℓ hL d.qpol d.qStar hab (gridA_lt_one hn (i + 1)) (gridA_Icc hn i).1 ((hF i).brown.2.2.2.1)
    ((hF i).cont) (X.measurable_corrConst hL hn.hLℓ (gridA d i)) X.hYH
  exact stretch_pack hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hstab hD.hc0 hD.hc1 hn.hDL hn.hCf hn.hCU hn.hCV hn.hL₀ hn.hL
    (by linarith [hn.hR]) hD.hμ hn.hμε hD.hμ16 hn.hμδ hD.hΛ hn.hbox hD.hcond hD.hdeg hn.hM hn.hE hn.hA' hn.hre hn.hLA
    hn.hE4 hn.hδ hn.hlam hn.hη hn.hη1 hn.hs₀ hn.hs₀F hn.hsF1 (qmax := d.qStar) hn.hq1 hn.hqv hn.hqs1 le_rfl hn.hυ1
    hn.hβ hn.hpar hab (gridA_Icc hn i).1 (gridA_Icc hn (i + 1)).2 (hF i).isNull (hF i).brown (fun ω k => (hF i).cont ω k)
    (hF i).data d.Λobs hτ (fun ω => ⟨le_firstFail hab ω, firstFail_le ω⟩) (measurableSet_gridE' X hstab hD hn hF i)
    (start_mem_gridF X hstab hD hn hF hi)

/-- **The stops of all stretches of the grid**: `ρ_i ∈ [a_i, a_{i+1}]`, `PackOut` before `gridK d`, `ρ_i = a_i` after. -/
theorem exists_gridRho (hin : QD.M2Ito.Stmt ∧ QD.ItoFormula.Stmt ∧ QD.ItoIntegralExists.Stmt ∧ QD.ItoIsometry.Stmt)
    (hstab : QD.Stability.Stmt) (hD : DetHyp d) {Kc : DriftConsts} (hn : NumHyp d Kc) {N : ℕ → Set X.Ω} {W' : Fam X}
    (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) :
    ∃ ρ : ℕ → X.Ω → ℝ≥0, ∀ i, (∀ ω, gridA d i ≤ ρ i ω ∧ ρ i ω ≤ gridA d (i + 1)) ∧
      (i < gridK d → PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i)
        (gridA d (i + 1)) (gridStop X W' i) (ρ i)) ∧
      (gridK d ≤ i → ρ i = fun _ => gridA d i) := by
  have h : ∀ i, ∃ ρi : X.Ω → ℝ≥0, (∀ ω, gridA d i ≤ ρi ω ∧ ρi ω ≤ gridA d (i + 1)) ∧
      (i < gridK d → PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i)
        (gridA d (i + 1)) (gridStop X W' i) ρi) ∧ (gridK d ≤ i → ρi = fun _ => gridA d i) := by
    intro i
    by_cases hi : i < gridK d
    · obtain ⟨ρi, hρ⟩ := exists_packOut X hin hstab hD hn hF hi
      exact ⟨ρi, fun ω => ⟨(hρ.2.1 ω).1, (hρ.2.1 ω).2.trans (firstFail_le ω)⟩, fun _ => hρ,
        fun h => absurd hi (not_lt.2 h)⟩
    · exact ⟨fun _ => gridA d i, fun _ => ⟨le_rfl, gridA_mono (Nat.le_succ i)⟩, fun h => absurd h hi, fun _ => rfl⟩
  choose ρ hρ using h
  exact ⟨ρ, hρ⟩

end QD.M8Square
