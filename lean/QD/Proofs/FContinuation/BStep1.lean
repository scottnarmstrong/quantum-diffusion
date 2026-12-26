module

public import QD.Statements.M1.Stability
public import QD.Proofs.FContinuation.APieces
public import QD.Proofs.FContinuation.Clamp
public import QD.Proofs.FContinuation.Step1
public import QD.Proofs.FContinuation.Ok
public import QD.Lib.RegularStop
public import QD.Lib.FContState.BStep1Grp

/-!
# Proposition 11.5, Step 1: the setting of Proposition 7.1 on one doubling interval, for a pair

proof of Proposition 11.5 ("The distance bounds give (11.8) ... Proposition 8.8 gives
(8.7) in both orientations"). On one doubling interval `[s_a, s_b]` with the stop `τ ≥ s_a` and the input `Ht` of
`exists_intervalStop_ok` (the conditions `okFC` and range one up to `τ`):
* `param_live`: at one parameter of `U` and a time up to `τ`, the selected trace field is on the branch and satisfies
  (7.1) (with the parameter `υ` of the base family, `fourthPowerHyp_of_orbital`), (7.2) and the distance of the
  conjugate pair, as Proposition 7.1 asks;
* `branch_of_stab`: a stability branch is the branch of Lemma 6.1 with the invertible Jacobian (Proposition 5.1);
* `stateHyp_of`: given the invertibility of the continuation to the mesh time `s' ∈ [s_a, s_b]` (the added conclusions of
  Proposition 7.1), the hypotheses `StateHyp` of the state along `[s_a, τ ∧ s']`, with the clamped trace fields.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.BranchSel

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The conditions at one parameter give the hypotheses of Proposition 7.1 at that parameter.** -/
theorem param_live (hob : QD.Orbitalbounds.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (qStar : ℕ) (hq : 1 ≤ qStar) (Cd : ℝ) (hCd : 1 ≤ Cd)
    (further : List (ℕ × ℝ)) (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ L₀ : ℝ, ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε₂ : ℝ,
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ J ^ ν₀ →
    ∀ E η : ℝ, E ∈ Icc a b → 0 ≤ η → η ≤ 1 → ∀ (U : List ℂ) (𝒢 : Finpartition Λ), (⟨E, η⟩ : ℂ) ∈ U →
    ∀ sJ sb t : ℝ≥0, 1 / 2 ≤ (sJ : ℝ) → timeOf J ≤ sJ → sJ < sb → (sb : ℝ) ≤ 1 → (η = 0 → (sb : ℝ) < 1) →
      sJ ≤ t → t ≤ sb →
    ∀ H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      okFC c n J (J ^ ν₀) ε₂ η U 𝒢 sJ sb qStar Cd further t H H₀ → IsRangeOne H →
      M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ (selF c t ⟨E, η⟩ H) ∧
      M3.FourthPowerHyp
        (M4.upsilonCont (J ^ ν₀) (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - (t : ℝ)) η)
          (heightLength (1 - timeOf J) η)) (heightLength (1 - (t : ℝ)) η))
        (heightLength (1 - (t : ℝ)) η) (selR c t ⟨E, η⟩ H) ∧
      M3.DataBounds (walkMatrix c Λ) t η (mscF ⟨E, η⟩) n J (J ^ ν₀) ε₂ (selR c t ⟨E, η⟩ H) (selF c t ⟨E, η⟩ H) ∧
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t ⟨E, η⟩ (conj ⟨E, η⟩) (mscF ⟨E, η⟩) (conj (mscF ⟨E, η⟩))
          (selF c t ⟨E, η⟩ H) (fun x => conj (selF c t ⟨E, η⟩ H x)) (twoRes (selR c t ⟨E, η⟩ H) (selR c t ⟨E, η⟩ H)ᴴ) ≤
        ENNReal.ofReal ε₂ := by
  obtain ⟨L₀o, hO⟩ := fourthPowerHyp_of_orbital hob hc0 hc1 ha hab hb qStar Cd further
  refine ⟨L₀o, fun ν₀ hν0 hν1 J hJ ε₂ Λ n hΛ c hc hdeg M hM hMJ E η hE hη0 hη1 U 𝒢 hzU sJ sb t hsJ2 hJs hJb hb1 hb1η
    hJt htb H H₀ hok hrange => ?_⟩
  obtain ⟨hHt, hH₀, hZ⟩ := hok
  obtain ⟨⟨⟨g₀, hb₀⟩, -, ⟨g, hbt⟩, hBB, hOD, hEv, hT, -⟩, hpair⟩ := hZ _ hzU
  have h4 := hO ν₀ hν0 hν1 J hJ n Λ hΛ c hc hdeg M hM hMJ E η hE hη0 hη1 sJ sb t hsJ2 hJs (NNReal.coe_lt_coe.2 hJb)
    hb1 hb1η (NNReal.coe_le_coe.2 hJt) (NNReal.coe_le_coe.2 htb) H₀ H (selF c sJ ⟨E, η⟩ H₀) (selF c t ⟨E, η⟩ H) hH₀
    hHt (branchSel_spec ⟨g₀, hb₀⟩) (branchSel_spec ⟨g, hbt⟩) hrange hq hCd hfur hBB hOD hT
  have hp1 := (hpair _ hzU).1
  rw [mscLowF_eq hη0] at hp1
  exact ⟨branchSel_spec ⟨g, hbt⟩, h4, dataBounds_of hBB hEv, hp1⟩

/-- **A stability branch is the branch of Lemma 6.1, with the invertible Jacobian** (Proposition 5.1).
-/
lemma branch_of_stab (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hbr : M4.IsStabilityBranch H (walkMatrix c Λ) t z g) :
    (if 0 < z.im then IsUpperSolution H (walkMatrix c Λ) t z g else IsPositiveBranch H (walkMatrix c Λ) t z.re g) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
      (shiftedResolvent H (walkMatrix c Λ) t z g) * cplx (walkMatrix c Λ))) := by
  rcases hbr with hu | ⟨hz, hp⟩
  · refine ⟨by rw [ite_eq_left hu.1]; exact hu, ?_⟩
    exact ((hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM H hH t ht0 ht1).2.1 z g hu).2.2
  · have hz' : ¬ 0 < z.im := by rw [hz]; exact lt_irrefl 0
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    refine ⟨by rw [ite_eq_right hz']; exact hp, ?_⟩
    rw [e]
    exact hp.2.2.2

/-- The second resolvent of the pair: `G(z₂)^*` for opposite signs (`l`), `G(z₂)` for equal signs. -/
noncomputable def sideSel (c : Cond) (l : Bool) (t : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if l then (selR c t z H)ᴴ else selR c t z H

/-- On `[s_a, s_b]` the resolvents of the clamped trace fields are the selected ones. -/
lemma sideRes_clampSel {Ω : Type} {c : Cond} {sa sb t : ℝ≥0} {z : ℂ}
    {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω} (hH : (H t ω).IsHermitian) (h1 : sa ≤ t) (h2 : t ≤ sb)
    (l : Bool) :
    shiftedResolvent (H t ω) (walkMatrix c Λ) t z (clampSel c sa sb z H t ω) = selR c t z (H t ω) ∧
    sideRes (H t ω) (walkMatrix c Λ) t l z (clampSel c sa sb z H t ω) = sideSel c l t z (H t ω) := by
  rw [sideRes_eq hH, clampSel_eq h1 h2]
  exact ⟨rfl, rfl⟩

/-- The clamped trace field at a parameter of `U` is adapted and continuous on `[s_a, τ ∧ s']`. -/
theorem clamp_live (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J R ε₂ η δ E : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    {U : List ℂ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hzU : (⟨E, η⟩ : ℂ) ∈ U)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {sJ sa s' sb : ℝ≥0} (hs' : sa ≤ s') (hs'b : s' ≤ sb) (hb1 : (sb : ℝ) ≤ 1) (hb1η : η = 0 → (sb : ℝ) < 1)
    {τ : Ω → ℝ≥0} {Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (Ht t)) (hHc : ∀ ω, Continuous fun t => Ht t ω)
    (hHerm : ∀ t ω, (Ht t ω).IsHermitian)
    (hok : ∀ ω t, sa ≤ t → t ≤ τ ω →
      okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further t (Ht t ω) (Ht₀ ω) ∧ IsRangeOne (Ht t ω)) :
    StronglyAdapted ℱ (clampSel c sa sb ⟨E, η⟩ Ht) ∧
      ∀ ω, ContinuousOn (fun t => clampSel c sa sb ⟨E, η⟩ Ht t ω) (Icc sa (min (τ ω) s')) := by
  have hlive : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → t ≤ τ ω := fun ω t _ h2 => h2.trans (min_le_left _ _)
  refine ⟨stronglyAdapted_clampSel hstab hc0 hc1 hbox hc hdeg hM (hs'.trans hs'b) hb1 hHm fun t ω _ => hHerm t ω,
    fun ω => ?_⟩
  exact continuousOn_clampSel hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε (n := n)
    ((min_le_right _ _).trans hs'b) hb1 hb1η (hHc ω) (fun t _ => hHerm t ω)
    (fun t ht => (((hok ω t ht.1 (hlive ω t ht.1 ht.2)).1.2.2 _ hzU).1.2.2.1))
    (fun t ht => (((hok ω t ht.1 (hlive ω t ht.1 ht.2)).1.2.2 _ hzU).1.2.2.2.2.2.1))

/-- **The hypotheses `StateHyp` of the state on `[s_a, τ ∧ s']`**, given the invertible continuation to `s'`. -/
theorem stateHyp_of (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J R ε₂ η δ E₁ E₂ : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE₁ : E₁ ^ 2 ≤ 4) (hE₂ : E₂ ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam₁ : 1 / 2 + δ ≤ ‖(mscBoundary E₁ * mscBoundary E₁)⁻¹ - 1 / 2‖)
    (hlam₂ : 1 / 2 + δ ≤ ‖(mscBoundary E₂ * mscBoundary E₂)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    {U : List ℂ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (hU₁ : (⟨E₁, η⟩ : ℂ) ∈ U) (hU₂ : (⟨E₂, η⟩ : ℂ) ∈ U)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {sJ sa s' sb : ℝ≥0} (hs' : sa ≤ s') (hs'b : s' ≤ sb) (hb1 : (sb : ℝ) ≤ 1) (hb1η : η = 0 → (sb : ℝ) < 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτa : ∀ ω, sa ≤ τ ω)
    {Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (Ht t)) (hHc : ∀ ω, Continuous fun t => Ht t ω)
    (hform : ∀ t ω, Ht t ω = Ht sa ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hok : ∀ ω t, sa ≤ t → t ≤ τ ω →
      okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further t (Ht t ω) (Ht₀ ω) ∧ IsRangeOne (Ht t ω))
    (l : Bool)
    (hunit : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' →
      IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes (selR c t ⟨E₁, η⟩ (Ht t ω)) (sideSel c l t ⟨E₂, η⟩ (Ht t ω)) *
        cplx (walkMatrix c Λ)))) :
    StateHyp ℱ c W ⟨E₁, η⟩ ⟨E₂, η⟩ l sa s' (fun ω => min (τ ω) s') Ht (clampSel c sa sb ⟨E₁, η⟩ Ht)
      (clampSel c sa sb ⟨E₂, η⟩ Ht) := by
  have hHerm : ∀ t ω, (Ht t ω).IsHermitian := fun t ω =>
    isHermitian_of_formula (hok ω sa le_rfl (hτa ω)).1.1 (hform t ω)
  have hlive : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → t ≤ τ ω ∧ t ≤ sb := fun ω t _ h2 =>
    ⟨h2.trans (min_le_left _ _), (h2.trans (min_le_right _ _)).trans hs'b⟩
  have hcl₁ := clamp_live hstab hc0 hc1 hbox hc hdeg hM hR hη hE₁ hδ hlam₁ hε hU₁ hs' hs'b hb1 hb1η hHm hHc hHerm hok
  have hcl₂ := clamp_live hstab hc0 hc1 hbox hc hdeg hM hR hη hE₂ hδ hlam₂ hε hU₂ hs' hs'b hb1 hb1η hHm hHc hHerm hok
  refine ⟨?_, fun ω => le_min (hτa ω) hs', fun ω => min_le_right _ _, hs', (NNReal.coe_le_coe.2 hs'b).trans hb1, hHm,
    hHerm, fun t ω _ => hform t ω, hHc,
    hcl₁.1, hcl₂.1, hcl₁.2, hcl₂.2, fun ω t h1 h2 zg hzg => ?_, fun ω t h1 h2 => ?_⟩
  · exact QD.Lib.RegularStop.isStoppingTime_min hτ (isStoppingTime_const ℱ s')
  · obtain ⟨htτ, htb⟩ := hlive ω t h1 h2
    have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 htb).trans hb1
    have key : ∀ E : ℝ, (⟨E, η⟩ : ℂ) ∈ U →
        (if 0 < (⟨E, η⟩ : ℂ).im then IsUpperSolution (Ht t ω) (walkMatrix c Λ) t ⟨E, η⟩
            (clampSel c sa sb ⟨E, η⟩ Ht t ω)
          else IsPositiveBranch (Ht t ω) (walkMatrix c Λ) t (⟨E, η⟩ : ℂ).re (clampSel c sa sb ⟨E, η⟩ Ht t ω)) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (Ht t ω) (walkMatrix c Λ) t ⟨E, η⟩
          (clampSel c sa sb ⟨E, η⟩ Ht t ω)) (shiftedResolvent (Ht t ω) (walkMatrix c Λ) t ⟨E, η⟩
          (clampSel c sa sb ⟨E, η⟩ Ht t ω)) * cplx (walkMatrix c Λ))) := fun E hzU => by
      rw [clampSel_eq h1 htb]
      exact branch_of_stab hstab hc0 hc1 hbox hc hdeg hM (hHerm t ω) t.2 ht1
        (branchSel_spec ((hok ω t h1 htτ).1.2.2 _ hzU).1.2.2.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzg
    rcases hzg with rfl | rfl
    · exact key E₁ hU₁
    · exact key E₂ hU₂
  · obtain ⟨-, htb⟩ := hlive ω t h1 h2
    obtain ⟨e1, e2⟩ := sideRes_clampSel (c := c) (z := ⟨E₂, η⟩) (hHerm t ω) h1 htb l
    rw [e2, (sideRes_clampSel (c := c) (z := ⟨E₁, η⟩) (hHerm t ω) h1 htb l).1]
    exact hunit ω t h1 h2

end QD.FContinuation
