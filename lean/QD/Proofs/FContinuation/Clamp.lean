module

public import QD.Proofs.FContinuation.OkPair
public import QD.Lib.BranchSel

/-!
# Proposition 11.5: the trace field fed to Proposition 7.1 on one doubling interval

proof of Proposition 11.5 (Step 1 applies Proposition 7.1 on `[s_a, s_b]`). The patched input of the interval is
adapted from `s_a` on only, and the branch is read at times at most one. The trace field fed to Proposition 7.1 is the selected
branch at the clamped time `t ∧ s_b`, and zero before `s_a` (`clampSel`): it is adapted at every time
(`stronglyAdapted_clampSel`), equal to the selected branch on `[s_a, s_b]` (`clampSel_eq`), and continuous on the stopped interval
where the branch exists with the bounds of the evolution (`continuousOn_clampSel`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The selected trace field at the clamped time `t ∧ s_b`, zero before `s_a`. -/
noncomputable def clampSel {Ω : Type*} (c : Cond) (sa sb : ℝ≥0) (z : ℂ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ≥0) (ω : Ω) : Λ → ℂ :=
  if sa ≤ t then selF c (min t sb : ℝ≥0) z (H (min t sb) ω) else 0

lemma clampSel_eq {Ω : Type*} {c : Cond} {sa sb : ℝ≥0} {z : ℂ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {t : ℝ≥0} (h1 : sa ≤ t) (h2 : t ≤ sb) (ω : Ω) : clampSel c sa sb z H t ω = selF c t z (H t ω) := by
  rw [clampSel, ite_eq_left h1, min_eq_left h2]

/-- **The clamped trace field is adapted.** -/
theorem stronglyAdapted_clampSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {sa sb : ℝ≥0} (hab : sa ≤ sb) (hb1 : (sb : ℝ) ≤ 1) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H t))
    (hH : ∀ t ω, sa ≤ t → (H t ω).IsHermitian) :
    StronglyAdapted ℱ (clampSel c sa sb z H) := by
  intro t
  by_cases h : sa ≤ t
  · have e : clampSel c sa sb z H t = fun ω => selF c (min t sb : ℝ≥0) z (H (min t sb) ω) := by
      funext ω
      rw [clampSel, ite_eq_left h]
    rw [e]
    have hmin : sa ≤ min t sb := le_min h hab
    have hm : Measurable[ℱ t] (H (min t sb)) := (hHm _ hmin).mono (ℱ.mono (min_le_left _ _)) le_rfl
    refine (measurable_branchSel (mα := ℱ t) hstab hc0 hc1 hbox hc hdeg hM
      ⟨(min t sb).2, (NNReal.coe_le_coe.2 (min_le_right t sb)).trans hb1⟩ hm fun ω => hH _ ω hmin).stronglyMeasurable
  · have e : clampSel c sa sb z H t = fun _ => 0 := by
      funext ω
      rw [clampSel, ite_eq_right h]
    rw [e]
    exact stronglyMeasurable_const

/-- **The clamped trace field is continuous** on a stopped interval `[s_a, s]`, `s ≤ s_b`, along a continuous Hermitian input on
which the branch exists with the bounds of the evolution. -/
theorem continuousOn_clampSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {n : ℕ}
    {Ω : Type*} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sa s sb : ℝ≥0} (hsb : s ≤ sb) (hb1 : (sb : ℝ) ≤ 1)
    (hb1' : η = 0 → (sb : ℝ) < 1) {ω : Ω} (hHc : Continuous fun t => H t ω)
    (hHerm : ∀ t ∈ Icc sa s, (H t ω).IsHermitian)
    (hbr : ∀ t ∈ Icc sa s, ∃ g, M4.IsStabilityBranch (H t ω) (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hev : ∀ t ∈ Icc sa s, M4.EvolutionCore (walkMatrix c Λ) t η (mscF ⟨E, η⟩) n R ε₂
      (selR c t ⟨E, η⟩ (H t ω)) (selF c t ⟨E, η⟩ (H t ω))) :
    ContinuousOn (fun t => clampSel c sa sb ⟨E, η⟩ H t ω) (Icc sa s) := by
  have hT : ∀ t ∈ Icc sa s, (t : ℝ) ≤ 1 := fun t ht => (NNReal.coe_le_coe.2 (ht.2.trans hsb)).trans hb1
  have hm : η = 0 → mscF ⟨E, η⟩ = mscBoundary E := fun h0 => by subst h0; exact mscF_zero E
  have h := continuousOn_branchSel hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm (n := n) (I := Icc sa s)
    hHc.continuousOn hHerm hT (fun h0 t ht => (NNReal.coe_le_coe.2 (ht.2.trans hsb)).trans_lt (hb1' h0)) hbr hev
  refine h.congr fun t ht => ?_
  exact clampSel_eq ht.1 (ht.2.trans hsb) ω

end QD.FContinuation
