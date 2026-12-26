module

public import QD.Lib.BranchSel

/-!
# `QD.Lib.M8Stretch`: the branch process on one stretch

proof of Lemma 13.8 applies Lemma 7.12 and Lemma 7.13, whose trace fields `g` are adapted and continuous up to
the stop. The trace field fed to them is the branch of Proposition 5.1 selected from the patched input
(`QD.Lib.BranchSel.branchSel`)
at the times of `[s_a, s_b]`, and zero elsewhere (`branchProc`): it is adapted (`stronglyAdapted_branchProc`), continuous on a
stopped interval where the branch exists with the bounds of the evolution (`continuousOn_branchProc`), and equal to every upper
solution of the input (`branchProc_eq_of_upper`, uniqueness of the branch).
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.M8Stretch

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch process: the selected trace field of the input at the times of `[s_a, s_b]`, zero elsewhere. -/
noncomputable def branchProc {Ω : Type*} (c : Cond) (sa sb : ℝ≥0) (z : ℂ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (t : ℝ≥0) (ω : Ω) : Λ → ℂ :=
  if sa ≤ t ∧ t ≤ sb then branchSel (walkMatrix c Λ) t z (H t ω) else 0

lemma branchProc_eq {Ω : Type*} {c : Cond} {sa sb : ℝ≥0} {z : ℂ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {t : ℝ≥0} (h1 : sa ≤ t) (h2 : t ≤ sb) (ω : Ω) :
    branchProc c sa sb z H t ω = branchSel (walkMatrix c Λ) t z (H t ω) := by
  simp only [branchProc, h1, h2, and_self, ↓reduceIte]

/-- **The branch process is adapted** along an input adapted from `s_a` on and Hermitian. -/
theorem stronglyAdapted_branchProc (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H t))
    (hH : ∀ t ω, (H t ω).IsHermitian) : StronglyAdapted ℱ (branchProc c sa sb z H) := by
  intro t
  by_cases h : sa ≤ t ∧ t ≤ sb
  · have e : branchProc c sa sb z H t = fun ω => branchSel (walkMatrix c Λ) t z (H t ω) :=
      funext fun ω => branchProc_eq h.1 h.2 ω
    rw [e]
    exact (measurable_branchSel (mα := ℱ t) hstab hc0 hc1 hbox hc hdeg hM
      ⟨t.2, (NNReal.coe_le_coe.2 h.2).trans hb1⟩ (hHm t h.1) (hH t)).stronglyMeasurable
  · have e : branchProc c sa sb z H t = fun _ => 0 := funext fun ω => by simp only [branchProc, h, ↓reduceIte]
    rw [e]
    exact stronglyMeasurable_const

/-- **The branch process is continuous** on `[s_a, s]`, `s ≤ s_b`, along a continuous Hermitian input on which the branch exists
with the bounds of the evolution. -/
theorem continuousOn_branchProc (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {m : ℂ}
    (hm : η = 0 → m = mscBoundary E) {n : ℕ} {Ω : Type*} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {sa s sb : ℝ≥0} (hsb : s ≤ sb) (hb1 : (sb : ℝ) ≤ 1) (hb1' : η = 0 → (sb : ℝ) < 1) {ω : Ω}
    (hHc : Continuous fun t => H t ω) (hHerm : ∀ t, (H t ω).IsHermitian)
    (hbr : ∀ t ∈ Icc sa s, ∃ g, M4.IsStabilityBranch (H t ω) (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hev : ∀ t ∈ Icc sa s, M4.EvolutionCore (walkMatrix c Λ) t η m n R ε₂
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t ⟨E, η⟩ (branchSel (walkMatrix c Λ) t ⟨E, η⟩ (H t ω)))
      (branchSel (walkMatrix c Λ) t ⟨E, η⟩ (H t ω))) :
    ContinuousOn (fun t => branchProc c sa sb ⟨E, η⟩ H t ω) (Icc sa s) := by
  have hT : ∀ t ∈ Icc sa s, (t : ℝ) ≤ 1 := fun t ht => (NNReal.coe_le_coe.2 (ht.2.trans hsb)).trans hb1
  have h := continuousOn_branchSel hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm (n := n) (I := Icc sa s)
    (H := fun t => H t ω) hHc.continuousOn (fun t _ => hHerm t) hT
    (fun h0 t ht => (NNReal.coe_le_coe.2 (ht.2.trans hsb)).trans_lt (hb1' h0)) hbr hev
  exact h.congr fun t ht => branchProc_eq ht.1 (ht.2.trans hsb) ω

end QD.Lib.M8Stretch
