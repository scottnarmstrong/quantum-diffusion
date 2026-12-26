module

public import QD.Lib.BranchMeasurable
public import Mathlib.Probability.Process.Adapted
public import QD.Lib.BranchRegularity.LeftLimit
public import QD.Lib.BranchRegularity.PathRight

/-!
# Library: the trace field selected on the branch of Proposition 5.1

The trace field on the branch of Proposition 5.1 selected from the input itself (zero where no branch exists): it agrees with every
trace field on the branch (`branchSel_eq`, uniqueness), it is measurable in a measurable Hermitian input (`measurable_branchSel`),
hence adapted along an adapted input (`stronglyAdapted_branchSel`), and it is continuous along a continuous input on a set of times
where the branch exists with the bounds of the evolution (`continuousOn_branchSel`). (Moved from the proof of Proposition 11.5.)
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.BranchSel

open QD.Lib.BranchRegularity QD.Lib.BranchMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The trace field on the branch of Proposition 5.1 of the input `H` at time `s` and parameter `z`, zero where none exists.
-/
noncomputable def branchSel (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ := by
  classical
  exact if h : ∃ g, M4.IsStabilityBranch H S s z g then h.choose else 0

lemma branchSel_spec {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ∃ g, M4.IsStabilityBranch H S s z g) : M4.IsStabilityBranch H S s z (branchSel S s z H) := by
  unfold branchSel
  split_ifs
  exact h.choose_spec

lemma branchSel_of_not {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ¬ ∃ g, M4.IsStabilityBranch H S s z g) : branchSel S s z H = 0 := by
  simp [branchSel, h]

/-- The selected trace field is every trace field on the branch (uniqueness of the branch, Proposition 5.1).
-/
lemma branchSel_eq (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hg : M4.IsStabilityBranch H (walkMatrix c Λ) s z g) : branchSel (walkMatrix c Λ) s z H = g :=
  branch_unique hstab hc0 hc1 hbox hc hdeg hM hH hs0 hs1 (branchSel_spec ⟨g, hg⟩) hg

/-- **The inputs with a branch form a Borel set**: the branch is cut out by closed conditions inside the open set `BranchOpen`. -/
lemma measurableSet_exists_branch (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) :
    MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g, M4.IsStabilityBranch H S s z g} := by
  let A : Set ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) := {p | M4.IsStabilityBranch (Matrix.of p.1) S s z p.2}
  have c1 : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) =>
      ((Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2) := continuous_fst.prodMk continuous_snd
  have hV : IsOpen {p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) | BranchOpen (Matrix.of p.1) S s z p.2} :=
    (isOpen_branchOpen (M := M) S s z).preimage c1
  have hA : MeasurableSet (Prod.fst '' A) := by
    refine measurableSet_image_of_seqClosed hV (fun p hp => branchOpen_of_branch hp) ?_ continuous_fst
    intro x p hx hxp hpV
    have h1 : Tendsto (fun k => Matrix.of (x k).1) atTop (𝓝 (Matrix.of p.1)) := (continuous_fst.tendsto p).comp hxp
    have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    exact branch_of_tendsto h1 h2 (fun k => hx k) hpV
  have hφ : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (Matrix.of.symm H : Λ × Fin M → Λ × Fin M → ℂ) :=
    measurable_id
  refine (hφ hA).congr ?_
  ext H
  simp only [mem_preimage, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpe⟩
    have e : Matrix.of p.1 = H := by rw [hpe]; rfl
    exact ⟨p.2, e ▸ hp⟩
  · rintro ⟨g, hg⟩
    exact ⟨(Matrix.of.symm H, g), hg, rfl⟩

/-- **The selected trace field of a measurable Hermitian input is measurable.** -/
theorem measurable_branchSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) {z : ℂ} {α : Type*} {mα : MeasurableSpace α}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable H) (hH : ∀ a, (H a).IsHermitian) :
    Measurable fun a => branchSel (walkMatrix c Λ) s z (H a) := by
  set E := H ⁻¹' {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g, M4.IsStabilityBranch H (walkMatrix c Λ) s z g}
  have hE : MeasurableSet E := hHm (measurableSet_exists_branch _ s z)
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · exact measurable_branch hstab hc0 hc1 hbox hc hdeg hM hs (hHm.comp measurable_subtype_coe) (fun a => hH a.1)
      fun a => branchSel_spec a.2
  · have e : Eᶜ.domRestrict (fun a => branchSel (walkMatrix c Λ) s z (H a)) = fun _ => 0 := by
      funext a
      exact branchSel_of_not a.2
    rw [e]
    exact measurable_const

/-- **The selected trace field is continuous** along an input continuous on a set of times where the branch exists with the
bounds of the evolution (the argument of Lemma 5.3, through `branch_limit_eq`). -/
theorem continuousOn_branchSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {m : ℂ}
    (hm : η = 0 → m = mscBoundary E) {n : ℕ} {I : Set ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHc : ContinuousOn H I) (hHerm : ∀ t ∈ I, (H t).IsHermitian) (hT : ∀ t ∈ I, (t : ℝ) ≤ 1)
    (hT1 : η = 0 → ∀ t ∈ I, (t : ℝ) < 1)
    (hbr : ∀ t ∈ I, ∃ g, M4.IsStabilityBranch (H t) (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hev : ∀ t ∈ I, M4.EvolutionCore (walkMatrix c Λ) t η m n R ε₂
      (shiftedResolvent (H t) (walkMatrix c Λ) t ⟨E, η⟩ (branchSel (walkMatrix c Λ) t ⟨E, η⟩ (H t)))
      (branchSel (walkMatrix c Λ) t ⟨E, η⟩ (H t))) :
    ContinuousOn (fun t : ℝ≥0 => branchSel (walkMatrix c Λ) (t : ℝ) ⟨E, η⟩ (H t)) I := by
  intro t ht
  refine tendsto_iff_seq_tendsto.2 fun x hx => tendsto_of_subseq_tendsto fun ns hns => ?_
  have hxn : Tendsto (fun k => x (ns k)) atTop (𝓝[I] t) := hx.comp hns
  have hxI : ∀ᶠ k in atTop, x (ns k) ∈ I := hxn.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxI
  have hv : Tendsto (fun k => x (ns (k + N))) atTop (𝓝[I] t) := hxn.comp (tendsto_add_atTop_nat N)
  have hvI : ∀ k, x (ns (k + N)) ∈ I := fun k => hN _ (Nat.le_add_left N k)
  have hv' : Tendsto (fun k => ((x (ns (k + N)) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.1 hv).1
  have hHv : Tendsto (fun k => H (x (ns (k + N)))) atTop (𝓝 (H t)) := (hHc t ht).tendsto.comp hv
  obtain ⟨-, φ, hφ, hgφ, -⟩ := branch_limit_eq hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm hv'
    (fun k => ⟨(x (ns (k + N))).2, hT _ (hvI k)⟩) (fun h0 => hT1 h0 t ht) hHv (hHerm t ht)
    (fun h => branchSel_spec h) (fun k => branchSel_spec (hbr _ (hvI k))) (fun k => hev _ (hvI k))
  exact ⟨fun k => φ k + N, hgφ⟩

end QD.Lib.BranchSel
