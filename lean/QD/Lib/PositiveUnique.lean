module

public import QD.Lib.BranchSel
public import QD.Lib.UpperUniqueHermitian

/-!
# Library: uniqueness of the positive branch for a Hermitian input (proof of Proposition 5.1)

Two positive branches at a real energy are both limits of solutions at `E + iη` given by the implicit function theorem; these
solutions have positive imaginary part by the Ward identity, so they agree by the uniqueness of the upper solution. Hence the
trace field `QD.Lib.BranchSel.branchSel` selected from a Hermitian input is every trace field on the branch, and it is measurable
in a measurable Hermitian input. No hypothesis is used.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix

namespace QD.Lib.PositiveUnique

open QD.Lib.Resolvent QD.Lib.UpperUnique QD.Lib.BranchSel QD.Lib.BranchMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A positive branch at `E` is the limit, as `η ↓ 0`, of solutions at `E + iη` with positive imaginary part. -/
lemma exists_upper_approach (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ}
    {s E : ℝ} (hs0 : 0 ≤ s) {g : Λ → ℂ} (h : IsPositiveBranch H S s E g) :
    ∃ f : ℝ → Λ → ℂ, Tendsto f (𝓝[>] 0) (𝓝 g) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), SolvesShifted H S s ⟨E, η⟩ (f η) ∧ ∀ x, 0 ≤ (f η x).im := by
  obtain ⟨hs1, hsol, hSpos, hJ⟩ := h
  have hτ : 0 < 1 - s := sub_pos.2 hs1
  set p₀ : ℂ × ℂ := ((E : ℂ), ((1 - s : ℝ) : ℂ)) with hp₀
  have hAu : IsUnit (arg H S p₀ g) := hsol.1
  have htr : g = traceMap H S p₀ g := funext hsol.2
  obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_branch H S p₀ g hAu htr hJ
  set p : ℝ → ℂ × ℂ := fun η => (⟨E, η⟩, ((1 - s : ℝ) : ℂ)) with hpdef
  have hpc : Continuous p := by
    have e : (fun η : ℝ => (⟨E, η⟩ : ℂ)) = fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I := by
      funext η
      apply Complex.ext <;> simp
    have hz : Continuous fun η : ℝ => (⟨E, η⟩ : ℂ) := by
      rw [e]
      fun_prop
    exact hz.prodMk continuous_const
  have hp0 : p 0 = p₀ := Prod.ext (Complex.ext rfl rfl) rfl
  have htp : Tendsto p (𝓝 0) (𝓝 p₀) := hp0 ▸ hpc.tendsto 0
  have hψp : Tendsto (fun η => ψ (p η)) (𝓝 0) (𝓝 g) := hψ0 ▸ hψc.tendsto.comp htp
  have hpos : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x, 0 < (1 - s) * (S *ᵥ fun y => (ψ (p η) y).im) x := by
    refine eventually_all.2 fun x => ?_
    have hc : Continuous fun v : Λ → ℂ => (1 - s) * (S *ᵥ fun y => (v y).im) x := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact ((hc.tendsto g).comp hψp).eventually (lt_mem_nhds (mul_pos hτ (hSpos x)))
  refine ⟨fun η => ψ (p η), hψp.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((htp.eventually hψ).and hpos)] with η hη h
  have hη0 : (0 : ℝ) < η := hη
  have hsolψ : SolvesShifted H S s ⟨E, η⟩ (ψ (p η)) := ⟨h.1.1, fun x => congrFun h.1.2 x⟩
  have hs1' : s ≤ 1 := hs1.le
  have hw := (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH S) s hs0 hs1' ⟨E, η⟩ hη0.le _ hsolψ
    fun x => add_pos hη0 (h.2 x)
  exact ⟨hsolψ, fun x => (hw.pos x).le⟩

/-- **The positive branch is unique** for a Hermitian input on the walk and `M ≥ 1`. -/
lemma positiveBranch_unique (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s E : ℝ} (hs0 : 0 ≤ s) {g g' : Λ → ℂ}
    (h : IsPositiveBranch H (walkMatrix cf Λ) s E g) (h' : IsPositiveBranch H (walkMatrix cf Λ) s E g') : g = g' := by
  obtain ⟨f, hf, hfev⟩ := exists_upper_approach hM hH hs0 h
  obtain ⟨f', hf', hfev'⟩ := exists_upper_approach hM hH hs0 h'
  have heq : f =ᶠ[𝓝[>] (0 : ℝ)] f' := by
    filter_upwards [self_mem_nhdsWithin, hfev, hfev'] with η hη h1 h2
    exact upper_unique (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg)
      (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH _) hs0 h.1.le
      (show 0 < (⟨E, η⟩ : ℂ).im from hη) h1.1 h1.2 h2.1 h2.2
  exact tendsto_nhds_unique (hf.congr' heq) hf'

/-- **The stability branch is unique** at times `0 ≤ s < 1`, for a Hermitian input on the walk and `M ≥ 1`. -/
lemma stabilityBranch_unique (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} {g g' : Λ → ℂ} (h : M4.IsStabilityBranch H (walkMatrix cf Λ) s z g)
    (h' : M4.IsStabilityBranch H (walkMatrix cf Λ) s z g') : g = g' := by
  rcases h with h | ⟨hz, h⟩ <;> rcases h' with h' | ⟨hz', h'⟩
  · exact QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf hdeg hs0 hs1 h h'
  · exact absurd hz' h.1.ne'
  · exact absurd hz h'.1.ne'
  · exact positiveBranch_unique hM hH hcf hdeg hs0 h h'

/-- The selected trace field is every trace field on the branch. -/
lemma branchSel_eq_of_branch (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} {g : Λ → ℂ} (hg : M4.IsStabilityBranch H (walkMatrix cf Λ) s z g) :
    branchSel (walkMatrix cf Λ) s z H = g :=
  stabilityBranch_unique hM hH hcf hdeg hs0 hs1 (branchSel_spec ⟨g, hg⟩) hg

/-- The inputs with a branch whose trace field lies in a given closed set form a Borel set. -/
lemma measurableSet_exists_branch_mem (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) {C : Set (Λ → ℂ)} (hC : IsClosed C) :
    MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g ∈ C, M4.IsStabilityBranch H S s z g} := by
  let A : Set ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) :=
    {p | M4.IsStabilityBranch (Matrix.of p.1) S s z p.2 ∧ p.2 ∈ C}
  have c1 : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) =>
      ((Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2) := continuous_fst.prodMk continuous_snd
  have hV : IsOpen {p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) | BranchOpen (Matrix.of p.1) S s z p.2} :=
    (isOpen_branchOpen (M := M) S s z).preimage c1
  have hA : MeasurableSet (Prod.fst '' A) := by
    refine measurableSet_image_of_seqClosed hV (fun p hp => branchOpen_of_branch hp.1) ?_ continuous_fst
    intro x p hx hxp hpV
    have h1 : Tendsto (fun k => Matrix.of (x k).1) atTop (𝓝 (Matrix.of p.1)) := (continuous_fst.tendsto p).comp hxp
    have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    exact ⟨branch_of_tendsto h1 h2 (fun k => (hx k).1) hpV,
      hC.mem_of_tendsto h2 (Eventually.of_forall fun k => (hx k).2)⟩
  have hφ : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (Matrix.of.symm H : Λ × Fin M → Λ × Fin M → ℂ) :=
    measurable_id
  refine (hφ hA).congr ?_
  ext H
  simp only [mem_preimage, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpe⟩
    have e : Matrix.of p.1 = H := by rw [hpe]; rfl
    exact ⟨p.2, hp.2, e ▸ hp.1⟩
  · rintro ⟨g, hgC, hg⟩
    exact ⟨(Matrix.of.symm H, g), ⟨hg, hgC⟩, rfl⟩

/-- **The selected trace field of a measurable Hermitian input is measurable.** -/
theorem measurable_branchSel_hermitian (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (z : ℂ) {α : Type*} {mα : MeasurableSpace α}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable H) (hH : ∀ a, (H a).IsHermitian) :
    Measurable fun a => branchSel (walkMatrix cf Λ) s z (H a) := by
  classical
  refine measurable_of_isClosed fun C hC => ?_
  have e : (fun a => branchSel (walkMatrix cf Λ) s z (H a)) ⁻¹' C =
      H ⁻¹' {H | ∃ g ∈ C, M4.IsStabilityBranch H (walkMatrix cf Λ) s z g} ∪
        (H ⁻¹' {H | ∃ g, M4.IsStabilityBranch H (walkMatrix cf Λ) s z g})ᶜ ∩ {_a | (0 : Λ → ℂ) ∈ C} := by
    ext a
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases h : ∃ g, M4.IsStabilityBranch (H a) (walkMatrix cf Λ) s z g
    · constructor
      · exact fun hc => Or.inl ⟨_, hc, branchSel_spec h⟩
      · rintro (⟨g, hgC, hg⟩ | ⟨hn, -⟩)
        · rwa [branchSel_eq_of_branch hM (hH a) hcf hdeg hs0 hs1 hg]
        · exact absurd h hn
    · rw [branchSel_of_not h]
      constructor
      · exact fun hc => Or.inr ⟨h, hc⟩
      · rintro (⟨g, -, hg⟩ | ⟨-, hc⟩)
        · exact absurd ⟨g, hg⟩ h
        · exact hc
  rw [e]
  exact (hHm (measurableSet_exists_branch_mem _ s z hC)).union
    ((hHm (measurableSet_exists_branch _ s z)).compl.inter (MeasurableSet.const _))

end QD.Lib.PositiveUnique
