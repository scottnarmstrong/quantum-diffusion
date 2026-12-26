module

public import QD.Proofs.Propagation.BadMomentProg
public import QD.Proofs.Propagation.BadMomentNoise

/-!
# Proposition 11.1, Step 2: the noise of (7.47) at the canonical branch

proof of Proposition 11.1 (Proposition 11.5 (c) and Lemma 7.12 on a doubling interval, read at the branch of
Proposition 5.1 along the path up to the stop). `fc_event` takes the resolvents `resOf S (H t ω) t z` of the choice-defined
branch.
They agree on the window `(s_a, τ]` with the progressive process `resWin` (the resolvent cut off outside `[s_a, τ]` and on the
paths with `τ ≤ s_a`), by definition; `resWin` is progressive because, at a fixed time, the branch is measurable where it exists
(uniqueness, Proposition 5.1) and the resolvent is continuous on `[s_a, τ(ω)]` (`progressive_window`). The noise of (7.47)
only reads the resolvents on `(s_a, τ]`, so `NoiseOK` holds at `resOf` (`noiseOK_resOf`), and `ExistDampedMoment` gives the
damped
moments `Y` of `fc_event` (`exists_dampedFamily`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Matrix

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The resolvent of the branch on the window `[s_a, τ]` of the paths with `s_a < τ`, and `0` elsewhere. -/
noncomputable def resWin (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (sa : ℝ≥0)
    (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if sa ≤ t ∧ t ≤ τ ω then (if sa < τ ω then resOf S (H t ω) t z else 0) else 0

lemma resWin_eq {S : Matrix Λ Λ ℝ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {sa : ℝ≥0} {τ : Ω → ℝ≥0}
    {t : ℝ≥0} {ω : Ω} (h1 : sa ≤ t) (h2 : t ≤ τ ω) (h3 : sa < τ ω) : resWin S H z sa τ t ω = resOf S (H t ω) t z := by
  simp only [resWin, h1, h2, h3, and_self, ite_true]

/-- The set of the paths alive at `u` whose window is not reduced to `s_a` is known at `u`. -/
lemma measurableSet_alive {sa u : ℝ≥0} (hu : sa ≤ u) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) :
    MeasurableSet[ℱ u] {ω | u ≤ τ ω ∧ sa < τ ω} := by
  have h1 : MeasurableSet[ℱ u] {ω | (τ ω : WithTop ℝ≥0) < u} := hτ.measurableSet_lt u
  have h2 : MeasurableSet[ℱ u] {ω | (τ ω : WithTop ℝ≥0) ≤ sa} := ℱ.mono hu _ (hτ sa)
  refine (h1.compl.inter h2.compl).congr (Set.ext fun ω => ?_)
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, not_le, WithTop.coe_le_coe,
    WithTop.coe_lt_coe]

variable (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond}
  (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
include hstab hc0 hc1 hbox hc hdeg hM

/-- **The windowed resolvent of the branch is progressive.** -/
theorem progressive_resWin {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {sa : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hH : ∀ t, sa ≤ t → Measurable[ℱ t] (H t))
    (h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1)
    (hbr : ∀ ω, sa < τ ω → ∀ t, sa ≤ t → t ≤ τ ω →
      (H t ω).IsHermitian ∧ ∃ g, M4.IsStabilityBranch (H t ω) (walkMatrix c Λ) t z g)
    (hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t ω) t z) (Set.Icc sa (τ ω))) :
    IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (resWin (walkMatrix c Λ) H z sa τ t ω) := by
  classical
  set f : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun t ω =>
    Matrix.of.symm (if sa < τ ω then resOf (walkMatrix c Λ) (H t ω) t z else 0)
  have e : (fun t ω => Matrix.of.symm (resWin (walkMatrix c Λ) H z sa τ t ω)) =
      fun t ω => if sa ≤ t ∧ t ≤ τ ω then f t ω else 0 := by
    funext t ω
    simp only [resWin, f]
    split_ifs <;> rfl
  rw [e]
  refine progressive_window hτ (fun u hu => ?_) (fun ω => ?_)
  · have hA := measurableSet_alive hu hτ
    by_cases hu1 : (u : ℝ) ≤ 1
    · have hm := measurable_resOf_on (m := ℱ u) hstab hc0 hc1 hbox hc hdeg hM (s := u) (z := z) ⟨u.2, hu1⟩ hA (hH u hu)
        (fun ω hω => hbr ω hω.2 u hu hω.1)
      have e' : (fun ω => if u ≤ τ ω then f u ω else 0) = fun ω =>
          Matrix.of.symm (if ω ∈ {ω | u ≤ τ ω ∧ sa < τ ω} then resOf (walkMatrix c Λ) (H u ω) u z else 0) := by
        funext ω
        simp only [f, Set.mem_ofPred_eq]
        by_cases h₁ : u ≤ τ ω <;> by_cases h₂ : sa < τ ω <;> simp [h₁, h₂]
      rw [e']
      exact hm
    · have e' : (fun ω => if u ≤ τ ω then f u ω else 0) = fun _ => 0 := by
        funext ω
        have : ¬ u ≤ τ ω := fun h => hu1 (h1 ω u h)
        simp only [this, ite_false]
      rw [e']
      exact measurable_const
  · by_cases hs : sa < τ ω
    · have e' : (fun t => f t ω) = fun t => Matrix.of.symm (resOf (walkMatrix c Λ) (H t ω) t z) := by
        funext t
        simp only [f, hs, ite_true]
      rw [e']
      exact (hres ω hs).comp continuous_id.continuousOn (Set.mapsTo_id _)
    · refine Set.Subsingleton.continuousOn ?_ _
      intro x hx y hy
      have hx' := hx.1.trans hx.2
      have hy' := hy.1.trans hy.2
      have := not_lt.1 hs
      exact le_antisymm (hx.2.trans (this.trans hy.1)) (hy.2.trans (this.trans hx.1))

omit hstab hc0 hc1 hbox hc hdeg hM in
/-- The noise of (7.47) only reads the resolvents on `(s_a, τ]`. -/
lemma dampedNoise_resWin (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ)
    (sa : ℝ≥0) (τ : Ω → ℝ≥0) :
    dampedNoise S η i sa τ (fun t ω => resOf S (H t ω) t z) (fun t ω => (resOf S (H t ω) t z)ᴴ) =
      dampedNoise S η i sa τ (resWin S H z sa τ) (fun t ω => (resWin S H z sa τ t ω)ᴴ) := by
  funext ι t ω
  unfold dampedNoise
  by_cases h : sa < t ∧ t ≤ τ ω
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [resWin_eq h.1.le h.2 (h.1.trans_le h.2)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **`NoiseOK` at the resolvents of the canonical branch**, on a window along which the branch exists, its resolvent is
continuous and the Jacobians at both resolvents are invertible. -/
theorem noiseOK_resOf {P : Measure Ω} {η : ℝ} (i : Fin 3) {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ}
    {sa : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (hH : ∀ t, sa ≤ t → Measurable[ℱ t] (H t)) (h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1)
    (hpos : ∀ ω (u : ℝ≥0), sa ≤ u → u ≤ τ ω → 0 < 1 - (u : ℝ) + η)
    (hbr : ∀ ω, sa < τ ω → ∀ t, sa ≤ t → t ≤ τ ω →
      (H t ω).IsHermitian ∧ ∃ g, M4.IsStabilityBranch (H t ω) (walkMatrix c Λ) t z g)
    (hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t ω) t z) (Set.Icc sa (τ ω)))
    (hu : ∀ ω, sa < τ ω → ∀ t, sa ≤ t → t ≤ τ ω →
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf (walkMatrix c Λ) (H t ω) t z) (resOf (walkMatrix c Λ) (H t ω) t z) *
        cplx (walkMatrix c Λ))) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ *
        cplx (walkMatrix c Λ)))) :
    NoiseOK P ℱ (walkMatrix c Λ) η i sa τ (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z)
      (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ) := by
  set S := walkMatrix c Λ
  have hp := progressive_resWin hstab hc0 hc1 hbox hc hdeg hM hτ hH h1 hbr hres
  have hpc : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm ((resWin S H z sa τ t ω)ᴴ) := by
    intro j
    have hcj : Continuous fun A : Λ × Fin M → Λ × Fin M → ℂ =>
        (Matrix.of.symm ((Matrix.of A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ) : Λ × Fin M → Λ × Fin M → ℂ) :=
      continuous_id.matrix_conjTranspose
    exact hcj.comp_stronglyMeasurable (hp j)
  have hcont : ∀ ω ι, ContinuousOn (fun t : ℝ => pairNoise S (t.toNNReal : ℝ) (resWin S H z sa τ t.toNNReal ω)
      (resWin S H z sa τ t.toNNReal ω)ᴴ ι) (Set.Icc (sa : ℝ) (τ ω)) := by
    intro ω ι
    by_cases hs : sa < τ ω
    · have hmem : ∀ r ∈ Set.Icc (sa : ℝ) (τ ω), sa ≤ r.toNNReal ∧ r.toNNReal ≤ τ ω := fun r hr => by
        have hr0 : 0 ≤ r := sa.coe_nonneg.trans hr.1
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.2
      have hmap : Set.MapsTo (fun r : ℝ => r.toNNReal) (Set.Icc (sa : ℝ) (τ ω)) (Set.Icc sa (τ ω)) :=
        fun r hr => hmem r hr
      have hR : ContinuousOn (fun r : ℝ => resOf S (H r.toNNReal ω) r.toNNReal z) (Set.Icc (sa : ℝ) (τ ω)) :=
        (hres ω hs).comp continuous_real_toNNReal.continuousOn hmap
      have hRc : ContinuousOn (fun r : ℝ => (resOf S (H r.toNNReal ω) r.toNNReal z)ᴴ) (Set.Icc (sa : ℝ) (τ ω)) :=
        continuous_id.matrix_conjTranspose.comp_continuousOn hR
      have hpn := continuousOn_pairNoise S ι (NNReal.continuous_coe.comp continuous_real_toNNReal) hR hRc
        (fun r hr => (hu ω hs _ (hmem r hr).1 (hmem r hr).2).1) (fun r hr => (hu ω hs _ (hmem r hr).1 (hmem r hr).2).2)
      refine hpn.congr fun r hr => ?_
      simp only [Function.comp_apply, resWin_eq (hmem r hr).1 (hmem r hr).2 hs]
    · refine Set.Subsingleton.continuousOn ?_ _
      intro x hx y hy
      have := NNReal.coe_le_coe.2 (not_lt.1 hs)
      exact le_antisymm (hx.2.trans (this.trans hy.1)) (hy.2.trans (this.trans hx.1))
  have hN := noiseOK_of (P := P) S i hτ hp hpc hpos (ae_of_all _ fun ω ι => hcont ω ι)
  unfold NoiseOK at hN ⊢
  rw [dampedNoise_resWin]
  exact hN

end QD.Propagation
