module

public import QD.Proofs.Propagation.Bridge
public import QD.Lib.TraceCalculus
public import QD.Lib.BranchRegularity.Limit

/-!
# Proposition 11.1, Step 3: the branch extends past first contact

Source: ("For fixed `n`, compactness and the implicit function theorem at a limit point, with uniqueness by
Proposition 5.1, extend the branch through first contact") and (the extension "proved after
(11.9)"). At a state `(t, H)` with a branch `g` of Proposition 5.1 whose Jacobian `1 - τ X⁺⁺ S` is invertible,
with `Im g > 0` at an upper parameter (a bound of Definition 8.9) and `t < 1` at a real one, the implicit function theorem
(`QD.Lib.TraceCalculus.exists_shiftSolution`, built on `QD.Lib.Implicit`) gives a solution `φ` near `(t, H)`, continuous at
`(t, H)` and equal to `g` there; the open conditions (`Im φ > 0`, resp. `S Im φ > 0`, `s < 1` and the invertible Jacobian) keep it
a branch of Proposition 5.1 nearby (`exists_branch_nhds`). Along a continuous Hermitian input the canonical branch `branchOf` is
therefore continuous at `t`, and so is its resolvent (`continuousAt_branchOf_path`, `continuousAt_res_path`), on both sides of
`t`: the branch exists just after the first contact.
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Membership in the good set of the trace equation, read with the shifted resolvent. -/
lemma mem_shiftGood_iff (S : Matrix Λ Λ ℝ) (z : ℂ) (x : QD.Lib.TraceCalculus.State Λ M) (g : Λ → ℂ) :
    (x, g) ∈ shiftGood S S z ↔ IsUnit (shiftedArg (Matrix.of x.2) S x.1 z g) ∧
      IsUnit (1 - ((1 - x.1 : ℝ) : ℂ) • (twoRes (shiftedResolvent (Matrix.of x.2) S x.1 z g)
        (shiftedResolvent (Matrix.of x.2) S x.1 z g) * cplx S)) := by
  rw [← goodSet_eq_shiftGood]
  rfl

/-- The fixed point of the trace equation, read with the shifted resolvent. -/
lemma siteTraces_shiftRes (S : Matrix Λ Λ ℝ) (z : ℂ) (x : QD.Lib.TraceCalculus.State Λ M) (g : Λ → ℂ) :
    siteTraces (shiftRes S S z x g) = siteTraces (shiftedResolvent (Matrix.of x.2) S x.1 z g) := by
  rw [← resAt_eq_shiftRes]
  rfl

/-- **The branch near a nondegenerate branch** (the implicit function theorem). -/
theorem exists_branch_nhds {S : Matrix Λ Λ ℝ} {z : ℂ} {t : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hb : M4.IsStabilityBranch H S t z g) (him : 0 < z.im → ∀ x, 0 < (g x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S))) :
    ∃ φ : QD.Lib.TraceCalculus.State Λ M → Λ → ℂ, ContinuousAt φ (t, Matrix.of.symm H) ∧ φ (t, Matrix.of.symm H) = g ∧
      ∀ᶠ y in 𝓝 (t, Matrix.of.symm H), M4.IsStabilityBranch (Matrix.of y.2) S y.1 z (φ y) := by
  set x₀ : QD.Lib.TraceCalculus.State Λ M := (t, Matrix.of.symm H) with hx₀
  have hsolve : SolvesShifted H S t z g := by
    rcases hb with h | ⟨h0, h⟩
    · exact h.2.1
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
      rw [← e]
      exact h.2.1
  have hgood : (x₀, g) ∈ shiftGood S S z := (mem_shiftGood_iff S z x₀ g).2 ⟨hsolve.1, hjac⟩
  have hfix : g = siteTraces (shiftRes S S z x₀ g) := by
    rw [siteTraces_shiftRes]
    funext x
    exact hsolve.2 x
  obtain ⟨U, φ, Ψ, hU, hKU, hφ, -, hK, hsol, hF⟩ := exists_shiftSolution S S z (M := M) {x₀} (fun _ => g)
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact ⟨hgood, hfix⟩)
    (fun p hp ψ _ h0 _ => Eventually.of_forall fun y hy => by
      rw [Set.mem_singleton_iff.1 hy, ← Set.mem_singleton_iff.1 hp]; exact h0)
  have hx₀U : x₀ ∈ U := hKU rfl
  have hφc : ContinuousAt φ x₀ := (hφ.continuousOn.continuousAt (hU.mem_nhds hx₀U))
  have hφ₀ : φ x₀ = g := hK x₀ rfl
  refine ⟨φ, hφc, hφ₀, ?_⟩
  have hUe : ∀ᶠ y in 𝓝 x₀, y ∈ U := hU.mem_nhds hx₀U
  have hsolv : ∀ᶠ y in 𝓝 x₀, SolvesShifted (Matrix.of y.2) S y.1 z (φ y) ∧
      IsUnit (1 - ((1 - y.1 : ℝ) : ℂ) • (twoRes (shiftedResolvent (Matrix.of y.2) S y.1 z (φ y))
        (shiftedResolvent (Matrix.of y.2) S y.1 z (φ y)) * cplx S)) := by
    filter_upwards [hUe] with y hy
    obtain ⟨hu, hj⟩ := (mem_shiftGood_iff S z y (φ y)).1 (hsol y hy)
    have hfy : φ y = siteTraces (shiftRes S S z y (φ y)) := (hF y hy).2.1
    rw [siteTraces_shiftRes] at hfy
    exact ⟨⟨hu, fun x => congrFun hfy x⟩, hj⟩
  rcases hb with hup | ⟨h0, hpb⟩
  · -- an upper parameter: `Im φ > 0` nearby
    have hz := hup.1
    have him' : ∀ᶠ y in 𝓝 x₀, ∀ x, 0 < (φ y x).im := by
      refine eventually_all.2 fun x => ?_
      have hc : ContinuousAt (fun y => (φ y x).im) x₀ :=
        Complex.continuous_im.continuousAt.comp ((continuous_apply x).continuousAt.comp hφc)
      refine hc.eventually (lt_mem_nhds ?_)
      simp only [hφ₀]
      exact him hz x
    filter_upwards [hsolv, him'] with y hy hy'
    exact Or.inl ⟨hz, hy.1, fun x => (hy' x).le⟩
  · -- a real parameter: `s < 1` and `S Im φ > 0` nearby
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    have ht1 : ∀ᶠ y in 𝓝 x₀, y.1 < 1 :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds (show x₀.1 < 1 from hpb.1))
    have hS : ∀ᶠ y in 𝓝 x₀, ∀ x, 0 < (S *ᵥ fun w => (φ y w).im) x := by
      refine eventually_all.2 fun x => ?_
      have hc : ContinuousAt (fun y => (S *ᵥ fun w => (φ y w).im) x) x₀ := by
        have h1 : ContinuousAt (fun y => fun w => (φ y w).im) x₀ :=
          continuousAt_pi.2 fun w => Complex.continuous_im.continuousAt.comp ((continuous_apply w).continuousAt.comp hφc)
        exact (continuous_apply x).continuousAt.comp ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.comp h1)
      refine hc.eventually (lt_mem_nhds ?_)
      simp only [hφ₀]
      exact hpb.2.2.1 x
    filter_upwards [hsolv, ht1, hS] with y hy hy1 hyS
    refine Or.inr ⟨h0, hy1, ?_, hyS, ?_⟩
    · rw [e]
      exact hy.1
    · rw [e]
      exact hy.2

/-- **Along a continuous input** the branch extends to a branch near `t`, continuous at `t`. -/
theorem exists_branch_path {S : Matrix Λ Λ ℝ} {z : ℂ} {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ}
    (hH : ContinuousAt H t) {g : Λ → ℂ} (hb : M4.IsStabilityBranch (H t) S t z g) (him : 0 < z.im → ∀ x, 0 < (g x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) S t z g) (shiftedResolvent (H t) S t z g) * cplx S))) :
    ∃ gp : ℝ → Λ → ℂ, ContinuousAt gp t ∧ gp t = g ∧ ∀ᶠ u in 𝓝 t, M4.IsStabilityBranch (H u) S u z (gp u) := by
  obtain ⟨φ, hφc, hφ₀, hev⟩ := exists_branch_nhds hb him hjac
  have hp : ContinuousAt (fun u : ℝ => ((u, Matrix.of.symm (H u)) : QD.Lib.TraceCalculus.State Λ M)) t :=
    continuousAt_id.prodMk hH
  refine ⟨fun u => φ (u, Matrix.of.symm (H u)),
    ContinuousAt.comp (f := fun u : ℝ => ((u, Matrix.of.symm (H u)) : QD.Lib.TraceCalculus.State Λ M)) hφc hp, hφ₀, ?_⟩
  exact hp.eventually hev

/-- **The canonical branch is continuous at a nondegenerate branch** along a continuous Hermitian input. -/
theorem continuousAt_branchOf_path (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (hH : ContinuousAt H t)
    (hHerm : ∀ᶠ u in 𝓝 t, (H u).IsHermitian) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
    (him : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) * cplx (walkMatrix c Λ)))) :
    ContinuousAt (fun u => branchOf (walkMatrix c Λ) (H u) u z) t := by
  obtain ⟨gp, hgc, hg0, hev⟩ := exists_branch_path hH hb him hjac
  have hloc : ∀ᶠ u in 𝓝 t, branchOf (walkMatrix c Λ) (H u) u z = gp u := by
    filter_upwards [hev, hHerm, lt_mem_nhds ht0, gt_mem_nhds ht1] with u hu hHu hu0 hu1
    exact branchOf_eq hstab hc0 hc1 hbox hc hdeg hM hHu hu0.le hu1.le hu
  exact (continuousAt_congr hloc).2 hgc

/-- **The resolvent of the canonical branch is continuous at a nondegenerate branch** along a continuous Hermitian input. -/
theorem continuousAt_res_path (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (hH : ContinuousAt H t)
    (hHerm : ∀ᶠ u in 𝓝 t, (H u).IsHermitian) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
    (him : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) * cplx (walkMatrix c Λ)))) :
    ContinuousAt (fun u => shiftedResolvent (H u) (walkMatrix c Λ) u z (branchOf (walkMatrix c Λ) (H u) u z)) t := by
  have hg := continuousAt_branchOf_path hstab hc0 hc1 hbox hc hdeg hM hH hHerm ht0 ht1 hb him hjac
  have hunit : IsUnit (shiftedArg (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) := by
    rcases hb with h | ⟨h0, h⟩
    · exact h.2.1.1
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
      have := h.2.1.1
      rwa [e] at this
  have hq : ContinuousAt (fun u => (H u, u, branchOf (walkMatrix c Λ) (H u) u z)) t :=
    hH.prodMk (continuousAt_id.prodMk hg)
  exact ContinuousAt.comp (f := fun u => (H u, u, branchOf (walkMatrix c Λ) (H u) u z))
    (QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (q := (H t, t, branchOf (walkMatrix c Λ) (H t) t z)) hunit) hq

end QD.Propagation
