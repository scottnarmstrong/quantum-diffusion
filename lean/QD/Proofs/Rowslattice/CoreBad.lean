module

public import QD.Proofs.Rowslattice.ConfMesh
public import QD.Proofs.Rowslattice.Transfer

/-!
# Proposition 18.2, piece (a): the bad sets of `CoreAt`

The annealed bad set `R` of the product is the failure of Proposition 17.1 at one of the mesh
energies or of the lag event; the fixed-field bad set of an admissible field is the failure of x.rows-event or Lemma 18.6 at a
mesh energy, of Proposition 15.1, or of Proposition 15.2 at one of the sources (`univ` for the other fields, a null set by (C3)).
`coreAt_of_events`
assembles `CoreAt` from the failure bounds of these events and the membership in `T` on their intersection.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.Rowslattice

variable {M : ℕ}

/-- **`CoreAt` from the events.** -/
lemma coreAt_of_events {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ}
    {μc : Measure Cond} {C : ℝ} {r : ℕ} {T : Set (Mat M)} (hT : MeasurableSet T) {a b : ℝ} (hab : a ≤ b)
    (hd : b - a ≤ 4) (hr : 1 ≤ (r : ℝ)) (adm : Cond → Prop) (hadm : ∀ᵐ cf ∂μc, adm cf)
    (Rs : ℝ → Cond × Ω₁ → Prop) (Lg : Cond × Ω₁ → Prop) (Ev Te : Cond → ℝ → Ω₁ → Prop) (G : Cond → Ω₁ → Prop)
    (Sx : Finset Site) (Bd : Cond → Site → Ω₁ → Prop) {CR aL Ce Ct bG bB : ℝ} (hCR : 0 ≤ CR) (haL : 0 ≤ aL)
    (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct) (hbG : 0 ≤ bG) (hbB : 0 ≤ bB)
    (hRs : ∀ E ∈ energyMesh a b r, (μc.prod P₁) {p | ¬ Rs E p} ≤ ENNReal.ofReal (CR * (r : ℝ) ^ (-confD)))
    (hLg : (μc.prod P₁) {p | ¬ Lg p} ≤ ENNReal.ofReal aL)
    (hEv : ∀ cf, adm cf → ∀ E ∈ energyMesh a b r, P₁ {ω | ¬ Ev cf E ω} ≤ ENNReal.ofReal (Ce * (r : ℝ) ^ (-confD)))
    (hTe : ∀ cf, adm cf → ∀ E ∈ energyMesh a b r,
      P₁ {ω | Ev cf E ω ∧ ¬ Te cf E ω} ≤ ENNReal.ofReal (Ct * (r : ℝ) ^ (-confD)))
    (hG : ∀ cf, adm cf → P₁ {ω | ¬ G cf ω} ≤ ENNReal.ofReal bG)
    (hBd : ∀ cf, adm cf → ∀ x ∈ Sx, P₁ {ω | ¬ Bd cf x ω} ≤ ENNReal.ofReal bB)
    (hsum : 6 * CR * (r : ℝ) ^ (-3 : ℝ) + aL + (6 * (Ce + Ct) * (r : ℝ) ^ (-3 : ℝ) + bG + Sx.card * bB) ≤
      C * (r : ℝ) ^ (-3 : ℝ))
    (himp : ∀ cf ω, adm cf → (∀ E ∈ energyMesh a b r, Rs E (cf, ω)) → Lg (cf, ω) →
      (∀ E ∈ energyMesh a b r, Ev cf E ω ∧ Te cf E ω) → G cf ω → (∀ x ∈ Sx, Bd cf x ω) → latticeBM cf W₁ 1 ω ∈ T) :
    CoreAt M P₁ W₁ μc C r T := by
  classical
  have hr3 : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg r) _
  set R : Set (Cond × Ω₁) := (⋃ E ∈ energyMesh a b r, {p | ¬ Rs E p}) ∪ {p | ¬ Lg p} with hR
  set bad : Cond → Set Ω₁ := fun cf => if adm cf then
    ((⋃ E ∈ energyMesh a b r, {ω | ¬ (Ev cf E ω ∧ Te cf E ω)}) ∪ {ω | ¬ G cf ω}) ∪ ⋃ x ∈ Sx, {ω | ¬ Bd cf x ω}
    else Set.univ with hbad
  refine ⟨hT, R, bad, 6 * CR * (r : ℝ) ^ (-3 : ℝ) + aL,
    6 * (Ce + Ct) * (r : ℝ) ^ (-3 : ℝ) + bG + Sx.card * bB, ?_, ?_, by positivity, by positivity, hsum, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) haL]
    exact add_le_add (measure_biUnion_energyMesh_le _ hab hd hr hCR _ hRs) hLg
  · filter_upwards [hadm] with cf hcf
    simp only [hbad, hcf, ↓reduceIte]
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((measure_union_le _ _).trans ?_) ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ (hBd cf hcf)).trans_eq ?_))
    swap
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_add (by positivity) hbG]
    exact add_le_add (measure_event_test_mesh_le _ hab hd hr hCe hCt _ _ (hEv cf hcf) (hTe cf hcf)) (hG cf hcf)
  · intro cf ω hR' hb'
    by_cases hcf : adm cf
    · simp only [hbad, hcf, ↓reduceIte, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_not] at hb'
      simp only [hR, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hR'
      exact himp cf ω hcf (fun E hE => hR'.1 E hE) hR'.2 (fun E hE => hb'.1.1 E hE) hb'.1.2
        (fun x hx => hb'.2 x hx)
    · simp only [hbad, hcf, ↓reduceIte] at hb'
      exact absurd (Set.mem_univ ω) hb'

end QD.Rowslattice
