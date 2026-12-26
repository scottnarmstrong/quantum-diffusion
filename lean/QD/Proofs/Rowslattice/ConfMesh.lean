module

public import QD.Proofs.Rowslattice.CubeSize
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 18.2, the event layer: the union over the energy mesh with raised confidence

proof of Proposition 18.2: "Take all the events above on these lists, including Proposition 17.1 with confidence
increased for the energy mesh … The total failure is at most `Cr^{-3}` by the choices of confidence before `M_0`."
The mesh energies have spacing `r^{-10}` in `[a, b]` (`energyMesh`, at most `6 r^{10}` points for `b - a ≤ 4`). With the events
of the confidence claims (`Conf.lean`) taken at `D = 13`, each energy fails with probability at most `C r^{-13}`, and the
union over the mesh fails with probability at most `6C r^{-3}` (`measure_biUnion_energyMesh_le`).
-/

@[expose] public section

open MeasureTheory

namespace QD.Rowslattice

/-- The energy mesh of Step 1: spacing `r^{-10}` in `[a, b]`. -/
noncomputable def energyMesh (a b r : ℝ) : Finset ℝ := grid a b ((r ^ 10)⁻¹)

/-- The confidence at which the events are taken on each list of the energy mesh. -/
def confD : ℝ := 13

lemma card_energyMesh_le {a b r : ℝ} (hab : a ≤ b) (hd : b - a ≤ 4) (hr : 1 ≤ r) :
    ((energyMesh a b r).card : ℝ) ≤ 6 * r ^ 10 := by
  have hr10 : 1 ≤ r ^ 10 := one_le_pow₀ hr
  have k := card_grid_le_real hab (by positivity : (0 : ℝ) < (r ^ 10)⁻¹)
  rw [div_inv_eq_mul] at k
  unfold energyMesh
  nlinarith

lemma pow_ten_mul_rpow_confD {r : ℝ} (hr : 0 < r) : r ^ 10 * r ^ (-confD) = r ^ (-3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, confD]
  norm_num

/-- **The union over the energy mesh**: per-energy failure `C r^{-13}` gives total failure `6C r^{-3}`. -/
lemma measure_biUnion_energyMesh_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b r C : ℝ} (hab : a ≤ b)
    (hd : b - a ≤ 4) (hr : 1 ≤ r) (hC : 0 ≤ C) (bad : ℝ → Set Ω)
    (hbad : ∀ E ∈ energyMesh a b r, P (bad E) ≤ ENNReal.ofReal (C * r ^ (-confD))) :
    P (⋃ E ∈ energyMesh a b r, bad E) ≤ ENNReal.ofReal (6 * C * r ^ (-3 : ℝ)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hbad).trans ?_
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpos : 0 ≤ C * r ^ (-confD) := mul_nonneg hC (Real.rpow_nonneg hr0.le _)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((energyMesh a b r).card : ℝ) * (C * r ^ (-confD)) ≤ 6 * r ^ 10 * (C * r ^ (-confD)) :=
        mul_le_mul_of_nonneg_right (card_energyMesh_le hab hd hr) hpos
    _ = 6 * C * (r ^ 10 * r ^ (-confD)) := by ring
    _ = 6 * C * r ^ (-3 : ℝ) := by rw [pow_ten_mul_rpow_confD hr0]

/-- **The event and test failures over the energy mesh**: x.rows-event (`¬ A E`, failure `Ce r^{-13}`) and Lemma 18.6
(`A E ∧ ¬ B E`, failure `Ct r^{-13}`) at every mesh energy; both events hold at every mesh energy outside probability
`6(Ce + Ct) r^{-3}`. -/
lemma measure_event_test_mesh_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b r Ce Ct : ℝ} (hab : a ≤ b)
    (hd : b - a ≤ 4) (hr : 1 ≤ r) (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct) (A B : ℝ → Ω → Prop)
    (hA : ∀ E ∈ energyMesh a b r, P {ω | ¬ A E ω} ≤ ENNReal.ofReal (Ce * r ^ (-confD)))
    (hB : ∀ E ∈ energyMesh a b r, P {ω | A E ω ∧ ¬ B E ω} ≤ ENNReal.ofReal (Ct * r ^ (-confD))) :
    P (⋃ E ∈ energyMesh a b r, {ω | ¬ (A E ω ∧ B E ω)}) ≤ ENNReal.ofReal (6 * (Ce + Ct) * r ^ (-3 : ℝ)) := by
  refine measure_biUnion_energyMesh_le P hab hd hr (add_nonneg hCe hCt) _ fun E hE => ?_
  have hsub : {ω | ¬ (A E ω ∧ B E ω)} ⊆ {ω | ¬ A E ω} ∪ {ω | A E ω ∧ ¬ B E ω} := by
    intro ω hω
    by_cases h : A E ω
    · exact Or.inr ⟨h, fun k => hω ⟨h, k⟩⟩
    · exact Or.inl h
  have hr0 : 0 ≤ r ^ (-confD) := Real.rpow_nonneg (zero_le_one.trans hr) _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hA E hE) (hB E hE)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hCe hr0) (mul_nonneg hCt hr0), add_mul]

/-- Every energy of `[a, b]` is within `r^{-10}` of the energy mesh. -/
lemma exists_mem_energyMesh_near {a b r E : ℝ} (hr : 0 < r) (hE : E ∈ Set.Icc a b) :
    ∃ E' ∈ energyMesh a b r, |E - E'| ≤ (r ^ 10)⁻¹ :=
  exists_mem_grid_near (by positivity) hE

end QD.Rowslattice
