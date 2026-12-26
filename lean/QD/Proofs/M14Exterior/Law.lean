module

public import QD.Proofs.M14Exterior.Cut
public import QD.Lib.CubeLaw

/-!
# Lemma 19.6: the law of `H^{Λ'}_{s_J}` with the ball cut off

§19.2. The input at time `s ∈ [1/2, 1]` has the Gaussian law with variances `s S_{xy}/M`
(`QD.Lib.CubeLaw.map_hermitianBM`), block Gaussian on the nearest-neighbour graph with the constants `c_*/2` and `1`
(`isBlockGaussianLaw_time`). Cutting the couplings of the ball keeps a block Gaussian law on the graph without the edges
across the ball (`law_cut`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M14Exterior

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The law after the cut.** -/
lemma law_cut {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {cstar : ℝ} (hcs : 0 ≤ cstar)
    (hcs' : cstar ≤ 1 / 2) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (s : ℝ≥0)
    (hs : 1 / 2 ≤ (s : ℝ)) (hs1 : (s : ℝ) ≤ 1) (Bs : Finset Λ) :
    Measurable (fun ω => hermitianBM (walkMatrix c Λ) W s ω) ∧
      P.map (fun ω => hermitianBM (walkMatrix c Λ) W s ω) =
        gaussMatLaw (fun p q : Λ × Fin M => √((s : ℝ) * walkMatrix c Λ p.1 q.1 / M)) ∧
      M5.IsBlockGaussianLaw (cutSites (nnGraph Λ) Bs) (1 / 2 * cstar) 1 M
        (gaussMatLaw (decoupleSd (orbitalsOf M Bs) fun p q : Λ × Fin M => √((s : ℝ) * walkMatrix c Λ p.1 q.1 / M))) := by
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.trans (hc x j)
  obtain ⟨hm, hmap⟩ := QD.Lib.CubeLaw.map_hermitianBM hW (walkMatrix c Λ) (fun x y => QD.Lib.Walk.walkMatrix_symm x y)
    (fun x y hxy h => QD.Lib.CubeLaw.walk_far c hc0 hdeg hxy h) s
  refine ⟨hm, hmap, isBlockGaussianLaw_cut ?_ Bs⟩
  exact QD.Lib.CubeLaw.isBlockGaussianLaw_time hcs hcs' (by norm_num) hs hs1 c hc hdeg

/-- Events of the input are bounded by its law. -/
lemma prob_le_law {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → Matrix ι ι ℂ} (hf : Measurable f) {μ : Measure (Matrix ι ι ℂ)} (hmap : P.map f = μ)
    (S : Set (Matrix ι ι ℂ)) : P {ω | f ω ∈ S} ≤ μ S := by
  rw [← hmap]
  exact Measure.le_map_apply hf.aemeasurable S

/-- Events of the cut matrix are bounded by its law. -/
lemma law_decouple_le {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι) (sd : ι → ι → ℝ)
    (S : Set (Matrix ι ι ℂ)) : gaussMatLaw sd (decouple D ⁻¹' S) ≤ gaussMatLaw (decoupleSd D sd) S := by
  rw [← map_decouple]
  exact Measure.le_map_apply (measurable_decouple D).aemeasurable S

/-- The standard deviations of the cut matrix within a site: `s₀ = 1/(2√M)`, from `S_xx ≥ 1/2` and `s ≥ 1/2`. -/
lemma sd_site_ge (c : Cond) (hc0 : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs : 1 / 2 ≤ s)
    (D : Finset (Λ × Fin M)) {r a : Λ × Fin M} (hra : r.1 = a.1) (hD : (r ∈ D ↔ a ∈ D)) :
    √(1 / (4 * M)) ≤ decoupleSd D (fun p q : Λ × Fin M => √(s * walkMatrix c Λ p.1 q.1 / M)) r a := by
  rw [decoupleSd, ite_eq_left hD, hra]
  refine Real.sqrt_le_sqrt ?_
  have h1 := QD.Lib.Walk.half_le_walkMatrix_diag hc0 hdeg a.1
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 h
  rw [div_le_div_iff₀ (by positivity) hM]
  have h2 : 1 / 4 ≤ s * walkMatrix c Λ a.1 a.1 := by nlinarith
  nlinarith

end QD.M14Exterior
