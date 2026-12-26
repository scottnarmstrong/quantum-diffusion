module

public import QD.Proofs.M9Transport.Coupling
public import QD.Lib.InputNorm

/-!
# Lemma 14.8, Step 2: the event of the comparison

"At imaginary part `ℓ^{-2}`, changing to the next cube changes the inverse on `Q` by at most `Θ^{-100}`, outside probability
`e^{-4Θ}`. Indeed, Gaussian nets bound all blocks on the two cubes by `C(1 + √Θ)` with this probability of failure."

`compare_event`: on the event that both time-one inputs have norm at most `27K` (Gaussian block nets, `QD.Lib.InputNorm`),
the deterministic bound `compare_bound` applies to the coupled cubes (`block_hermitianBM_emb`, `faceSites_bdry`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M9Transport

/-- **Step 2 with its exception** (proof of Lemma 14.8): for nested cubes `Λ_s ⊆ Λ_b` coupled through the same Brownian
family, and
`Q ⊆ Λ_s` at distance at least `d` from the face sites, the change of the time-one inverse on `Q` is at most
`8a (Im z)^{-2} |Λ_b|³ exp(-c_E d / (1 + 2a (Im z)^{-1}))` with `a = 27K`, outside probability
`C (n_s³ + n_b³) exp(CM - cMK²)`. -/
theorem compare_event (hN : QD.M7aBlockNetsClaim.Stmt) (hE : QD.M7aExpConjClaim.Stmt) :
    ∃ cE C c : ℝ, 0 < cE ∧ 0 < C ∧ 0 < c ∧
    ∀ {ns nb : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λb), IsCubeOfSide Λs ns → IsCubeOfSide Λb nb →
    ∀ cf : Cond, (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ K : ℝ, 0 < K → ∀ z : ℂ, 0 < z.im → ∀ (Q : Finset (Fin 3 → ℤ)) (d : ℝ), Q ⊆ Λs →
      (∀ v ∈ faceSites Λs Λb, ∀ y ∈ Q, d ≤ supDist v y) →
      P {ω | ¬ ‖orbProjSet M Q * (matResolvent (hermitianBM (walkMatrix cf Λb) W 1 ω) z -
            push h (matResolvent (hermitianBM (walkMatrix cf Λs) W 1 ω) z)) * orbProjSet M Q‖ ≤
          8 * (27 * K) * z.im⁻¹ ^ 2 * (Λb.card : ℝ) ^ 3 * Real.exp (-(cE * d) / (1 + 2 * (27 * K) * z.im⁻¹))} ≤
        ENNReal.ofReal (C * (ns : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2) +
          C * (nb : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2)) := by
  obtain ⟨cE, hcE, hbound⟩ := compare_bound hE
  obtain ⟨C, c, hC, hc, hnorm⟩ := QD.Lib.InputNorm.norm_input hN
  refine ⟨cE, C, c, hcE, hC, hc, fun {ns nb Λs Λb} h hs hb cf hcf hdeg M hM Ω mΩ P ℱ W hW K hK z hz Q d hQ hd => ?_⟩
  have hherm : ∀ {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (ω : Ω),
      (hermitianBM S W 1 ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian := by
    intro Λ S ω
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  have hs1 := hnorm ns Λs hs cf hcf hdeg M hM Ω mΩ P ℱ W hW 1 one_pos le_rfl K hK
  have hb1 := hnorm nb Λb hb cf hcf hdeg M hM Ω mΩ P ℱ W hW 1 one_pos le_rfl K hK
  have hsub : {ω | ¬ ‖orbProjSet M Q * (matResolvent (hermitianBM (walkMatrix cf Λb) W 1 ω) z -
        push h (matResolvent (hermitianBM (walkMatrix cf Λs) W 1 ω) z)) * orbProjSet M Q‖ ≤
        8 * (27 * K) * z.im⁻¹ ^ 2 * (Λb.card : ℝ) ^ 3 * Real.exp (-(cE * d) / (1 + 2 * (27 * K) * z.im⁻¹))} ⊆
      {ω | ¬ matOpNorm (hermitianBM (walkMatrix cf Λs) W 1 ω : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) ≤ 27 * K} ∪
      {ω | ¬ matOpNorm (hermitianBM (walkMatrix cf Λb) W 1 ω : Matrix (Λb × Fin M) (Λb × Fin M) ℂ) ≤ 27 * K} := by
    intro ω hω
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hgood
    exact hω (hbound h (hherm _ ω) (hherm _ ω) (isRangeOne_hermitianBM _ W 1 ω) (isRangeOne_hermitianBM _ W 1 ω) hz
      (by positivity) hgood.1 hgood.2 hQ (fun x y hxy => block_hermitianBM_emb cf h W 1 ω x y hxy)
      (fun w v hw hnn => faceSites_bdry w v hw hnn) hd)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hs1 hb1

end QD.M9Transport
