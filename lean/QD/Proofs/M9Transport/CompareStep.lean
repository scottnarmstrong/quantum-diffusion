module

public import QD.Proofs.M9Transport.CompareEvent
public import QD.Proofs.M9Transport.CompareAsymp
public import QD.Lib.PersistShared

/-!
# Lemma 14.8, Step 2 at one step of the chain

"At imaginary part `ℓ^{-2}`, changing to the next cube changes the inverse on `Q` by at most `Θ^{-100}`, outside probability
`e^{-4Θ}`." `compare_step`: `compare_event` with the block bound `netK` (we use the weaker bound `Θ⁻¹`, which suffices for
the scalar error).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M9Transport

/-- The conclusion of `compare_event` for the constants `cE, C, c`. -/
def CompareProp (cE C c : ℝ) : Prop :=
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
          C * (nb : ℝ) ^ 3 * Real.exp (C * M - c * M * K ^ 2))

lemma card_cube_le {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) : (Λ.card : ℝ) = (n : ℝ) ^ 3 := by
  rw [QD.Lib.PersistShared.card_cube h]; push_cast; ring

/-- **Step 2 at one step**: the change is at most `Θ⁻¹` outside probability `e^{-4Θ}`, once `Θ ≥ Θ₀`. -/
theorem compare_step {cE C c Ccnt : ℝ} (hcE : 0 < cE) (hC : 0 < C) (hc : 0 < c) (hCcnt : 0 < Ccnt)
    (hcmp : CompareProp cE C c) :
    ∃ Θ₀ : ℝ, 1 ≤ Θ₀ ∧ ∀ Θ : ℝ, Θ₀ ≤ Θ → ∀ {ns nb : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λb),
      IsCubeOfSide Λs ns → IsCubeOfSide Λb nb → (ns : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) →
      (nb : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) →
    ∀ cf : Cond, (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ z : ℂ, 0 < z.im → Θ ^ 4 ≤ z.im⁻¹ → ∀ (Q : Finset (Fin 3 → ℤ)) (d : ℝ), Q ⊆ Λs → z.im⁻¹ ^ 50 / 4 ≤ d →
      (∀ v ∈ faceSites Λs Λb, ∀ y ∈ Q, d ≤ supDist v y) →
      P {ω | ¬ ‖orbProjSet M Q * (matResolvent (hermitianBM (walkMatrix cf Λb) W 1 ω) z -
            push h (matResolvent (hermitianBM (walkMatrix cf Λs) W 1 ω) z)) * orbProjSet M Q‖ ≤ Θ⁻¹} ≤
        ENNReal.ofReal (Real.exp (-4 * Θ)) := by
  obtain ⟨Θ₀, hΘ₀, hbound⟩ := netK_bound (C := C) hc hCcnt hcE
  refine ⟨Θ₀, hΘ₀, fun Θ hΘ ns nb Λs Λb h hs hb hns hnb cf hcf hdeg M hM Ω mΩ P ℱ W hW z hz ht Q d hQ hd hface => ?_⟩
  have hK := one_le_netK C c Ccnt Θ
  have hΘ0 : 0 ≤ Θ := by linarith
  refine (measure_mono fun ω hω => ?_).trans ((hcmp h hs hb cf hcf hdeg M hM Ω mΩ P ℱ W hW (netK C c Ccnt Θ)
    (by linarith) z hz Q d hQ hface).trans (ENNReal.ofReal_le_ofReal
      (netK_exception hC hc hCcnt hΘ0 hM hns hnb)))
  intro hle
  apply hω
  refine hle.trans (hbound Θ hΘ _ ht _ d (Nat.cast_nonneg _) ?_ hd)
  rw [card_cube_le hb]
  have e : Real.exp (300 * Θ / Ccnt) = Real.exp (100 * Θ / Ccnt) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e, show (27 : ℝ) * Real.exp (100 * Θ / Ccnt) ^ 3 = (3 * Real.exp (100 * Θ / Ccnt)) ^ 3 by ring]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnb 3

end QD.M9Transport
