module

public import QD.Proofs.M9Transport.Final
public import QD.Proofs.M9Transport.GoodClosed
public import QD.Lib.M6Path

/-!
# Lemma 14.8, Step 3: the union bound over the chain

"The exceptions are `e^{-2Θ}` once and `e^{-3Θ} + e^{-4Θ}` per step. Only the probability of the new comparison is summed at
each step." `core_bound`: on the event of Proposition 13.2 on the first cube and of every step of the chain, `chain_det` and
`final_clauses` give the conclusion of Lemma 14.8 for the time-one input on the final cube, provided the scalar error
`L ∑ (θ_k + ε_k)` is at most `ε` and the trace loss at most half the lower trace bound.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M9Transport

variable {M : ℕ}

lemma posSemidef_orbProjSet {Λ : Finset (Fin 3 → ℤ)} (Q : Finset (Fin 3 → ℤ)) : (orbProjSet (Λ := Λ) M Q).PosSemidef := by
  have h := psd_compress (orbProjSet_conjTranspose (Λ := Λ) (M := M) Q) Matrix.PosSemidef.one
  rwa [Matrix.mul_one, orbProjSet_mul_self] at h

/-- The conclusion on the event of the box estimate and of all steps (one sample). -/
lemma core_det (hclip : QD.M5Clipping.Stmt) {Λ Q : Finset (Fin 3 → ℤ)} (Λ' : ℕ → Finset (Fin 3 → ℤ))
    (hsub : ∀ k, Λ' k ⊆ Λ) (K : ℕ) (hmono : ∀ k < K, Λ' k ⊆ Λ' (k + 1)) (hK : Λ' K = Λ) (hQ : Q ⊆ Λ' 0)
    (Hs : ∀ Λ'' : Finset (Fin 3 → ℤ), Matrix (Λ'' × Fin M) (Λ'' × Fin M) ℂ) (hHs : ∀ Λ'', (Hs Λ'').IsHermitian)
    (z : ℕ → ℂ) (hz : ∀ k, 0 < (z k).im) {L ε cB CB : ℝ} (hL : 0 ≤ L) (θ ε' : ℕ → ℝ) (r : ℕ → ℕ)
    (hθ : ∀ k, 0 ≤ θ k) (hε' : ∀ k, 0 ≤ ε' k) {nobs : ℕ} {small : Prop} {E ℓ₀ : ℝ}
    (hz0 : z 0 = (E : ℂ) + Complex.I * ((ℓ₀ ^ (-2 : ℝ) : ℝ) : ℂ))
    (hbox : ∃ Y, M8.BoxBounds cB CB E ℓ₀ L nobs Q (Hs (Λ' 0)) Y ∧ (¬ small → M8.BoxDiagBound CB Q Y))
    (hstep : ∀ k (hk : k < K), StepGood Hs Q (Λ' k) (Λ' (k + 1)) (hmono k hk) (z k) (z (k + 1)) (θ k) (ε' k) (r k))
    (hδ : L * ∑ k ∈ Finset.range K, (θ k + ε' k) ≤ ε)
    (htr : ∑ k ∈ Finset.range K, √(r k * (L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5)) ≤ cB / 2 * M * (nobs : ℝ) ^ 3) :
    TransportGood L ε cB CB CB nobs Q small (z K) (Hs Λ) := by
  obtain ⟨Y₀, ⟨hY₀c, hY₀p, hY₀le, htr₀, hsq₀, hY₀sq⟩, hdiag₀⟩ := hbox
  rw [← hz0] at hY₀le
  obtain ⟨Y, hYc, hYp, hY₀Y, hYle, htrY⟩ := chain_det hclip Λ' hsub K hmono hK Hs hHs z hz hL θ ε' r hθ hε' Y₀ hY₀c
    hY₀p hY₀le hstep
  obtain ⟨hblk, hsq, hdiag⟩ := final_clauses (hsub 0) hQ hYp hY₀Y
  rw [push_mul, trace_push, trace_push] at htrY
  refine ⟨Y, hYc, hYp, ?_, ?_, hblk.trans hsq₀, hsq.trans hY₀sq, fun hs => hdiag CB (hdiag₀ hs)⟩
  · have hP := (posSemidef_orbProjSet (Λ := Λ) (M := M) Q).smul
      (show (0 : ℂ) ≤ ((ε - L * ∑ k ∈ Finset.range K, (θ k + ε' k) : ℝ) : ℂ) by exact_mod_cast sub_nonneg.2 hδ)
    have e : (L : ℂ) • (orbProjSet M Q * matImPart (matResolvent (Hs Λ) (z K)) * orbProjSet M Q) +
        (ε : ℂ) • orbProjSet M Q - Y =
        ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent (Hs Λ) (z K)) * orbProjSet M Q) +
          ((L * ∑ k ∈ Finset.range K, (θ k + ε' k) : ℝ) : ℂ) • orbProjSet M Q - Y) +
        ((ε - L * ∑ k ∈ Finset.range K, (θ k + ε' k) : ℝ) : ℂ) • orbProjSet M Q := by
      push_cast
      module
    rw [e]
    exact hYle.add hP
  · have hroot : ∑ k ∈ Finset.range K, √(r k * (Y₀ * Y₀).trace.re) ≤
        ∑ k ∈ Finset.range K, √(r k * (L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5)) :=
      Finset.sum_le_sum fun k _ => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hY₀sq (Nat.cast_nonneg _))
    linarith

/-- **The union bound** (proof of Lemma 14.8). -/
theorem core_bound (hclip : QD.M5Clipping.Stmt) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : Cond)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) {Λ Q : Finset (Fin 3 → ℤ)} (Λ' : ℕ → Finset (Fin 3 → ℤ))
    (hsub : ∀ k, Λ' k ⊆ Λ) (K : ℕ) (hmono : ∀ k < K, Λ' k ⊆ Λ' (k + 1)) (hK : Λ' K = Λ) (hQ : Q ⊆ Λ' 0)
    (z : ℕ → ℂ) (hz : ∀ k, 0 < (z k).im) {L ε cB CB : ℝ} (hL : 0 ≤ L) (θ ε' : ℕ → ℝ) (r : ℕ → ℕ)
    (hθ : ∀ k, 0 ≤ θ k) (hε' : ∀ k, 0 ≤ ε' k) {nobs : ℕ} {small : Prop} {E ℓ₀ pb ps : ℝ}
    (hz0 : z 0 = (E : ℂ) + Complex.I * ((ℓ₀ ^ (-2 : ℝ) : ℝ) : ℂ)) (hpb : 0 ≤ pb) (hps : 0 ≤ ps)
    (hbox : P {ω | ¬ ∃ Y, M8.BoxBounds cB CB E ℓ₀ L nobs Q (hermitianBM (walkMatrix c (Λ' 0)) W 1 ω) Y ∧
      (¬ small → M8.BoxDiagBound CB Q Y)} ≤ ENNReal.ofReal pb)
    (hstep : ∀ k (hk : k < K), P {ω | ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q (Λ' k) (Λ' (k + 1))
      (hmono k hk) (z k) (z (k + 1)) (θ k) (ε' k) (r k)} ≤ ENNReal.ofReal ps)
    (hδ : L * ∑ k ∈ Finset.range K, (θ k + ε' k) ≤ ε)
    (htr : ∑ k ∈ Finset.range K, √(r k * (L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5)) ≤ cB / 2 * M * (nobs : ℝ) ^ 3) :
    P {ω | ¬ TransportGood L ε cB CB CB nobs Q small (z K) (hermitianBM (walkMatrix c Λ) W 1 ω)} ≤
      ENNReal.ofReal (pb + K * ps) := by
  classical
  have hsubset : {ω | ¬ TransportGood L ε cB CB CB nobs Q small (z K) (hermitianBM (walkMatrix c Λ) W 1 ω)} ⊆
      {ω | ¬ ∃ Y, M8.BoxBounds cB CB E ℓ₀ L nobs Q (hermitianBM (walkMatrix c (Λ' 0)) W 1 ω) Y ∧
        (¬ small → M8.BoxDiagBound CB Q Y)} ∪
      ⋃ k ∈ Finset.range K, {ω | ∃ hk : k < K, ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q
        (Λ' k) (Λ' (k + 1)) (hmono k hk) (z k) (z (k + 1)) (θ k) (ε' k) (r k)} := by
    intro ω hω
    by_cases h1 : ∃ Y, M8.BoxBounds cB CB E ℓ₀ L nobs Q (hermitianBM (walkMatrix c (Λ' 0)) W 1 ω) Y ∧
        (¬ small → M8.BoxDiagBound CB Q Y)
    · by_cases h2 : ∃ k, ∃ hk : k < K, ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q
          (Λ' k) (Λ' (k + 1)) (hmono k hk) (z k) (z (k + 1)) (θ k) (ε' k) (r k)
      · obtain ⟨k, hk, h⟩ := h2
        exact Or.inr (Set.mem_biUnion (Finset.mem_range.2 hk) ⟨hk, h⟩)
      · exfalso
        refine hω (core_det hclip Λ' hsub K hmono hK hQ (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω)
          (fun Λ'' => QD.Lib.M6Path.isHermitian_input _ _) z hz hL θ ε' r hθ hε' hz0 h1 (fun k hk => ?_) hδ htr)
        by_contra h
        exact h2 ⟨k, hk, h⟩
    · exact Or.inl h1
  have hB : ∀ k ∈ Finset.range K, P {ω | ∃ hk : k < K, ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q
      (Λ' k) (Λ' (k + 1)) (hmono k hk) (z k) (z (k + 1)) (θ k) (ε' k) (r k)} ≤ ENNReal.ofReal ps := by
    intro k hk
    refine (measure_mono fun ω hω => ?_).trans (hstep k (Finset.mem_range.1 hk))
    obtain ⟨_, h⟩ := hω
    exact h
  refine (measure_mono hsubset).trans ?_
  calc _ ≤ _ + ∑ k ∈ Finset.range K, _ :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal pb + ∑ _k ∈ Finset.range K, ENNReal.ofReal ps := add_le_add hbox (Finset.sum_le_sum hB)
    _ = ENNReal.ofReal (pb + K * ps) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add hpb (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QD.M9Transport
