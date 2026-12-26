module

public import QD.Proofs.M6DistanceClaim.OmegaRun

/-!
# `M6DistanceClaim`: the first conjunct, event by event

Outside the event of Lemma 10.7 and the null event `H_0 ≠ 0`, every time up to the stopping time has the distance bound
(10.32) and, at `η = 0`, the same bound on the relative error (§10.4). The cube of side `0` is empty, and
there both vanish.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

section Empty

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [IsEmpty σ]

lemma distOpp_empty (S : Matrix σ σ ℝ) (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vs : ℂ) (v : σ → ℂ) (X : Matrix σ σ ℂ)
    (v' : σ → ℂ) (X' : Matrix σ σ ℂ) : distOpp S 𝒬 τ Δ vs v X v' X' = 0 := by
  have : Subsingleton (Matrix σ σ ℂ) := ⟨fun A B => Matrix.ext fun i => isEmptyElim i⟩
  have hm : ∀ A : Matrix σ σ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  rw [distOpp, Subsingleton.elim (Matrix.diagonal (fun x => v x - v' x) * 𝒬) 0, Subsingleton.elim (X - X') 0,
    Subsingleton.elim (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredC S τ X' (transformT 𝒬 τ Δ vs v')) 0, hm,
    norm_zero, mul_zero, ENNReal.ofReal_zero, QD.Lib.Transforms.relNorm_zero]
  simp

lemma relError_empty (S : Matrix σ σ ℝ) (τ : ℝ) (T X : Matrix σ σ ℂ) : relError S τ T X = 0 := by
  have : Subsingleton (Matrix σ σ ℂ) := ⟨fun A B => Matrix.ext fun i => isEmptyElim i⟩
  rw [relError, Subsingleton.elim (comparisonC T (transfer S τ X) - refU S τ T) 0]
  exact QD.Lib.Transforms.relNorm_zero _

end Empty

/-- On the empty cube the bounds hold everywhere. -/
lemma empty_case {Λ : Finset (Fin 3 → ℤ)} (hΛ : Λ = ∅) {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E η : ℝ) (m : ℂ) (L : ℝ≥0 → Ω → Prop) (g : ℝ≥0 → Ω → Λ → ℂ)
    (X : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (B : ℝ) (c' : ℝ≥0∞) :
    P {ω | ¬ ∀ s : ℝ≥0, L s ω →
      distFromWalk S 𝒬 s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (g s ω) (fun x => conj (g s ω x)) (X s ω) ≤
        ENNReal.ofReal B ∧
      (η = 0 → relError S (1 - s) (realT 𝒬 s E (g s ω)) (X s ω) ≤ ENNReal.ofReal B)} ≤ c' := by
  subst hΛ
  refine (measure_mono_null (fun ω hω => ?_) measure_empty).le.trans zero_le
  exact hω fun s _ => ⟨by rw [distFromWalk, distOpp_empty]; exact zero_le, fun _ => by rw [relError_empty]; exact zero_le⟩

/-- On a box, outside the event of Lemma 10.7 (and `H_0 ≠ 0`), the bounds hold up to the stopping time. -/
lemma box_case {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hSnorm : ‖cplx S‖ ≤ 1)
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ}
    {m : ℂ} {CT cT θ R₀ Cc CqR Cb Cq κ c₀ Crc : ℝ} (hη0 : 0 ≤ η) (hm : ‖m‖ ≤ 1) (hm0 : m ≠ 0) (hcT : 0 < cT)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsmall : CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * θ)) < 1)
    (hθ : (M : ℝ) ^ (-0.49 : ℝ) ≤ θ) (hR₀ : θ + CqR * (M : ℝ) ^ (-0.516 : ℝ) ≤ R₀) (hCqR : 0 ≤ CqR) (hCc : 0 ≤ Cc)
    (hCb : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M))
    (hCq1 : Cc * (Cb + 1) * CqR ≤ Cq)
    (hC : ChainProp S (cellAverage (M6.singletonGrid Λ)) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m))
      (fun t => walkKernel S t m (conj m)) R₀ Cc)
    (hκ : 0 < κ) (hθκ : θ < κ) (hc₀ : θ + θ / κ ≤ c₀) (hCrc : 0 ≤ Crc)
    (hCq2 : Crc * (Cb + 1) * (CqR * (1 + 1 / κ)) ≤ Cq)
    (hreal : η = 0 → m = mscBoundary E ∧ m * conj m = 1 ∧ κ ≤ m.im ∧
      RealChainProp S (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ) c₀ Crc ∧
      EProp S (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ))
    (hstop : StopF (M := M) S Cpr q CH Cpos Cmom Cop b A n E η m CT cT)
    (hstart : (if 0 < η then IsUpperSolution (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m)
        else IsPositiveBranch (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 E (fun _ => m)) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η ⟨E, η⟩ m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (hW0 : ∀ᵐ ω ∂P, hermitianBM S W 0 ω = 0) (gp : ℝ≥0 → Ω → Λ → ℂ) {c' : ℝ≥0∞}
    (hRset : P {ω | ¬ RelF S (cellAverage (M6.singletonGrid Λ)) Cpr q CH Cpos Cmom Cop b A n E η m CqR
      (fun u => hermitianBM S W u ω) (fun u => gp u ω)} ≤ c') :
    P {ω | ¬ ∀ s : ℝ≥0, LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m (fun u => hermitianBM S W u ω) (fun u => gp u ω) s →
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp s ω)
          (fun x => conj (gp s ω x)) (xPlus S (fun u => hermitianBM S W u ω) ⟨E, η⟩ (fun u => gp u ω) s) ≤
        ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)) ∧
      (η = 0 → relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E (gp s ω))
          (xPlus S (fun u => hermitianBM S W u ω) ⟨E, η⟩ (fun u => gp u ω) s) ≤
        ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)))} ≤ c' := by
  refine (measure_mono_ae ?_).trans hRset
  filter_upwards [hW0] with ω h0
  intro hbad hrel
  refine hbad fun s hL => ⟨?_, fun hη => ?_⟩
  · exact omega_dist hM hSnorm hS0 hS1 hη0 hm hm0 hcT hθ0 hθ1 hsmall hθ hR₀ hCqR hCc hCb hCq1 hC hstop hstart
      (fun u => hermitianBM S W u ω) (fun u => gp u ω)
      (fun u => ⟨hermitianBM_isHermitian S W u ω, hermitianBM_isRangeOne S W u ω⟩) h0 hrel s hL
  · obtain ⟨hmE, hmm, hvr, hRC, hE⟩ := hreal hη
    exact omega_rel hM hSnorm hS0 hS1 hη hm hmE hmm hκ hvr hcT hθ0 hθ1 hθκ hc₀ hsmall hθ hCqR hCrc hCb hCq2 hRC hE
      hstop hstart (fun u => hermitianBM S W u ω) (fun u => gp u ω)
      (fun u => ⟨hermitianBM_isHermitian S W u ω, hermitianBM_isRangeOne S W u ω⟩) h0 hrel s hL

end QD.M6DistanceClaim
