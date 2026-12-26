module

public import QD.Proofs.M9CountstepClaim.Events
public import QD.Lib.NormalizedLaw
public import QD.Lib.M8Stretch.StopPath

/-!
# `M9CountstepClaim`: the two cases (proof of Proposition 14.1)

First case `M ≤ Θ^{10^{-25}}`: Proposition 13.3 at time one on the cube `Λ'` with the prescribed sites, its start supplied by
Lemma 14.8; both events are moved to `s_J^{-1/2} H^Λ_{s_J}` by the time-one law (§14.3), and the probability is at
most the sum of the two exceptions. Second case `M > Θ^{10^{-25}}`: on the event of Lemma 14.8 at `x₀` the deterministic
step `QD.M9CountstepClaim.large_core` gives `N_*` sites with `k_* M` eigenvalues `≥ c/(32ℓ_in)`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal ENNReal

namespace QD.M9CountstepClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma sqrt_toNNReal {J : ℝ} (hs : 0 ≤ timeOf J) : √(((timeOf J).toNNReal : ℝ≥0) : ℝ) = √(timeOf J) := by
  rw [Real.coe_toNNReal _ hs]

/-- **First case.** The count on the prescribed sites fails with probability at most the exception of Proposition 13.3 plus
that of
Lemma 14.8. -/
lemma small_clause {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0)
    {J E : ℝ} (hJ : 0 < J) (hs : 0 < timeOf J) {q : ℕ} {𝒜 : Finset (Fin 3 → ℤ)} {A : Finset Λ}
    (hA : ∀ x : Λ, x.1 ∈ 𝒜 → x ∈ A) {Q Q' : Finset (Fin 3 → ℤ)} (hQQ : Q = Q')
    {L ε c₁ c₂ R ctr Ctr Θ θ t : ℝ} {δ₁ δ₂ : ℝ≥0∞} {Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hL1 : 1 ≤ L) (hLΘ : L ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ ctr / 100) (hc₁ : ctr * M * (Q'.card : ℝ) ≤ c₁)
    (hc₂ : c₂ ≤ Ctr * (M : ℝ) ^ 2 * Q'.card) (hR : R ≤ Ctr * ((M : ℝ) * Q'.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ)))
    (ht : t ≤ (√(timeOf J))⁻¹ * θ)
    (hcount : P {ω | M8.StartEstimate ctr Ctr Θ (normalizedShift J E).re (normalizedShift J E).im Q'
        (hermitianBM S W 1 ω) ∧
        ¬ ∃ V : Matrix (Λ × Fin M) (Fin q) ℂ, orbProjSet M 𝒜 * V = V ∧ Vᴴ * V = 1 ∧
          Matrix.PosSemidef (Vᴴ * matImPart (matResolvent (hermitianBM S W 1 ω)
            (((normalizedShift J E).re : ℂ) + Complex.I * ((normalizedShift J E).im : ℂ))) * V - (θ : ℂ) • 1)} ≤ δ₁)
    (htrans : P {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
        ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent ((((√(timeOf J))⁻¹ : ℝ) : ℂ) •
          hermitianBM S W (timeOf J).toNNReal ω) (normalizedShift J E)) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q -
          Y).PosSemidef ∧
        c₁ ≤ (Y.trace).re ∧
        ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ c₂ ∧
        ((Y * Y).trace).re ≤ R ∧ Pr Y} ≤ δ₂) :
    P {ω | ¬ q ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E (hermitianBM S W (timeOf J).toNNReal ω)))
      (orbitalsOf M A)) t} ≤ δ₁ + δ₂ := by
  subst hQQ
  set z := normalizedShift J E with hz
  set c : ℝ := (√(timeOf J))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
  set s : ℝ≥0 := (timeOf J).toNNReal with hsdef
  have hs0 : 0 < s := Real.toNNReal_pos.2 hs
  have hsq : (((√(s : ℝ))⁻¹ : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by rw [hsdef, sqrt_toNNReal hs.le]
  set X : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W 1 ω with hX
  set Y : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => (c : ℂ) • hermitianBM S W s ω with hY
  have hlaw : ∀ B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), MeasurableSet B →
      P {ω | Y ω ∈ B} = P {ω | X ω ∈ B} := by
    intro B hB
    have h := QD.Lib.NormalizedLaw.prob_normalized_eq hW S hsymm hfar hs0 hB
    rw [hsq] at h
    exact h
  set N := countSet (orbProjSet M 𝒜) z q θ with hN
  set G := goodSet (orbProjSet M Q) z L ε (kSet (Λ := Λ) M Q c₁ c₂ R) with hG
  have hchain := prob_chain P X Y hlaw (measurableSet_countSet (orbProjSet M 𝒜) z q θ)
    (measurableSet_goodSet_kSet Q z L ε c₁ c₂ R) (fun Z => M8.StartEstimate ctr Ctr Θ z.re z.im Q Z)
    (fun Z hZ => startEstimate_of_mem hZ hL1 hLΘ hε0 hε hc₁ hc₂ hR)
  have hzz : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by rw [mul_comm]; exact Complex.re_add_im z
  have h1 : P {ω | ¬ q ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E (hermitianBM S W s ω)))
      (orbitalsOf M A)) t} ≤ P {ω | Y ω ∉ N} := by
    refine measure_mono fun ω hω hYN => hω ?_
    rw [scalarResolvent_eq hJ hs E (QD.Lib.M8Stretch.isHermitian_hermitianBM S W s ω)]
    exact count_of_mem_countSet hA hc0 ht hYN
  have h2 : P {ω | M8.StartEstimate ctr Ctr Θ z.re z.im Q (X ω) ∧ X ω ∉ N} ≤ δ₁ := by
    refine le_trans (measure_mono fun ω hω => ?_) hcount
    refine ⟨hω.1, fun hV => hω.2 ?_⟩
    rw [hzz] at hV
    exact hV
  have h3 : P {ω | Y ω ∉ G} ≤ δ₂ := by
    refine le_trans (measure_mono fun ω hω => ?_) htrans
    intro hex
    exact hω (mem_goodSet_of_transport hex)
  exact h1.trans (hchain.trans (add_le_add h2 h3))

/-- **Second case**, on the event of Lemma 14.8 at `x₀`: `N` sites of the observation cube carry `k_* M` eigenvalues of
the imaginary part of `G⁰` at least `J^{-ν_*}`. -/
lemma large_event {Q : Finset (Fin 3 → ℤ)} {nb N k rad : ℕ} {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHs : Hs.IsHermitian)
    {J E ctr Ctr Cd L ε R ν : ℝ} {x₀ : Fin 3 → ℤ} {Pr : Prop} (hPr : Pr) (hJ : 0 < J) (hs : 0 < timeOf J)
    (hs1 : timeOf J ≤ 1) (hM : 1 ≤ M) (hctr : 0 < ctr) (hL : 0 < L) (hε : ε ≤ ctr / 2 / 16)
    (hN2 : 2 ≤ N) (hk : 1 ≤ k) (hNk : 16 * k * (Cd ^ 2 + 1) ≤ N * (ctr / 2) ^ 2)
    (hs0 : N ≤ (ctr / 2) ^ 2 * nb ^ 3 / (4 * max Ctr 1)) (hs2 : 2 ≤ (ctr / 2) ^ 2 * nb ^ 3 / (4 * max Ctr 1))
    (hR : 2 * N ^ 2 * R ≤ ((ctr / 2) ^ 2 * nb ^ 3 / (4 * max Ctr 1)) ^ 2 * M)
    (hQc : ((Finset.univ : Finset Λ).filter fun x => x.1 ∈ Q).card ≤ nb ^ 3)
    (hrad : ∀ x ∈ Q, supDist x₀ x ≤ rad) (hthr : J ^ (-ν) ≤ ctr / 2 / 16 / L)
    (hY : ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
        ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent ((((√(timeOf J))⁻¹ : ℝ) : ℂ) • Hs)
          (normalizedShift J E)) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - Y).PosSemidef ∧
        ctr / 2 * M * (nb : ℝ) ^ 3 ≤ (Y.trace).re ∧
        ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3 ∧
        ((Y * Y).trace).re ≤ R ∧ (Pr → M8.BoxDiagBound Cd Q Y)) :
    ∃ A : Finset Λ, A.Nonempty ∧ A.card ≤ N ∧ (∀ x ∈ A, supDist x₀ x.1 ≤ rad) ∧
      k * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E Hs)) (orbitalsOf M A)) (J ^ (-ν)) := by
  obtain ⟨Y, hPY, hpsd, hle, htr, hsq, hY2, hdiag⟩ := hY
  have hC : (0 : ℝ) < max Ctr 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsq' : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤
      max Ctr 1 * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3 :=
    hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (by positivity))
  obtain ⟨A, hAN, hAQ, hcount⟩ := large_core hM (by positivity) hC hL hε hN2 hk hNk hs0 hs2 hR hQc hPY hpsd hle htr
    hsq' hY2 (hdiag hPr)
  have hq1 : 1 ≤ k * M := Nat.mul_pos (by omega) (by omega)
  have hsqrt : √(timeOf J) ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hc1 : 1 ≤ (√(timeOf J))⁻¹ := one_le_inv_iff₀.2 ⟨Real.sqrt_pos.2 hs, hsqrt⟩
  have hthr0 : 0 ≤ ctr / 2 / 16 / L := by positivity
  refine ⟨A, Finset.card_pos.1 (by omega), hAN.le, fun x hx => hrad _ (hAQ x hx), ?_⟩
  rw [scalarResolvent_eq hJ hs E hHs]
  exact count_scale_im hq1 (by positivity) (hthr.trans (le_mul_of_one_le_left hthr0 hc1)) hcount

end QD.M9CountstepClaim
