module

public import QD.Proofs.M8Distances.Step3Diag
public import QD.Proofs.M8Distances.CircZero
public import QD.Lib.WardContinuation
public import QD.Lib.ModDirection
public import QD.Lib.HeightLength

/-!
# Lemma 13.8, Step 3 (Step 3 ): the distance at a horizon from the increments

The conclusion (ii) of `CIntervalBound` compares, at the horizon `s'`, the data of the conjugate pair at `c` and at `t`, each
continued to `s'`. `distOpp_horizon_le` (`hSums`, `hWard`) splits that distance (`distOpp_le_split`) into
* the trace gap term, at most `(1 + C)δ` with `δ` the diagonal block change (`norm_traceGap_sub_le`, "the block bound for the
  diagonal" );
* `(τ' + η)‖𝒴' - 𝒴‖` for the continued matrices (`cont_tail`, with `h²(τ' + η) ≤ 1`);
* the relative change of `C°_{τ'}` read as `M7.centredCircMap` of `M7.contPoint` (the matrices of `circ_tail`, and of the group
  increments of the localization ).
The data are Ward pairs at the horizon (`wardPair_horizon`: `wardPair_conj` of the corrections step, then
`QD.Lib.WardContinuation.wardPair_continuation`). For the intervals with `h̃ > 2h` (`three_mul_lt_of_not_le`: `η > 3τ`), the
whole-cube bound gives the last term through `relNorm_energyForm_le` with the factor `(η + τ')/η ≤ 4/3` (`gap_ratio_le`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The walk matrix is symmetric. -/
lemma cplx_walkMatrix_transpose (c : Cond) : (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) := by
  ext x y
  simp [cplx, Matrix.transpose_apply, Matrix.map_apply, QD.Lib.Walk.walkMatrix_symm x y]

/-- The trace gap of the conjugate pair `(G, G^*)` of a solution `g = ⟨G⟩` is `(g - ḡ)/2i`. -/
lemma pairGap_eq {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hg : ∀ x, g x = siteTrace G x) :
    pairGap G = traceGap g (fun x => conj (g x)) := by
  have hfix : g = siteTraces G := funext hg
  rw [pairGap, QD.Lib.siteTraces_conjTranspose, ← hfix]
  rfl

/-- `C°_{τ'}` of the continued state `M7.contPoint` of the conjugate pair, as a matrix. -/
lemma of_centredCircMap_contPoint (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vs : ℂ) (t s' : ℝ)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hg : ∀ x, g x = siteTrace G x) :
    Matrix.of (M7.centredCircMap S 𝒬 (1 - s') Δ vs (M7.contPoint S t s' G Gᴴ)) =
      centredCirc S (1 - s') Δ vs (continuation S (s' - t) (twoRes G Gᴴ))
        (transformT 𝒬 (1 - s') Δ vs (traceGap g (fun x => conj (g x)))) := by
  rw [← pairGap_eq hg]
  rfl

/-- **The continued data of the conjugate pair are a Ward pair at the horizon** (`WardPairClaim`, then the continuation).
-/
lemma wardPair_horizon (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t s' : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix c Λ) t z g)
    (hu : IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
      (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ * cplx (walkMatrix c Λ)))) :
    WardPair (walkMatrix c Λ) (1 - s') (specGap z (conj z)) (traceGap g (fun x => conj (g x)))
      (continuation (walkMatrix c Λ) (s' - t) (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g)
        (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ)) := by
  have h := wardPair_conj hW hc0 hc1 hΛ hc hdeg ht0 ht1 hM hH hg.2.1
  rw [pairGap_eq hg.2.1.2] at h
  exact QD.Lib.WardContinuation.wardPair_continuation _ (cplx_walkMatrix_transpose c) t s' _ _ _ h hu

/-- **The distance at the horizon from the increments** (proof of Lemma 13.8). See the module docstring.
-/
theorem distOpp_horizon_le (hSums : QD.M1Sums.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (H' H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian → H.IsHermitian →
    ∀ (c₀ t s' : ℝ), 0 ≤ c₀ → c₀ ≤ s' → 0 ≤ t → t ≤ s' → s' ≤ 1 →
    ∀ g' g : Λ → ℂ, IsUpperSolution H' (walkMatrix c Λ) c₀ ⟨E, η⟩ g' → IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G' := shiftedResolvent H' S c₀ z g'
    let G := shiftedResolvent H S t z g
    IsUnit (1 - ((s' - c₀ : ℝ) : ℂ) • (twoRes G' G'ᴴ * cplx S)) →
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ x : Λ, matOpNorm (block (G - G') x x) ≤ δ) →
      distOpp S 𝒬 (1 - s') Δ vs (traceGap g' (fun x => conj (g' x))) (continuation S (s' - c₀) (twoRes G' G'ᴴ))
          (traceGap g (fun x => conj (g x))) (continuation S (s' - t) (twoRes G Gᴴ)) ≤
        ENNReal.ofReal ((1 + C) * δ) +
          ENNReal.ofReal ((1 - s' + η) * matOpNorm (continuation S (s' - c₀) (twoRes G' G'ᴴ) -
            continuation S (s' - t) (twoRes G Gᴴ))) +
          relNorm (energyForm S (1 - s') η) (Matrix.of (M7.centredCircMap S 𝒬 (1 - s') Δ vs (M7.contPoint S c₀ s' G' G'ᴴ)) -
            Matrix.of (M7.centredCircMap S 𝒬 (1 - s') Δ vs (M7.contPoint S t s' G Gᴴ))) := by
  obtain ⟨C, hC, h⟩ := distOpp_le_split hSums hc0 hc1 ha hab hb
  refine ⟨C, hC, fun Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM H' H hH' hH c₀ t s' hc₀ hc₀s ht0 hts hs1 g' g hg' hg => ?_⟩
  intro S 𝒬 z Δ vs G' G hu' hu δ hδ hblk
  have hΔ : ‖Δ‖ = η := QD.Lib.M8TailShared.norm_specGap_conj (z := ⟨E, η⟩) hη.le
  have hW' := wardPair_horizon hW hc0 hc1 hΛ hc hdeg hM hH' hc₀ (hc₀s.trans hs1) hg' hu'
  have hW₁ := wardPair_horizon hW hc0 hc1 hΛ hc hdeg hM hH ht0 (hts.trans hs1) hg hu
  have hv : ∀ x, ‖traceGap g' (fun y => conj (g' y)) x - traceGap g (fun y => conj (g y)) x‖ ≤ δ := by
    intro x
    refine (norm_traceGap_sub_le hM hg'.2.1.2 hg.2.1.2 x).trans ?_
    have e : block (G' - G) x x = -block (G - G') x x := by
      funext p q
      simp [block]
    rw [e]
    simpa only [matOpNorm, map_neg, norm_neg] using hblk x
  have key := h Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 s' (hc₀.trans hc₀s) hs1 _ _ _ _ hW' hW₁ δ hδ hv
  dsimp only at key
  rw [of_centredCircMap_contPoint S 𝒬 Δ vs c₀ s' hg'.2.1.2, of_centredCircMap_contPoint S 𝒬 Δ vs t s' hg.2.1.2]
  rw [hΔ] at key
  exact key

/-- **The continued matrices at the horizon from the normalized increment** (proof of Lemma 13.8, "the factor
`h²(τ + η_j)` is one"):
for `0 < h₀ ≤ h = (τ + η)^{-1/2}`, `(τ + η)‖A‖ ≤ ‖h₀⁻² A‖`. -/
lemma tau_mul_le_of_heightLength {σ : Type*} [Fintype σ] [DecidableEq σ] {τ η h₀ : ℝ} (hpos : 0 < τ + η) (hh₀ : 0 < h₀)
    (hh : h₀ ≤ heightLength τ η) (A : Matrix σ σ ℂ) :
    (τ + η) * matOpNorm A ≤ matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • A) := by
  have hA : 0 ≤ matOpNorm A := norm_nonneg _
  have e : matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • A) = (h₀ ^ 2)⁻¹ * matOpNorm A := by
    simp only [matOpNorm, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (pow_pos hh₀ 2))]
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hA
  have h2 : h₀ ^ 2 ≤ (τ + η)⁻¹ := by
    rw [← QD.Lib.HeightLength.heightLength_sq hpos]
    exact pow_le_pow_left₀ hh₀.le hh 2
  rw [le_inv_comm₀ hpos (pow_pos hh₀ 2)]
  exact h2

/-- The whole-cube factor: for `η > 3τ` and `0 ≤ τ' ≤ τ`, `(η + τ')/η ≤ 4/3`. -/
lemma gap_ratio_le {τ τ' η : ℝ} (hτ' : 0 ≤ τ') (hττ : τ' ≤ τ) (h : 3 * τ < η) : (η + τ') / η ≤ 4 / 3 := by
  have hη : 0 < η := by linarith
  rw [div_le_iff₀ hη]
  linarith

end QD.M8Distances
