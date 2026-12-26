module

public import QD.Proofs.M8Distances.CircLoc
public import QD.Statements.M3.M3LocderivClaim
public import QD.Lib.Semicircle

/-!
# Lemma 13.8: far sums of the group derivatives of `C°` from `M3LocderivClaim` (proof of Lemma 13.8)

"The localization paragraphs give band approximations of the first and second derivatives with errors `≤ ℓ_in^{-10⁶C_vol}`
outside the enlargement"; "By Step 1 those outside contribute at most `ℓ_in^{-10⁵C_vol}`, even after summing over groups"
. `farSum_groups_le` applies `QD.M3LocderivClaim.Stmt` at the conjugate pair (`E₁ = E₂ = Re z`, `η = Im z`,
`up₁ = true`, `up₂ = false`, `gf = fun _ => g`) with `s = s' = t`. Its continuation hypotheses then read `NormInv 1`
(`normInv_zero`). For each group `i`, a Hermitian direction `part i` supported within `b'` of the site of a root `r i`, the
group derivative `circDeriv G (inputDrift S t G (part i))` (`itoNoise_circ_eq`) has far entries outside any
`U i` containing the ball of radius `D𝒬 = C_p(b' + b_𝒬)(1 + log 𝖶)^C` around that site summing to `≤ |Λ|²𝖶^{-p}`, hence
`≤ N|Λ|²𝖶^{-p}` over the `N` groups. This is the hypothesis `ε₂` of `relNorm_circ_segment_le`, at each point of the segment.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The normalized-inverse condition `NormInv` of `M3LocderivClaim` (and Lemma 7.10). -/
def NormInvAt (Wt K A : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  IsUnit Z ∧ matOpNorm Z⁻¹ ≤ Wt ^ K ∧
    ∃ l : ℝ, 0 < l ∧ matOpNorm (((l⁻¹ : ℝ) : ℂ) • Z) ≤ A ∧ matOpNorm (((l : ℝ) : ℂ) • Z⁻¹) ≤ A

lemma matOpNorm_one_le : matOpNorm (1 : Matrix Λ Λ ℂ) ≤ 1 := by
  rw [matOpNorm, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma matOpNorm_eq_norm' (Z : Matrix Λ Λ ℂ) : matOpNorm Z = ‖Z‖ := rfl

lemma matOpNorm_sub_le' (X Y : Matrix Λ Λ ℂ) : matOpNorm (X - Y) ≤ matOpNorm X + matOpNorm Y :=
  norm_sub_le X Y

/-- With no continuation (`s' = s`) the factors of `M3LocderivClaim` are `1`, which satisfies `NormInv`.
-/
lemma normInv_zero {Wt K A : ℝ} (hW : 1 ≤ Wt) (hK : 0 ≤ K) (hA : 1 ≤ A) (t : ℝ) (Z : Matrix Λ Λ ℂ) :
    NormInvAt Wt K A (1 - ((t - t : ℝ) : ℂ) • Z) := by
  rw [sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
  refine ⟨isUnit_one, ?_, 1, one_pos, ?_, ?_⟩
  · rw [inv_one]
    exact matOpNorm_one_le.trans (Real.one_le_rpow hW hK)
  · rw [inv_one, Complex.ofReal_one, one_smul]
    exact matOpNorm_one_le.trans hA
  · rw [inv_one, Complex.ofReal_one, one_smul]
    exact matOpNorm_one_le.trans hA

/-- **`NormInv` of a small perturbation of `1`**: `‖Z‖ ≤ 1/2` gives `NormInv (1 - Z)` with `‖(1 - Z)⁻¹‖ ≤ 2`, `l = 1`, for
`𝖶 ≥ 2`, `K ≥ 1`, `A ≥ 2` (the Jacobians `1 - τ𝒳(G, G)S` along the segment, with `‖τ𝒳S‖ ≤ 1/2` as at the proof of Lemma
13.7). -/
lemma normInv_of_small {Wt K A : ℝ} (hW : 2 ≤ Wt) (hK : 1 ≤ K) (hA : 2 ≤ A) {Z : Matrix Λ Λ ℂ} (hZ : ‖Z‖ ≤ 1 / 2) :
    NormInvAt Wt K A (1 - Z) := by
  have h := QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hZ (by rw [norm_one]; norm_num)
  rw [one_smul, norm_one] at h
  have h2 : ‖(1 - Z)⁻¹‖ ≤ 2 := h.2.trans (by norm_num)
  have hWK : 2 ≤ Wt ^ K := hW.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Wt) hK)
  refine ⟨h.1, h2.trans hWK, 1, one_pos, ?_, ?_⟩
  · rw [inv_one, Complex.ofReal_one, one_smul]
    exact (matOpNorm_sub_le' 1 Z).trans (by linarith [matOpNorm_one_le (Λ := Λ), matOpNorm_eq_norm' Z])
  · rw [Complex.ofReal_one, one_smul]
    exact h2.trans hA

/-- **Far sums of the group derivatives of `C°`** (at one point of the insertion segment). -/
theorem farSum_groups_le (hLoc : QD.M3LocderivClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
    ∀ z : ℂ, z.re ∈ Icc a b → 0 < z.im → z.im ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian →
      IsUpperSolution H' (walkMatrix c Λ) t z g → ∀ (𝒢 : Finpartition Λ) (b' : ℝ), 1 ≤ b' →
    let S := walkMatrix c Λ
    let G := shiftedResolvent H' S t z g
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    matOpNorm G ≤ Wt ^ K → M3.HasBlockSumBandApprox b' (Wt ^ (-q)) G →
    NormInvAt Wt K A (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) →
    NormInvAt Wt K A (1 - ((1 - t : ℝ) : ℂ) • (twoRes Gᴴ Gᴴ * cplx S)) →
    Δ + (1 - t : ℝ) * vs ≠ 0 → matOpNorm (transformT (cellAverage 𝒢) (1 - t) Δ vs (pairGap G)) ≤ Wt ^ K →
    ∀ {N : ℕ} (part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (r : Fin N → Root Λ) (U : Fin N → Finset (Fin 3 → ℤ)),
      (∀ i, (part i).IsHermitian) →
      (∀ i x y, block (part i) x y ≠ 0 → (supDist x.1 (r i).site.1 : ℝ) ≤ b' ∧ (supDist y.1 (r i).site.1 : ℝ) ≤ b') →
      (∀ i, matOpNorm (part i) ≤ Wt ^ K) → (∀ i, hsNorm (part i) ≤ Wt ^ K) →
      (∀ i (x : Λ), (supDist x.1 (r i).site.1 : ℝ) ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C →
        x.1 ∈ U i) →
      ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i),
          ‖circDeriv S (cellAverage 𝒢) (1 - t) Δ vs G (inputDrift S t G (part i)) p.1 p.2‖ ≤
        N * ((Fintype.card Λ : ℝ) ^ 2 * Wt ^ (-p)) := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := hLoc cstar hc0 hc1 a b ha hab hb K A hK hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun Wt hW n Λ hΛ c hc hdeg M hM hMK z hre him him1 t ht0 ht1 H' g hH hg 𝒢 b' hb' => ?_⟩
  intro S G Δ vs hGn hband hN₁ hN₂ hΔ hT N part r U hpart hsupp hn hhs hU
  obtain ⟨E, η⟩ := z
  have hW1 : (1 : ℝ) ≤ Wt := by linarith
  have h1 := h Wt hW n Λ hΛ c hc hdeg M hM hMK E E η hre hre him.le him1 true false (fun h => by cases h) t t ht0 le_rfl ht1
    H' (fun _ => g) hH 𝒢 b' hb'
    (fun ζ hζ => by
      rcases hζ with rfl | hζ
      · exact ⟨Or.inl hg, hGn, hband⟩
      · rw [mem_singleton_iff] at hζ
        subst hζ
        exact ⟨Or.inl hg, hGn, hband⟩)
    (fun G' hG' => by
      rcases hG' with rfl | hG'
      · exact hN₁
      · rw [mem_singleton_iff] at hG'
        subst hG'
        exact hN₂)
    (normInv_zero hW1 (by linarith) hA t _) (normInv_zero hW1 (by linarith) hA t _)
  refine (sum_farSum_le _ U fun i => ?_).trans (by rw [Fintype.card_fin])
  have hl := ((h1 (r i) (part i) (hpart i) (hsupp i) (hn i) (hhs i)).2 (by decide)
    (by simpa only [Bool.false_eq_true, ↓reduceIte, him, ← QD.Lib.Semicircle.scStieltjes_conj] using hΔ)
    (by simp only [Bool.false_eq_true, ↓reduceIte, him, ← QD.Lib.Semicircle.scStieltjes_conj]; exact hT)).1
  simp only [Bool.false_eq_true, ↓reduceIte, him, ← QD.Lib.Semicircle.scStieltjes_conj] at hl
  exact farSum_circDeriv_le (cellAverage 𝒢) Δ vs (hpart i) hN₁.1 hl (hU i)

end QD.M8Distances
