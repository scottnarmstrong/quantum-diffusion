module

public import QD.Proofs.M6Relative.CentredHco
public import QD.Proofs.M6Relative.GenericHyps
public import QD.Proofs.M6Relative.GenericAsym
public import QD.Proofs.M6Relative.GenericCond
public import QD.Proofs.M6Relative.RealScales
public import QD.Proofs.M6Relative.GenericScale
public import QD.Lib.M6Path
public import QD.Lib.RangeOne

/-!
# Lemma 10.7, Steps 1–3 for `C°_{τ'}`: the coefficient bounds read from the closed conditions at one time
(proof of Lemma 10.7)

`circ_bands`: the two band approximations of `G` ("`W = M` or `n + M`") at any `z`, from the positivity bound
`Re X⁺ ≤ C_pos p²` and `‖H‖ ≤ C_H` of `locCond` and `‖G‖ ≤ Ch²`. `circ_hco_cond`: the six `hco` entries of `circ_run` at a time
`t` of `[s₀, s']` whose unknowns lie in `circCond ∩ locCond`, for the cells of side `ℓ`, at the scales `W₁ = M`
(`w₁ = h₀M^{0.001}`) and `W₂ = n + M` (`w₂ = M^{2b+2}`), `K = 2b + 1`, `A = 8 + C`. Deterministic.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.M6Path QD.Lib.GridSingleton

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The two band approximations** of `G` at one time (any `z`): beyond `h₀M^{0.001}` with error `M^{-q₁}` and beyond
`M^{2b+2}` with error `(n + M)^{-q₂}`. -/
theorem circ_bands (hE7 : QD.M7aExpConjClaim.Stmt) :
    ∃ cF : ℝ, 0 < cF ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → ∀ (M : ℕ) (S : Matrix Λ Λ ℝ) (t : ℝ)
    (z : ℂ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), IsRangeOne H' → IsUnit (shiftedArg H' S t z g) →
    ∀ (C CH Cpos Cpr q q₁ q₂ b h h₀ : ℝ), 0 ≤ C → ‖shiftedResolvent H' S t z g‖ ≤ C * h ^ 2 → ‖H'‖ ≤ CH →
    (∀ x y : Λ, (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g)ᴴ x y).re ≤
      Cpos * M6.sqProfile Cpr q h x.1 y.1) →
    0 ≤ CH → 0 ≤ Cpos → 0 < Cpr → 40 ≤ q → 0 < b → 0 ≤ q₂ → 2000 * (q₁ + 4 * b + 2) ≤ q →
    0 < h → h ≤ 2 * h₀ → 1 / 2 ≤ h₀ → h₀ ≤ (M : ℝ) ^ b → 1 ≤ (M : ℝ) →
    54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ M →
    M3.HasBlockSumBandApprox (h₀ * (M : ℝ) ^ (0.001 : ℝ)) ((M : ℝ) ^ (-q₁)) (shiftedResolvent H' S t z g) ∧
    M3.HasBlockSumBandApprox ((M : ℝ) ^ (2 * b + 2)) (((n : ℝ) + M) ^ (-q₂)) (shiftedResolvent H' S t z g) := by
  obtain ⟨cF, hcF, hfar⟩ := band_far hE7
  refine ⟨cF, hcF, fun n Λ hΛ M S t z H' g hR hU C CH Cpos Cpr q q₁ q₂ b h h₀ hC hGn hHn hpos hCH hCpos hCpr hq40
    hb hq₂ hq hh hhh hh₀ hh₀b hM1 hMn hMf hn => ⟨?_, ?_⟩⟩
  · exact band_near hCpr hq40 hh hCpos (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hpos
      (near_small hb hCpr hq (by linarith) hM1 hMn hh hhh hh₀ hh₀b)
  · have hMr : (0 : ℝ) < M := by linarith
    have hG2 := norm_le_pow hC hMr hh hhh hh₀b hGn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcard : (Fintype.card Λ : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
      rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ, Nat.cast_pow]
      exact pow_le_pow_left₀ hn0 (by linarith) 3
    have herr : (Fintype.card Λ : ℝ) * (2 * ((4 * C + 1) * (M : ℝ) ^ (2 * b)) *
        Real.exp (-(cF * (M : ℝ) ^ (2 * b + 2)) / (1 + 2 * CH * ((4 * C + 1) * (M : ℝ) ^ (2 * b))))) ≤
        ((n : ℝ) + M) ^ (-q₂) := by
      refine le_trans ?_ (far_small (C' := 4 * C + 1) (by linarith) hb.le hq₂ hM1 hn hMf)
      refine mul_le_mul hcard (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (far_ratio hcF hCH (by linarith) hb.le hM1))
        (by positivity)) (by positivity) (by positivity)
    exact hfar Λ M H' hR S t z g hU CH ((4 * C + 1) * (M : ℝ) ^ (2 * b)) ((M : ℝ) ^ (2 * b + 2)) _ hCH
      (by positivity) (Real.rpow_nonneg hMr.le _) hHn hG2 herr

/-- `M ≤ M^K` and `A ≤ M^K` pass to `n + M`. -/
lemma pow_le_add_pow {n : ℕ} {M : ℕ} {K x : ℝ} (hM : 1 ≤ (M : ℝ)) (hK : 0 ≤ K) (hx : x ≤ (M : ℝ) ^ K) :
    x ≤ ((n : ℝ) + M) ^ K :=
  hx.trans (Real.rpow_le_rpow (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hK)

/-- **The six coefficient bounds of `circ_run` at one time from the closed conditions** (`circCond ∩ locCond`), for the cells
of side `ℓ` with enlargements `D₁ ≤ D₂` beyond the widths at `W₁ = M` and `W₂ = n + M`. -/
theorem circ_hco_cond (hE7 : QD.M7aExpConjClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (ha : -2 < a) (hb' : b' < 2) :
    ∃ cF : ℝ, 0 < cF ∧ ∀ {b C p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ},
    CircLoc cstar a b' (2 * b + 1) (8 + C) p₁ q₁ Cp₁ C₁ → CircLoc cstar a b' (2 * b + 1) (8 + C) p₂ q₂ Cp₂ C₂ →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ} {z : ℂ}, z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
    ∀ {T ε K CH Cpos Cpr q : ℝ} {len : ℝ → ℝ} {t s₀ s' h₀ : ℝ} {v : CubeDirection Λ M → ℝ} {g : Λ → ℂ}
      {J : Matrix Λ Λ ℂ},
    0 ≤ s₀ → s₀ ≤ t → t ≤ s' → s' ≤ 1 → 0 < z.im + (1 - s') → (s' - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 →
    0 ≤ ε → ε ≤ 1 / 256 → ε ≤ (mscOf z).im → 1 ≤ K →
    len t ^ 2 = (1 - t + z.im)⁻¹ → 0 < len t → len t ≤ 2 * h₀ → 1 / 2 ≤ h₀ → h₀ ≤ (M : ℝ) ^ b →
    (if 0 < z.im then IsUpperSolution (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g
      else IsPositiveBranch (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z.re g) →
    (∀ x, g x = siteTrace (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g) x) →
    (∀ x, ‖g x - mscOf z‖ ≤ ε) →
    IsUnit (shiftedArg (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g) →
    ‖shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g‖ ≤ C * len t ^ 2 → ‖J‖ ≤ C →
    (t, v, g, shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g, J) ∈
      circCond (walkMatrix cd Λ) z.im (mscOf z) T ε K len ∩ locCond (walkMatrix cd Λ) T CH Cpos Cpr q len →
    0 < b → 0 < Cpr → 40 ≤ q → 2000 * (q₁ + 4 * b + 2) ≤ q → 0 ≤ q₂ → 0 ≤ CH → 0 ≤ Cpos →
    2 ≤ (M : ℝ) → 20 + 4 * C + 1 ≤ (M : ℝ) → 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ M → 1 ≤ h₀ * (M : ℝ) ^ (0.001 : ℝ) →
    ∀ {ℓ D₁ D₂ : ℕ}, 0 < ℓ → D₁ ≤ D₂ → Cp₁ * (h₀ * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁ ≤ D₁ →
    Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ D₂ → ∀ b₀ : Cell Λ ℓ,
    let G := shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t z g
    let N := M7.centredCircNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z)) (pairStar z)
      t s' G Gᴴ
    let R := M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z))
      (pairStar z) t s' G Gᴴ
    familyVariance (fun ι => (Matrix.of (if rootCell ℓ ι.root = b₀ then Matrix.of.symm (N ι) else 0) :
        Matrix Λ Λ ℂ)) ≤ circVar (mscOf z).im K (2 * h₀) M ∧
    ‖(Matrix.of (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b₀), Matrix.of.symm (R r)) : Matrix Λ Λ ℂ)‖ ≤
      circDrift (mscOf z).im K (2 * h₀) M ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (cellBox ℓ D₁ b₀.1) (cellBox ℓ D₂ b₀.1)
        (if rootCell ℓ ι.root = b₀ then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * (M : ℝ) ^ (-p₁)) ^ 2 ∧
    ‖(Matrix.of (midCut (cellBox ℓ D₁ b₀.1) (cellBox ℓ D₂ b₀.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b₀), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * (M : ℝ) ^ (-p₁)) ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (cellBox ℓ D₂ b₀.1)
        (if rootCell ℓ ι.root = b₀ then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ((n : ℝ) + M) ^ (-p₂)) ^ 2 ∧
    ‖(Matrix.of (outCut (cellBox ℓ D₂ b₀.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b₀), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * ((n : ℝ) + M) ^ (-p₂)) := by
  obtain ⟨cF, hcF, hbands⟩ := circ_bands hE7
  refine ⟨cF, hcF, fun {b C p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂} h₁ h₂ {n Λ} hΛ {cd} hcd hdeg {M z} hz hη0 hη1 {T ε K CH Cpos Cpr q}
    {len} {t s₀ s' h₀} {v} {g} {J} hs₀ hts₀ hts hs1 hpos' hδ hε0 hε hεc hK hlen hlen0 hhh hh₀ hh₀b hbr hsol hclose hU
    hGn hJn hmem hb hCpr hq40 hq hq₂ hCH hCpos hM2 hMC hMn hMf hn hw₁ {ℓ D₁ D₂} hℓ hD₁₂ hL₁ hL₂ b₀ => ?_⟩
  intro G N R
  obtain ⟨⟨⟨⟨ht0, -⟩, hJ, hd, -, -⟩, -, htr, hvd, hN, hD⟩, -, hH, hpos⟩ := hmem
  have hC : 0 ≤ C := (norm_nonneg _).trans hJn
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM1n : 1 ≤ M := by exact_mod_cast hM1
  have hMr : (0 : ℝ) < M := by linarith
  have hpt : 0 < 1 - t + z.im := by linarith
  have hδH := ratio_antitone hts₀ hpt hδ
  have hzA : |z.re| < 2 := abs_lt.2 ⟨ha.trans_le hz.1, hz.2.trans_lt hb'⟩
  have hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes G Gᴴ -
      walkKernel (walkMatrix cd Λ) t (mscOf z) (conj (mscOf z))) ≤ ε := by
    rw [norm_specGap_conj hη0]
    exact hd
  obtain ⟨hb₁, hb₂⟩ := hbands n Λ hΛ M (walkMatrix cd Λ) t z (input (walkMatrix cd Λ) v) g
    (QD.Lib.RangeOne.isRangeOne_sum_direction _ v) hU C CH Cpos Cpr q q₁ q₂ b (len t) h₀ hC hGn hH hpos hCH hCpos hCpr
    hq40 hb hq₂ hq hlen0 hhh hh₀ hh₀b hM1 hMn hMf hn
  have hKe : (0 : ℝ) ≤ 2 * b + 1 := by linarith
  have hMK : (M : ℝ) ≤ (M : ℝ) ^ (2 * b + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ 2 * b + 1 by linarith)
    rwa [Real.rpow_one] at this
  have hG2 := norm_le_pow hC hMr hlen0 hhh hh₀b hGn
  have hGM : matOpNorm G ≤ (M : ℝ) ^ (2 * b + 1) := by
    have e : (M : ℝ) ^ (2 * b) * M = (M : ℝ) ^ (2 * b + 1) := by rw [Real.rpow_add hMr, Real.rpow_one]
    have hb2 : 0 < (M : ℝ) ^ (2 * b) := Real.rpow_pos_of_pos hMr _
    change ‖G‖ ≤ _
    rw [← e]
    nlinarith
  have hAM : 8 + C ≤ (M : ℝ) ^ (2 * b + 1) := by linarith
  have hgd : (M3.gridDiameter (M6.singletonGrid Λ) : ℝ) = 0 := by
    rw [gridDiameter_singletonGrid, Nat.cast_zero]
  have hL₁' : Cp₁ * (h₀ * (M : ℝ) ^ (0.001 : ℝ) + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log M) ^ C₁ ≤ D₁ := by
    rw [hgd, add_zero]
    exact hL₁
  have hL₂' : Cp₂ * ((M : ℝ) ^ (2 * b + 2) + M3.gridDiameter (M6.singletonGrid Λ)) *
      (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ D₂ := by
    rw [hgd, add_zero]
    exact hL₂
  have hW₂ : (2 : ℝ) ≤ (n : ℝ) + M := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hw₂ : (1 : ℝ) ≤ (M : ℝ) ^ (2 * b + 2) := Real.one_le_rpow hM1 (by linarith)
  exact circ_hco_at h₁ h₂ hcs ha hb' hΛ hcd hdeg hM1n hz hη0 hη1 ht0 hts hs1 hpt hpos' hδH hε0 hε hεc hK hlen
    hlen0.le hhh (isHermitian_input _ v) hbr hsol hclose hJ hJn hdist htr hvd hN hD hM2 hW₂ hMK
    (pow_le_add_pow hM1 hKe hMK) hAM (pow_le_add_pow hM1 hKe hAM) hGM (pow_le_add_pow hM1 hKe hGM) hw₁ hw₂ hb₁ hb₂ hℓ
    hD₁₂ hL₁' hL₂' b₀

end QD.M6Relative
