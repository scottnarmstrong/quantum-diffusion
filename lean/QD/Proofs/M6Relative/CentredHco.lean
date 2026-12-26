module

public import QD.Proofs.M6Relative.CentredAt

/-!
# Lemma 10.7, Steps 1–3 for `C°_{τ'}`: the coefficient bounds `hco` of `circ_run` at one live time (proof of Lemma 10.7)

`circ_hco_at`: at a time `t ≤ s'` with the basic conditions (`J`, `‖J‖ ≤ C`, `|g - m| ≤ ε`), the distance of `matrixCond`, the
bounds of `realCond` at the length `h ≤ h_max`, `‖G‖ ≤ Wt_j^K` and the band approximations at the two scales, every cell `b` of
side `ℓ` (`box = rootCell ℓ`, `U_j = cellBox ℓ D_j`, singleton grid) has the six entries of the `hco` of `circ_run`:
the uncut variance `≤ (4β²(c⁻¹+64)(2K₀)h_max/M)²` and drift `≤ (4β²(c⁻¹+64+768K₀)2K₀ + 3β((c⁻¹+64)2K₀)²)(h_max/M)²`
(`circ_uncut`, `β = 301 + c⁻¹`, `c = Im m`), and the cut entries of `circ_cuts` at precisions `Wt₁^{-p₁}`, `Wt₂^{-p₂}`.
Deterministic: the caller reads the hypotheses on the stopped path.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The uncut variance bound of `C°_{τ'}` at the length `h`. -/
noncomputable def circVar (c K₀ h : ℝ) (M : ℕ) : ℝ :=
  (4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64) * (2 * K₀)) * (h / M)) ^ 2

/-- The uncut drift bound of `C°_{τ'}` at the length `h`. -/
noncomputable def circDrift (c K₀ h : ℝ) (M : ℕ) : ℝ :=
  (4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64 + 384 * (2 * K₀)) * (2 * K₀)) + 3 * (301 + c⁻¹) * ((c⁻¹ + 64) * (2 * K₀)) ^ 2) *
    (h / M) ^ 2

lemma circVar_mono {c K₀ h h' : ℝ} (hc : 0 < c) (hK : 0 ≤ K₀) (hh : 0 ≤ h) (hhh : h ≤ h') :
    circVar c K₀ h M ≤ circVar c K₀ h' M := by
  unfold circVar
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
  exact div_le_div_of_nonneg_right hhh (Nat.cast_nonneg M)

lemma circDrift_mono {c K₀ h h' : ℝ} (hc : 0 < c) (hK : 0 ≤ K₀) (hh : 0 ≤ h) (hhh : h ≤ h') :
    circDrift c K₀ h M ≤ circDrift c K₀ h' M := by
  unfold circDrift
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
  exact div_le_div_of_nonneg_right hhh (Nat.cast_nonneg M)

/-- **The six coefficient bounds of `circ_run` at one time**, for the cells of side `ℓ`. -/
theorem circ_hco_at {cstar a b' K C p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ}
    (h₁ : CircLoc cstar a b' K (8 + C) p₁ q₁ Cp₁ C₁) (h₂ : CircLoc cstar a b' K (8 + C) p₂ q₂ Cp₂ C₂)
    (hcs : 0 < cstar) (ha : -2 < a) (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) {z : ℂ} (hz : z.re ∈ Set.Icc a b')
    (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {t s' ε K₀ h hmax : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1)
    (hpos : 0 < 1 - t + z.im) (hpos' : 0 < z.im + (1 - s')) (hδH : (s' - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 256) (hεc : ε ≤ (mscOf z).im) (hK₀ : 1 ≤ K₀) (hh : h ^ 2 = (1 - t + z.im)⁻¹)
    (hh0 : 0 ≤ h) (hhm : h ≤ hmax)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {J : Matrix Λ Λ ℂ} (hH : H'.IsHermitian)
    (hbr : if 0 < z.im then IsUpperSolution H' (walkMatrix cd Λ) t z g else IsPositiveBranch H' (walkMatrix cd Λ) t z.re g)
    (hsol : ∀ x, g x = siteTrace (shiftedResolvent H' (walkMatrix cd Λ) t z g) x)
    (hclose : ∀ x, ‖g x - mscOf z‖ ≤ ε)
    (hJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (shiftedResolvent H' (walkMatrix cd Λ) t z g) * cplx (walkMatrix cd Λ))) * J = 1) (hJn : ‖J‖ ≤ C)
    (hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (shiftedResolvent H' (walkMatrix cd Λ) t z g)ᴴ - walkKernel (walkMatrix cd Λ) t (mscOf z) (conj (mscOf z))) ≤ ε)
    (htr : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (direction (walkMatrix cd Λ) ι) x‖ ^ 2 ≤ K₀ * h / (M : ℝ) ^ 2)
    (hvd : ∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t z g) r x‖ ≤
      K₀ * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)
    (hN : ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t z g)
        (shiftedResolvent H' (walkMatrix cd Λ) t z g)ᴴ ι else 0) ≤ K₀ * h ^ 3 / M)
    (hD : ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (shiftedResolvent H' (walkMatrix cd Λ) t z g)ᴴ r‖ ≤ K₀ * h ^ 4 / (M : ℝ) ^ 2)
    {Wt₁ Wt₂ w₁ w₂ : ℝ} (hW₁ : 2 ≤ Wt₁) (hW₂ : 2 ≤ Wt₂) (hM₁ : (M : ℝ) ≤ Wt₁ ^ K) (hM₂ : (M : ℝ) ≤ Wt₂ ^ K)
    (hA₁ : 8 + C ≤ Wt₁ ^ K) (hA₂ : 8 + C ≤ Wt₂ ^ K)
    (hG₁ : matOpNorm (shiftedResolvent H' (walkMatrix cd Λ) t z g) ≤ Wt₁ ^ K)
    (hG₂ : matOpNorm (shiftedResolvent H' (walkMatrix cd Λ) t z g) ≤ Wt₂ ^ K) (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (hb₁ : M3.HasBlockSumBandApprox w₁ (Wt₁ ^ (-q₁)) (shiftedResolvent H' (walkMatrix cd Λ) t z g))
    (hb₂ : M3.HasBlockSumBandApprox w₂ (Wt₂ ^ (-q₂)) (shiftedResolvent H' (walkMatrix cd Λ) t z g))
    {ℓ D₁ D₂ : ℕ} (hℓ : 0 < ℓ) (hD₁₂ : D₁ ≤ D₂)
    (hL₁ : Cp₁ * (w₁ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁)
    (hL₂ : Cp₂ * (w₂ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂) (b : Cell Λ ℓ) :
    let G := shiftedResolvent H' (walkMatrix cd Λ) t z g
    let N := M7.centredCircNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z)) (pairStar z)
      t s' G Gᴴ
    let R := M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z))
      (pairStar z) t s' G Gᴴ
    familyVariance (fun ι => (Matrix.of (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0) :
        Matrix Λ Λ ℂ)) ≤ circVar (mscOf z).im K₀ hmax M ∧
    ‖(Matrix.of (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r)) : Matrix Λ Λ ℂ)‖ ≤
      circDrift (mscOf z).im K₀ hmax M ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2 ∧
    ‖(Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)) ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2 ∧
    ‖(Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂)) := by
  intro G N R
  have hzA : |z.re| < 2 := abs_lt.2 ⟨ha.trans_le hz.1, hz.2.trans_lt hb'⟩
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hSn : ‖cplx (walkMatrix cd Λ)‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  obtain ⟨-, hm⟩ := mscOf_facts hzA hη0 hη1
  have hK0 : 0 ≤ K₀ := by linarith
  obtain ⟨u1, u2⟩ := circ_uncut hcs hcd hdeg hzA hη0 hη1 ht hts hs1 hpos hδH hε0 hε hεc hK₀ hh hh0 hM hsol hclose
    hdist htr hvd hN hD (rootCell ℓ) b
  have l₁ := circ_locHyps hSn hzA hη0 hη1 ht hts hs1 hpos hδH hε0 hε hεc hsol hclose hJ hJn hdist hG₁ hb₁ hA₁
  have l₂ := circ_locHyps hSn hzA hη0 hη1 ht hts hs1 hpos hδH hε0 hε hεc hsol hclose hJ hJn hdist hG₂ hb₂ hA₂
  have hvs := circ_scalar_ne hzA hη0 hη1 hs1 hpos'
  obtain ⟨c1, c2, c3, c4⟩ := circ_cuts h₁ h₂ hW₁ hW₂ hΛ cd hcd hdeg hM hM₁ hM₂ (M6.singletonGrid Λ) z hz hη0 hη1 ht hts
    hs1 H' g hH hbr hvs hw₁ hw₂ l₁ l₂ hℓ hD₁₂ hL₁ hL₂ b
  exact ⟨u1.trans (circVar_mono hm hK0 hh0 hhm), u2.trans (circDrift_mono hm hK0 hh0 hhm), c1, c2, c3, c4⟩

end QD.M6Relative
