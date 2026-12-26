module

public import QD.Proofs.M9Tails.Forms
public import QD.Proofs.M9Tails.TDiff
public import QD.Lib.RegularG2Mono

/-!
# Lemma 14.18: (G2), the invertibility and (14.34) at one instance (proof of Lemma 14.18)

At fixed `J`, `E`, cube, grid and matrices: (G2) on the boxes of side `ℓ_J` from `QD.M9Tails.g2_concrete`; the transforms are
within `1/8` of the identity by the root mean squares on the cells (`QD.Lib.RealFactors.norm_realT_sub_one_le`), their change is
at most `J^{-0.4+γ₁}/v` (`QD.M9Tails.norm_realT_sub_le`), and `QD.M9Tails.forms_abstract` with `τ‖X - X̃‖ ≤ J^{-1/2+γ₁}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `(J^{1/2+γ})² = (J^{-0.4+γ})² J^{1.8}`. -/
lemma rpow_sq_eq {J γ : ℝ} (hJ : 0 < J) :
    (J ^ (1 / 2 + γ)) ^ 2 = (J ^ (-0.4 + γ)) ^ 2 * J ^ (1.8 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_mul hJ.le, ← Real.rpow_add hJ]
  congr 1
  push_cast
  ring

/-- **The last three conclusions at one instance.** -/
theorem rest_conclusions (hM : 1 ≤ M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Jm γ1 β E ε Cemp a Ctl Cpr q : ℝ} (hJ : 1 ≤ J) (hJm : 0 ≤ Jm) (hJJ : Jm ≤ J) (hγ : 0 ≤ γ1) (hγ' : γ1 ≤ 1 / 10000)
    (hβ : β < 2) (hE : |E| ≤ β) (hC : 0 ≤ Cemp)
    (hs1 : 2 * J ^ (-0.0001 : ℝ) ≤ √(4 - β ^ 2) / 2 / 16) (hs2 : J ^ (-1 / 2 + γ1) ≤ 1 / 48) (hε : ε ≤ 1 / 48)
    (ha : a ≤ √(4 - β ^ 2) / 2 / 16) (hCtl : 212 / (√(4 - β ^ 2) / 2) + 2190 ≤ Ctl)
    {𝒢 : Finpartition Λ} (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢)
    {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gt : Λ → ℂ}
    (hg : ∀ x, g x = siteTrace (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x)
    (hgt : ∀ x, gt x = siteTrace (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) x)
    (hGb : ∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤
      J ^ γ1 * profile Cpr q J x.1 y.1)
    (hIm : ∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
      ((J ^ (-γ1) : ℝ) : ℂ) • 1))
    (hd : Real.sqrt (∑ x : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x -
      block (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) x x) ^ 2) ≤ J ^ (1 / 2 + γ1))
    (hX : tauOf J * matOpNorm
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ -
        twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
          (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)ᴴ) ≤ J ^ (-1 / 2 + γ1))
    (hXt : tauOf J * matOpNorm
      (twoRes (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)
          (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt)ᴴ -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε)
    (hcor : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q →
      rmsDeviation Q gt (mscBoundary E) ≤ a ∧
        ExcessesAtMost Cemp a Q (shiftedResolvent (H - V) (walkMatrix c Λ) (timeOf J) (E : ℂ) gt) gt) :
    let S := walkMatrix c Λ
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    let G := shiftedResolvent H S s (E : ℂ) g
    let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
    RegularG2 S Cemp J E (a + 2 * J ^ (-0.0001 : ℝ)) H g ∧
    IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
    matOpNorm (realC S 𝒬 s E g G - realC S 𝒬 s E gt Gt) + matOpNorm (realU S 𝒬 s E g - realU S 𝒬 s E gt) +
        matOpNorm (transfer S τ (twoRes G Gᴴ) - transfer S τ (twoRes Gt Gtᴴ)) ≤ Ctl * J ^ (-0.35 : ℝ) := by
  intro S s τ 𝒬 G Gt
  have hJ0 : 0 < J := by linarith only [hJ]
  obtain ⟨hv0, -, hE4⟩ := QD.Lib.RealFactors.msc_im_lower hE hβ
  set v := √(4 - β ^ 2) / 2 with hvdef
  obtain ⟨-, -, -, hS0, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  have hS : ‖cplx S‖ ≤ 1 := hS0
  have hτs : 1 - s = τ := by
    change 1 - (1 - J ^ (-2 : ℝ)) = J ^ (-2 : ℝ)
    ring
  have hs0 : 0 ≤ s := by
    change 0 ≤ 1 - J ^ (-2 : ℝ)
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
    linarith only [this]
  have hs1' : s < 1 := by
    change 1 - J ^ (-2 : ℝ) < 1
    have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
    linarith only [this]
  -- (G2)
  have hG2 := g2_concrete hM hγ hγ' hJ hJm hJJ hC hg hgt hGb hIm hd hcor
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hcells : ∀ Q ∈ 𝒢.parts, Q ⊆ Λ ∧ IsBoxWithSidesAtLeast (ellOf J) Q := fun Q hQ =>
    ⟨𝒢.le hQ, QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ h𝒢 hQ⟩
  have hell : ellOf Jm ≤ ellOf J := Nat.ceil_mono (Real.rpow_le_rpow hJm hJJ (by norm_num [Numbers.cellExp]))
  -- the transforms
  have hT : ‖realT 𝒬 s E g - 1‖ ≤ 1 / 8 := by
    have h := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1' hE hβ (le_max_right (a + 2 * J ^ (-0.0001 : ℝ)) 0)
      fun Q hQ => ((hG2 Q (hcells Q hQ).1 (hcells Q hQ).2).1).trans (le_max_left _ _)
    refine h.trans ?_
    rw [div_le_iff₀ hv0]
    have : max (a + 2 * J ^ (-0.0001 : ℝ)) 0 ≤ v / 8 := max_le (by linarith only [ha, hs1]) (by positivity)
    linarith only [this]
  have hTt : ‖realT 𝒬 s E gt - 1‖ ≤ 1 / 8 := by
    have h := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1' hE hβ (le_max_right a 0) fun Q hQ => by
      obtain ⟨hQΛ, lo, hi, h1, h2, h3⟩ := hcells Q hQ
      exact ((hcor Q hQΛ ⟨lo, hi, h1, h2, fun i => (Nat.cast_le.2 hell).trans (h3 i)⟩).1).trans (le_max_left _ _)
    refine h.trans ?_
    rw [div_le_iff₀ hv0]
    have : max a 0 ≤ v / 8 := max_le (by linarith only [ha, hv0]) (by positivity)
    linarith only [this]
  have hsum : ∑ x : Λ, matOpNorm (block G x x - block Gt x x) ^ 2 ≤ (J ^ (1 / 2 + γ1)) ^ 2 :=
    (Real.sqrt_le_iff.1 hd).2
  have hgg : ∑ x, ‖g x - gt x‖ ^ 2 ≤ (J ^ (1 / 2 + γ1)) ^ 2 :=
    (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_block hg hgt x) 2).trans hsum
  have hdT := norm_realT_sub_le hJ h𝒢 hs1' hE hβ (Real.rpow_nonneg hJ0.le (-0.4 + γ1)) (rpow_sq_eq hJ0).le hgg
  -- the kernel
  have hK : walkKernel S s (mscBoundary E) (conj (mscBoundary E)) =
      ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹ := by
    rw [walkKernel, QD.Lib.RefInverse.walkLambda_opp hE4]
  have hXK : (1 - s) * ‖twoRes Gt Gtᴴ - ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹‖ ≤
      ε + J ^ (-1 / 2 + γ1) := by
    rw [hτs, ← hK]
    have : 0 ≤ J ^ (-1 / 2 + γ1) := Real.rpow_nonneg hJ0.le _
    exact hXt.trans (by linarith only [this])
  have hXX : (1 - s) * ‖twoRes G Gᴴ - twoRes Gt Gtᴴ‖ ≤ ε + J ^ (-1 / 2 + γ1) := by
    rw [hτs]
    have : 0 ≤ ε := by
      refine le_trans ?_ hXt
      exact mul_nonneg (Real.rpow_nonneg hJ0.le _) (norm_nonneg _)
    exact hX.trans (by linarith only [this])
  obtain ⟨hu, hforms⟩ := forms_abstract hS hs0 hs1' hXK hXX (by linarith only [hε, hs2]) hTt hT hdT
  rw [hτs] at hu hforms
  rw [← hvdef] at hforms
  refine ⟨hG2, hu, ?_⟩
  have hXd : τ * ‖twoRes G Gᴴ - twoRes Gt Gtᴴ‖ ≤ J ^ (-1 / 2 + γ1) := hX
  have e1 : J ^ (-0.4 + γ1) ≤ J ^ (-0.35 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hγ'])
  have e2 : J ^ (-1 / 2 + γ1) ≤ J ^ (-0.35 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hγ'])
  have e3 : J ^ (-0.4 + γ1) / v ≤ J ^ (-0.35 : ℝ) / v := div_le_div_of_nonneg_right e1 hv0.le
  have h35 : 0 ≤ J ^ (-0.35 : ℝ) := Real.rpow_nonneg hJ0.le _
  have e4 : 212 * (J ^ (-0.35 : ℝ) / v) + 2190 * J ^ (-0.35 : ℝ) = (212 / v + 2190) * J ^ (-0.35 : ℝ) := by ring
  have e5 : (212 / v + 2190) * J ^ (-0.35 : ℝ) ≤ Ctl * J ^ (-0.35 : ℝ) := mul_le_mul_of_nonneg_right hCtl h35
  change ‖comparisonC (realT 𝒬 s E g) (transfer S (1 - s) (twoRes G Gᴴ)) -
      comparisonC (realT 𝒬 s E gt) (transfer S (1 - s) (twoRes Gt Gtᴴ))‖ +
    ‖formU S (1 - s) (realT 𝒬 s E g) - formU S (1 - s) (realT 𝒬 s E gt)‖ +
    ‖transfer S τ (twoRes G Gᴴ) - transfer S τ (twoRes Gt Gtᴴ)‖ ≤ Ctl * J ^ (-0.35 : ℝ)
  rw [hτs]
  linarith only [hforms, hXd, e2, e3, e4, e5]

end QD.M9Tails
