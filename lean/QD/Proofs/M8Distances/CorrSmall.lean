module

public import QD.Proofs.M8Distances.CorrCirc
public import QD.Proofs.M8Distances.CorrInputs
public import QD.Proofs.M8Distances.CorrBand
public import QD.Proofs.M8Distances.CorrNum
public import QD.Proofs.M8Distances.CorrPhi
public import QD.Proofs.M8Distances.CorrSol
public import QD.Proofs.M8Distances.CorrCount
public import QD.Proofs.M8Distances.CorrEps
public import QD.Proofs.M8Distances.CircZero
public import QD.Proofs.M8Distances.GroupNorm
public import QD.Lib.BulkHalf
public import QD.Lib.CubeBox
public import QD.Lib.SiteFacts

/-!
# Lemma 13.8: the change of `C°` at a correction while `h̃ ≤ 2h` (proof of Lemma 13.8)

`relNorm_circ_correction_small`: at a correction time `t ≥ s₀` with `h̃ ≤ 2h`, for the truncated correction
`Y = ∑ᵢ partᵢ` built on insertion boxes (`M8.IsInsertionBoxes`, parts `corrPart`, Hermitian, of norm `≤ ℓ_in^{-10000}`), from
the distances `≤ μ ≤ 1/8` before the correction, the band of `G` (stop clause (iii)), the changes along the insertion segment
((13.17) at the orders `≤ Q`, (13.18)) and the derivative bounds at order zero (`B₁ = ℓ_in^{-1000}`,
`B₂ = ℓ_in^{-900}`): `‖C°(G⁺) - C°(G⁻)‖_{τ,η} ≤ ℓ_in^{-850}` for `ℓ_in` large.

Composition: `relNorm_circ_correction_le` with `K_x = 2C_vol + 1`, `p = 4C_vol + 1000`, `A = max(-a, b)`; the groups of
`correction_groups` with `b' = C₁h̃ℓ_in^{3·10⁻⁸}`, `R = C_p(b' + b_𝒬)(1 + log ℓ_in)^C`; the band along the segment by
`segment_band_le` and `card_mul_rpow_le` (`q_* ≥ 10⁸(C_vol + q + 1)`); the numerics `corr_eps_le`, `corr_geom_le`, `phi_le`,
`eventually_logpow_le`, `eventually_corr_rhs_le`.
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- `ℓ_in^{-900} ≤ 1/8` for `ℓ_in ≥ 2`. -/
lemma rpow_neg900_le {L : ℝ} (hL : 2 ≤ L) : L ^ (-900 : ℝ) ≤ 1 / 8 := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-900 : ℝ) ≤ L ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : L ^ (-3 : ℝ) = (L ^ 3)⁻¹ := by
    rw [Real.rpow_neg hL0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h8 : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have h3 : (L ^ 3)⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h8; linarith)
  linarith

/-- **The change of `C°` at a correction while `h̃ ≤ 2h`.** -/
theorem relNorm_circ_correction_small (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt) (hFl : QD.M1FloorClaim.Stmt)
    (hLoc : QD.M3LocderivClaim.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 3 ≤ C₁) {Cvol : ℝ}
    (hCvol : 0 < Cvol) :
    ∃ q : ℝ, 0 < q ∧ ∀ Cg : ℝ, ∀ᶠ L : ℝ in atTop, ∀ qs : ℕ, Cvol + q + 1 ≤ (1 / 10 ^ 8 : ℝ) * qs →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n → (n : ℝ) ^ 3 ≤ L ^ Cvol →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * L →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≤ L ^ Cvol →
    ∀ z : ℂ, z.re ∈ Icc a b → 0 < z.im → z.im ≤ 1 → z.im⁻¹ ≤ L ^ Cvol →
    ∀ t : ℝ, M8.startTime L ≤ t → t < 1 → heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
    StableAt (M := M) (walkMatrix cd Λ) t z →
    ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
    ∀ {N : ℕ} (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - t) 0) B assign xQ →
    ∀ (ℓw : ℝ) (qm : ℕ) (γ : ℕ → ℝ) (Ψhat Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ), part = corrPart ℓw qm γ Ψhat B assign xQ Y' →
      (∀ i, (part i).IsHermitian) → (∀ i, ‖part i‖ ≤ L ^ (-10000 : ℝ)) →
    ∀ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y = ∑ i, part i →
    ∀ Q : ℕ, qs ≤ Q → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 / 8 →
    ∀ gl : Λ → ℂ, IsUpperSolution H (walkMatrix cd Λ) t z gl →
    let S := walkMatrix cd Λ
    let G0 := shiftedResolvent H S t z gl
    let circ := circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
    distFromWalk S (cellAverage 𝒢) t z (conj z) (scStieltjes z) (scStieltjes (conj z)) gl (fun x => conj (gl x))
      (twoRes G0 G0ᴴ) ≤ ENNReal.ofReal μ →
    distSame (1 - t) z.im (twoRes G0 G0) (walkKernel S t (scStieltjes z) (scStieltjes z)) ≤ μ →
    (∀ G' ∈ ({G0, G0ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      heightLength (1 - t) 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
        ‖block G' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) →
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ gu : Λ → ℂ, IsUpperSolution (H + (u : ℂ) • Y) S t z gu →
      (∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm
        (QD.M3.jumpDenominators L (heightLength (1 - t) 0) qs) k (shiftedResolvent (H + (u : ℂ) • Y) S t z gu - G0) *
          siteProj M y) ≤ L ^ (-1000 : ℝ)) ∧
      ‖twoRes (shiftedResolvent (H + (u : ℂ) • Y) S t z gu) (shiftedResolvent (H + (u : ℂ) • Y) S t z gu)ᴴ -
        twoRes G0 G0ᴴ‖ ≤ L ^ (-900 : ℝ) * heightLength (1 - t) z.im ^ 2 ∧
      ‖twoRes (shiftedResolvent (H + (u : ℂ) • Y) S t z gu) (shiftedResolvent (H + (u : ℂ) • Y) S t z gu) -
        twoRes G0 G0‖ ≤ L ^ (-900 : ℝ) * heightLength (1 - t) z.im ^ 2) →
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))) (Matrix.of.symm dG) 0 ∧
        ∀ x, ‖siteProj M x * dG * siteProj M x‖ ≤ L ^ (-1000 : ℝ)) →
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ T' : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε)) →
      ∃ dX : Matrix Λ Λ ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (twoRes (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))
            (shiftedResolvent (H + (u : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S t z (gc ε))ᴴ)) (Matrix.of.symm dX) 0 ∧
        (1 - t) * ‖dX‖ ≤ L ^ (-900 : ℝ)) →
    ∀ g' : Λ → ℂ, IsUpperSolution (H + ((1 : ℝ) : ℂ) • Y) S t z g' →
      relNorm (energyForm S (1 - t) z.im) (circ (shiftedResolvent (H + ((1 : ℝ) : ℂ) • Y) S t z g') - circ G0) ≤
        ENNReal.ofReal (L ^ (-850 : ℝ)) := by
  have hA : max (-a) b < 2 := max_lt (by linarith) hb
  have hKx : (1 : ℝ) ≤ 2 * Cvol + 1 := by linarith
  obtain ⟨q, hq, Cp, C, K, hCp, hC, hK, hseg⟩ :=
    relNorm_circ_correction_le hEnt hFl hLoc hc0 hc1 ha hab hb hKx hA (p := 4 * Cvol + 1000) (by linarith)
  have hκ : 0 ≤ circConst₂ (max (-a) b) := by unfold circConst₂; positivity
  refine ⟨q, hq, fun Cg => ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1024 / (4 - max (-a) b ^ 2)),
    eventually_ge_atTop (1 + 2 / √((4 - max (-a) b ^ 2) / 64)), eventually_logpow_le (C₁ + 2 + 2 * Cp * (C₁ + Cg)) hC,
    eventually_corr_rhs_le hK.le hc₁ hκ] with L hL2 hL1024 hLv hlog hrhs
  intro qs hqs n Λ hΛ hn hn3 cd hcd hdeg 𝒢 h𝒢 M hM hM2 z hre him him1 himL t ht0 ht1 hratio hst H hH N B assign xQ hB
    ℓw qm γ Ψhat Y' part hpart hpartH hpartN Y hY Q hqQ μ hμ0 hμ8 gl hgl S G0 circ hd hdS hband hch hJ hX g' hg'
  subst hpart
  -- numerics in `L`
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have ht0' : 0 ≤ t := by
    have : L ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    unfold M8.startTime at ht0
    linarith
  have hPK : L ^ Cvol ≤ L ^ (2 * Cvol + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMP : (M : ℝ) ≤ L ^ Cvol := (le_self_pow₀ hM1 (by norm_num : (2 : ℕ) ≠ 0)).trans hM2
  have hvK : 1 + 2 / √((4 - max (-a) b ^ 2) / 64) ≤ L ^ (2 * Cvol + 1) := by
    have : L ≤ L ^ (2 * Cvol + 1) := by simpa using Real.rpow_le_rpow_of_exponent_le hL1 hKx
    linarith
  have hreA : |z.re| ≤ max (-a) b :=
    abs_le.2 ⟨by linarith [le_max_left (-a) b, hre.1], hre.2.trans (le_max_right _ _)⟩
  have hcardΛ : (Fintype.card Λ : ℝ) ≤ L ^ Cvol := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    push_cast
    exact hn3
  have hcardM : (Fintype.card (Λ × Fin M) : ℝ) ≤ L ^ (2 * Cvol + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc (Fintype.card Λ : ℝ) * M ≤ L ^ Cvol * L ^ Cvol := mul_le_mul hcardΛ hMP (by positivity) (by positivity)
      _ = L ^ (2 * Cvol) := by rw [← Real.rpow_add hL0]; ring_nf
      _ ≤ L ^ (2 * Cvol + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hθ1 : L ^ (-10000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hK1 : 1 ≤ L ^ (2 * Cvol + 1) := Real.one_le_rpow hL1 (by linarith)
  have hps : ∀ i, hsNorm (corrPart ℓw qm γ Ψhat B assign xQ Y' i) ≤ L ^ (2 * Cvol + 1) := fun i => by
    refine (hsNorm_le_card_mul _).trans ?_
    calc (Fintype.card (Λ × Fin M) : ℝ) * ‖corrPart ℓw qm γ Ψhat B assign xQ Y' i‖ ≤ L ^ (2 * Cvol + 1) * 1 :=
          mul_le_mul hcardM ((hpartN i).trans hθ1) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hL1000 : L ^ (-1000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hL900 : L ^ (-900 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hL900' := rpow_neg900_le hL2
  -- heights
  have hτ0 : 0 < 1 - t := by linarith
  have hT : L ≤ heightLength (1 - t) 0 := le_heightLength_of_startTime hL0 ht0 ht1
  have hT1 : 1 ≤ heightLength (1 - t) 0 := hL1.trans hT
  have hh₀ : 0 < heightLength (1 - t) z.im := Real.rpow_pos_of_pos (by linarith) _
  have hh₀T : heightLength (1 - t) z.im ≤ heightLength (1 - t) 0 := by
    unfold heightLength
    rw [add_zero]
    exact Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by norm_num)
  -- the width `b'` and the radius `R`
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = C₁ * heightLength (1 - t) 0 * L ^ (3 / 10 ^ 8 : ℝ) := ⟨_, rfl⟩
  have hLp : 1 ≤ L ^ (3 / 10 ^ 8 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hb'1 : C₁ * heightLength (1 - t) 0 ≤ b' := by
    rw [hb']
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hLp
  have hb'2 : heightLength (1 - t) 0 * L ^ (3 / 10 ^ 8 : ℝ) ≤ b' := by
    rw [hb', mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hb'0 : 1 ≤ b' := (one_le_mul_of_one_le_of_one_le (by linarith) hT1).trans hb'1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Cp * (b' + (M3.gridDiameter 𝒢 : ℝ)) * (1 + Real.log L) ^ C := ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (mul_nonneg hCp.le (add_nonneg (by linarith) (Nat.cast_nonneg _)))
      (Real.rpow_nonneg (by linarith) _)
  -- the groups
  have hcT : 0 < c₁ * heightLength (1 - t) 0 := mul_pos hc₁ (by linarith)
  obtain ⟨o, U, hoU, hUbox, hUm, hsupp, hball⟩ := correction_groups hcT hB ℓw qm γ Ψhat Y' hb'1 R
  have hYH : Y.IsHermitian := hY ▸ isHermitian_sum Finset.univ hpartH
  obtain ⟨g, hg, hg0, huniq⟩ := segment_solutions hst hH hYH hgl
  have e1 := huniq 1 g' hg'
  subst e1 hg0
  have hΛbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcd x j)
  have hε : (Fintype.card Λ : ℝ) * (2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) ≤ L ^ (-q) :=
    card_mul_rpow_le hL2 hcardΛ hqs
  have key := hseg L hL2 n Λ hΛ hn cd hcd hdeg 𝒢 M hM (hMP.trans hPK) z hre hreA him him1 (himL.trans hPK) hvK t μ
    (heightLength (1 - t) z.im) ht0' ht1 hμ0 hμ8 hh₀ le_rfl hst H Y hH (corrPart ℓw qm γ Ψhat B assign xQ Y') hpartH hY
    (fun i => ((hpartN i).trans hθ1).trans hK1) hps o b' hb'0 hsupp U _ _ hoU hUbox hUm
    (hh₀T.trans (le_add_of_le_of_nonneg (le_mul_of_one_le_left (by linarith) (by linarith)) (by positivity)))
    (fun i x hx => hball i x (by rw [hR]; exact hx)) g hg
    (fun H' hH' g'' hg'' => hasZeroSums_circOf hSums hW hc0 hc1 ha hab hb hΛbox hcd hdeg 𝒢 ht0' ht1.le hre him1 hM hH'
      hg'')
    (by simp only [Complex.ofReal_zero, zero_smul, add_zero]; exact hd)
    (by simp only [Complex.ofReal_zero, zero_smul, add_zero]; exact hdS)
    (QD.Lib.BulkHalf.tau_walkKernel_le hA hreA him him1 hcd0 hdeg hL1024 ht0 ht1.le)
    (fun u hu x => by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact (norm_pairGap_le_of_jump (hch u hu (g u) (hg u)).1 x).trans hL1000)
    (fun u hu => by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact (mul_le_of_le_heightSq him.le (by linarith) (norm_nonneg _) (hch u hu (g u) (hg u)).2.1).1.trans hL900)
    (fun u hu => by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact (mul_le_of_le_heightSq him.le (by linarith) (norm_nonneg _) (hch u hu (g u) (hg u)).2.2).2.trans hL900')
    (fun u hu => segment_band_le (by linarith) (by linarith) hqQ hband (hch u hu (g u) (hg u)).1 hb'2 hε)
    (Real.rpow_nonneg hL0.le _) hJ hX
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNc : (N : ℝ) ≤ (Fintype.card Λ : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast card_insertionBoxes_le hB
  obtain ⟨hε0, hε1, hε2⟩ := corr_eps_le (Cvol := Cvol) hL1 (Nat.cast_nonneg N) hNc hcardΛ (τ := 1 - t) (by linarith)
    (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn3
  obtain ⟨hgeo1, hgeo2⟩ := corr_geom_le (by linarith : (0 : ℝ) ≤ C₁) hc₁ hT1 hratio hR0
  have hphi := phi_le (by linarith : (0 : ℝ) ≤ C₁) hCp.le hC.le hL1 hT hb'.le h𝒢 (Nat.cast_nonneg _)
  rw [← hR] at hphi
  have hΦ0 : 0 ≤ C₁ + 2 + 2 * (R / heightLength (1 - t) 0) := by
    have : 0 ≤ R / heightLength (1 - t) 0 := div_nonneg hR0 (by linarith)
    linarith
  have h := hrhs _ hΦ0 (hphi.trans hlog) _ _ _ _ (Nat.cast_nonneg _) hgeo2 (sq_nonneg _) hgeo1 hε0 hε1 hε2
  refine le_trans (le_of_eq ?_) h
  ring

end QD.M8Distances
