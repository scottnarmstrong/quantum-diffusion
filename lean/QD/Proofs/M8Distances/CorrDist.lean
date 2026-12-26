module

public import QD.Proofs.M8Distances.CorrSmall
public import QD.Proofs.M8Distances.CorrLarge
public import QD.Proofs.M8Distances.CorrJump
public import QD.Proofs.M8Distances.DistJump
public import QD.Proofs.M8Distances.Damping
public import QD.Proofs.M8Distances.Jump

/-!
# Lemma 13.8: the jumps at a correction

"Thus both distances change by at most `ℓ_in^{-700}`."

`correction_jump_le`: in the setting of `relNorm_circ_correction_small` (without `h̃ ≤ 2h`), for the upper solutions `g⁻` of
`H` and `g⁺` of `H + Ỹ'`: every block changes by at most `ℓ_in^{-1000}` (`block_jump_le`, (13.17) at `u = 1`), the
distance from any fixed reference grows by at most `ℓ_in^{-700}` (`distFromWalk_jump_le` with `δ = ℓ_in^{-1000}`, `e₂ = ℓ_in^{-900}`,
`e₃ = ℓ_in^{-850}`: `relNorm_circ_correction_small` if `h̃ ≤ 2h`, `relNorm_circ_correction_large` otherwise), and `distSame`
against any fixed matrix grows by at most `ℓ_in^{-900}` (`distSame_jump_le`, (13.18) at `u = 1`).
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- `c L^{-p} ≤ L^{-q}` for large `L` when `q < p`. -/
lemma eventually_mul_rpow_le (c : ℝ) {p q : ℝ} (hpq : q < p) : ∀ᶠ L : ℝ in atTop, c * L ^ (-p) ≤ L ^ (-q) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (sub_pos.2 hpq)).eventually_ge_atTop c] with L hL hc
  have e : L ^ (-q) = L ^ (p - q) * L ^ (-p) := by
    rw [← Real.rpow_add hL]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL.le _)

/-- **The jumps at a correction.** -/
theorem correction_jump_le (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt) (hFl : QD.M1FloorClaim.Stmt)
    (hLoc : QD.M3LocderivClaim.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 3 ≤ C₁) {Cvol : ℝ}
    (hCvol : 0 < Cvol) :
    ∃ q : ℝ, 0 < q ∧ ∀ Cg : ℝ, ∀ᶠ L : ℝ in atTop, ∀ qs : ℕ, Cvol + q + 1 ≤ (1 / 10 ^ 8 : ℝ) * qs →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n → (n : ℝ) ^ 3 ≤ L ^ Cvol →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * L →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≤ L ^ Cvol →
    ∀ z : ℂ, z.re ∈ Icc a b → 0 < z.im → z.im ≤ 1 → z.im⁻¹ ≤ L ^ Cvol →
    ∀ t : ℝ, M8.startTime L ≤ t → t < 1 →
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
      let G1 := shiftedResolvent (H + ((1 : ℝ) : ℂ) • Y) S t z g'
      (∀ x y : Λ, ‖block (G1 - G0) x y‖ ≤ L ^ (-1000 : ℝ)) ∧
      (∀ (w : Λ → ℂ) (K : Matrix Λ Λ ℂ),
        distOpp S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
            (traceGap g' (fun x => conj (g' x))) (twoRes G1 G1ᴴ) w K ≤
          distOpp S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
            (traceGap gl (fun x => conj (gl x))) (twoRes G0 G0ᴴ) w K + ENNReal.ofReal (L ^ (-700 : ℝ))) ∧
      ∀ K : Matrix Λ Λ ℂ, distSame (1 - t) z.im (twoRes G1 G1) K ≤ distSame (1 - t) z.im (twoRes G0 G0) K +
        L ^ (-900 : ℝ) := by
  obtain ⟨q, hq, hsmall⟩ := relNorm_circ_correction_small hEnt hSums hFl hLoc hW hc0 hc1 ha hab hb hc₁ hC₁ hCvol
  obtain ⟨C, hC, hjump⟩ := distFromWalk_jump_le hSums hW hc0 hc1 ha hab hb
  refine ⟨q, hq, fun Cg => ?_⟩
  filter_upwards [hsmall Cg, eventually_ge_atTop (2 : ℝ),
    eventually_mul_rpow_le (4 / 3 * circConst₂ (max (-a) b) * 2) (p := 900) (q := 850) (by norm_num),
    eventually_mul_rpow_le (3 + C) (p := 850) (q := 700) (by norm_num)] with L hsm hL2 hk1 hk2
  intro qs hqs n Λ hΛ hn hn3 cd hcd hdeg 𝒢 h𝒢 M hM hM2 z hre him him1 himL t ht0 ht1 hst H hH N B assign xQ hB
    ℓw qm γ Ψhat Y' part hpart hpartH hpartN Y hY Q hqQ μ hμ0 hμ8 gl hgl S G0 hd hdS hband hch hJ hX g' hg' G1
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have ht0' : 0 ≤ t := by
    have : L ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    unfold M8.startTime at ht0
    linarith
  have hτ0 : 0 < 1 - t := by linarith
  have h10 : L ^ (-1000 : ℝ) ≤ L ^ (-900 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h98 : L ^ (-900 : ℝ) ≤ L ^ (-850 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL1000 : L ^ (-1000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hL900 : L ^ (-900 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hch1 := hch 1 h1 g' hg'
  have hYH : Y.IsHermitian := hY ▸ isHermitian_sum Finset.univ hpartH
  have hH' : (H + ((1 : ℝ) : ℂ) • Y).IsHermitian := hH.add (isHermitian_real_smul hYH 1)
  have e3 : relNorm (energyForm S (1 - t) z.im)
      (circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) G1 -
        circOf S (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) G0) ≤
      ENNReal.ofReal (L ^ (-850 : ℝ)) := by
    by_cases hr : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im
    · exact hsm qs hqs n Λ hΛ hn hn3 cd hcd hdeg 𝒢 h𝒢 M hM hM2 z hre him him1 himL t ht0 ht1 hr hst H hH B assign xQ hB
        ℓw qm γ Ψhat Y' part hpart hpartH hpartN Y hY Q hqQ μ hμ0 hμ8 gl hgl hd hdS hband hch hJ hX g' hg'
    · have hr' : 3 * (1 - t) < z.im := by
        rw [ratio_iff hτ0 him.le] at hr
        linarith
      refine (relNorm_circ_correction_large hSums hW hc0 hc1 ha hab hb hΛ hn hcd hdeg 𝒢 hM hre him him1 ht0' ht1 hr'
        hst hH hpartH hY hμ0 (by linarith) hgl hd
        (fun u hu gu hgu => ⟨fun x => (norm_pairGap_le_of_jump (hch u hu gu hgu).1 x).trans hL1000,
          (mul_le_of_le_heightSq him.le (by linarith) (norm_nonneg _) (hch u hu gu hgu).2.1).1.trans hL900⟩)
        (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _) hJ hX hg').trans (ENNReal.ofReal_le_ofReal ?_)
      have hκ : 0 ≤ circConst₂ (max (-a) b) := by unfold circConst₂; positivity
      have : 4 / 3 * (circConst₂ (max (-a) b) * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ))) ≤
          4 / 3 * circConst₂ (max (-a) b) * 2 * L ^ (-900 : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith : L ^ (-1000 : ℝ) + L ^ (-900 : ℝ) ≤ 2 * L ^ (-900 : ℝ)) hκ
        linarith
      linarith
  have hδ : ∀ x, ‖siteProj M x * (G1 - G0) * siteProj M x‖ ≤ L ^ (-1000 : ℝ) := fun x =>
    norm_pairGap_le_of_jump hch1.1 x
  have he₂ := (mul_le_of_le_heightSq him.le (by linarith) (norm_nonneg _) hch1.2.1).2
  have hdist := hjump Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) cd hcd hdeg 𝒢 hM z hre him him1 t ht0' ht1.le H
    (H + ((1 : ℝ) : ℂ) • Y) hH hH' gl g' hgl hg' (L ^ (-1000 : ℝ)) (L ^ (-900 : ℝ)) (L ^ (-850 : ℝ))
    (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _) hδ he₂ e3
  have hsum : L ^ (-1000 : ℝ) + L ^ (-900 : ℝ) + L ^ (-850 : ℝ) + C * L ^ (-1000 : ℝ) ≤ L ^ (-700 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (h10.trans h98) hC.le
    linarith
  refine ⟨fun x y => block_jump_le hch1.1 x y,
    fun w K => (hdist w K).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum)), fun K => ?_⟩
  exact distSame_jump_le (by linarith) _ _ K hch1.2.2

end QD.M8Distances
