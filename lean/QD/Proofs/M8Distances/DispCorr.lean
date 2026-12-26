module

public import QD.Proofs.M8Distances.CorrM8
public import QD.Proofs.M8Distances.DispCore
public import QD.Proofs.M8Distances.LeftLimit
public import QD.Proofs.M8Distances.LocEntries
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Lib.CubeDist
public import QD.Lib.PersistShared
public import QD.Lib.CubeCutoff

/-!
# Lemma 13.8, Step 4: the displacement jump at a correction, at the level of §13 (proof of Lemma 13.8)

"By (13.18) the normalized changes are at most `ℓ_in^{-700}`." `correction_disp_jump`: in the constant order of the statement (that
of `correction_jumps`), at a correction time `t ∈ [s₀, s_fin]`, for an input `H` before the correction satisfying the stopping
clauses there, while `h̃ ≤ 2h`, every displacement error of `X⁺` at an upper solution of `H + Ỹ'` exceeds the one at `G j` by at
most `ℓ_in^{-700}`. Inputs: (13.17) (the far blocks of `G⁺`), (13.18) (`‖ΔX⁺‖ ≤ ℓ_in^{-900}h²`), `M7aFourierCutoffClaim`
(the multiplier bound of a fixed cube cutoff, constant `K_max` over the three directions), Proposition 5.1 (uniqueness of the upper
solution of the stopping clauses). Sizes: `‖G‖ ≤ (Im z)⁻¹ ≤ ℓ_in^{C_vol}`, `C_vol' = C_vol + 3`, `q*₀` with
`10¹⁰C_vol' < 10⁻⁸q_*`, `ℓ_in ≥ max(2^{200}K_max, 100)`.
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

open QD.Lib.CutoffMultiplier

/-- `|xᵢ - yᵢ| ≤ n` in a cube of side `n`. -/
lemma abs_coord_le_of_cube {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (i : Fin 3) (x y : Λ) :
    |(((x.1 - y.1) i : ℤ) : ℝ)| ≤ n := by
  have h1 := abs_sub_le_supDist x.1 y.1 i
  have h2 := QD.Lib.CubeDist.supDist_le_of_cube hΛ x y
  have h3 : |((x.1 i - y.1 i : ℤ) : ℝ)| ≤ (supDist x.1 y.1 : ℝ) := by exact_mod_cast h1
  rw [Pi.sub_apply]
  exact h3.trans h2

/-- `h ≥ 1` while `h̃ ≤ 2h`, for `1 - t ≤ ℓ_in^{-2}` and `ℓ_in ≥ 2`. -/
lemma one_le_heightLength_of_ratio {t η L : ℝ} (ht : 0 < 1 - t) (hL : 2 ≤ L) (hs : 1 - L ^ (-2 : ℝ) ≤ t)
    (hr : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η) : 1 ≤ heightLength (1 - t) η := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < 1 - t + 0 := by linarith
  have hsq := QD.Lib.Moment.heightLength_sq ht0
  have hp := QD.Lib.Moment.heightLength_pos ht0
  have hL2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
  have h4 : (4 : ℝ) ≤ heightLength (1 - t) 0 ^ 2 := by
    rw [hsq, add_zero]
    have h1 : 1 - t ≤ (L ^ 2)⁻¹ := by linarith
    have h2 : L ^ 2 ≤ (1 - t)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) ht]
      exact h1
    nlinarith
  by_contra hlt
  push Not at hlt
  have h2 : heightLength (1 - t) 0 < 2 := by linarith
  have h3 : heightLength (1 - t) 0 ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ h2 hp.le (by norm_num)
  linarith

/-- `2(Im z)⁻¹ ≤ ℓ_in^{C_vol + 3}` and `n³ ≤ ℓ_in^{C_vol + 3}` from the bounds by `ℓ_in^{C_vol}`. -/
lemma sizes_shift {L Cvol x : ℝ} (hL : 2 ≤ L) (hx : x ≤ L ^ Cvol) : 2 * x ≤ L ^ (Cvol + 3) ∧ x ≤ L ^ (Cvol + 3) := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ Cvol ≤ L ^ (Cvol + 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : 2 * L ^ Cvol ≤ L ^ (Cvol + 3) := by
    calc 2 * L ^ Cvol ≤ L ^ (1 : ℝ) * L ^ Cvol := by rw [Real.rpow_one]; gcongr
      _ = L ^ (Cvol + 1) := by rw [← Real.rpow_add hL0]; ring_nf
      _ ≤ L ^ (Cvol + 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact ⟨by linarith, hx.trans h1⟩

/-- `10¹⁰(C_vol + 3) < 10⁻⁸q_*` once `q_* ≥ ⌈10¹⁸(C_vol + 3)⌉₊ + 1`. -/
lemma qStar_large {Cvol : ℝ} {qs : ℕ} (h : ⌈(10 : ℝ) ^ 18 * (Cvol + 3)⌉₊ + 1 ≤ qs) :
    (10 : ℝ) ^ (10 : ℕ) * (Cvol + 3) < (10 : ℝ) ^ (-8 : ℤ) * qs := by
  have h1 : ((⌈(10 : ℝ) ^ 18 * (Cvol + 3)⌉₊ + 1 : ℕ) : ℝ) ≤ qs := by exact_mod_cast h
  have h2 := Nat.le_ceil ((10 : ℝ) ^ 18 * (Cvol + 3))
  push_cast at h1
  have e : (10 : ℝ) ^ (-8 : ℤ) = 1 / 10 ^ 8 := by norm_num
  rw [e]
  have h3 : (1 / 10 ^ 8 : ℝ) * ((10 : ℝ) ^ 18 * (Cvol + 3) + 1) ≤ 1 / 10 ^ 8 * qs :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have e2 : (1 / 10 ^ 8 : ℝ) * ((10 : ℝ) ^ 18 * (Cvol + 3) + 1) = (10 : ℝ) ^ (10 : ℕ) * (Cvol + 3) + 1 / 10 ^ 8 := by ring
  rw [e2] at h3
  linarith

/-- A fixed cube cutoff with one multiplier constant for the three directions (`M7aFourierCutoffClaim`).
-/
lemma exists_cutoff_multBound (hF : QD.M7aFourierCutoffClaim.Stmt) :
    ∃ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ ∧ (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, MultBound χ i K := by
  obtain ⟨χ, hχ, hχ01⟩ := QD.Lib.CubeCutoff.exists_cubeCutoff
  have h := fun i : Fin 3 => exists_multBound hF hχ i
  choose Kf hKf0 hKf using h
  refine ⟨χ, hχ, hχ01, Kf 0 + Kf 1 + Kf 2, by linarith [hKf0 0, hKf0 1, hKf0 2], fun i => ?_⟩
  refine (hKf i).mono ?_
  have h0 := hKf0 0
  have h1 := hKf0 1
  have h2 := hKf0 2
  fin_cases i <;> simp <;> linarith

/-- **The displacement jump at a correction**, in the constant order of the statement. -/
theorem correction_disp_jump (hJump : QD.M8Jump.Stmt) (hStab : QD.Stability.Stmt) (hXj : QD.M8XjumpClaim.Stmt)
    (hF : QD.M7aFourierCutoffClaim.Stmt) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
    ∀ Cpr : ℝ, 1 ≤ Cpr →
    ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
    ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
    ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
    ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
    ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
    ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
    ∀ Cgrid : ℝ, 0 < Cgrid →
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
    ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
    ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
    ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
    M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
      let S := walkMatrix c Λ
      let 𝒬 := cellAverage 𝒢
      let ℓin := M8.ellIn M Θ
      let s₀ := M8.startTime ℓin
      let sFin := M8.finTime ℓ
      let jfin := M8.jFin ℓ ℓin
      ∀ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₀.IsHermitian → IsRangeOne H₀ →
        M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀ →
      ∀ g₀ : ℕ → Λ → ℂ, (∀ j, j ≤ jfin → IsUpperSolution H₀ S s₀ (M8.param E ℓ j) (g₀ j)) →
      ∀ t : ℝ, M8.IsCorrectionTime ℓ ℓin t → s₀ ≤ t → t ≤ sFin →
      let qm := M8.qMax qStar (M8.correctionsFrom ℓ ℓin t)
      ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
        M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar H₀ g₀ t H qm →
      ∀ (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gs : ℕ → Λ → ℂ),
        (∀ j, j ≤ jfin → IsUpperSolution H S t (M8.param E ℓ j) (gs j) ∧
          G j = shiftedResolvent H S t (M8.param E ℓ j) (gs j)) →
      let hT := heightLength (1 - t) 0
      let γ := M3.jumpDenominators ℓin hT qStar
      let hj : ℕ → ℝ := fun j => heightLength (1 - t) (M8.eta ℓ j)
      ∀ Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y'.IsHermitian → IsRangeOne Y' →
      ∀ (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
        M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ →
      let Yt := M8.truncatedCorrection ℓin qm γ (M8.fejerAverage hT (M8.weightFull jfin qm ℓin γ hj G)) B assign xQ Y'
      ∀ j, j ≤ jfin → ∀ g' : Λ → ℂ, IsUpperSolution (H + ((1 : ℝ) : ℂ) • Yt) S t (M8.param E ℓ j) g' →
        let z := M8.param E ℓ j
        let G1 := shiftedResolvent (H + ((1 : ℝ) : ℂ) • Yt) S t z g'
        heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
        ∀ (i : Fin 3) (Kw : Matrix Λ Λ ℂ), displacementError (1 - t) z.im i (twoRes G1 G1ᴴ) Kw ≤
          displacementError (1 - t) z.im i (twoRes (G j) (G j)ᴴ) Kw + ℓin ^ (-700 : ℝ) := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μ1, hμ1, hμ1', hJ1⟩ := hJump cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μ2, hμ2, -, hX1⟩ := hXj cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  refine ⟨min μ1 μ2, lt_min hμ1 hμ2, (min_le_left _ _).trans hμ1', fun μ hμ hμm => ?_⟩
  obtain ⟨ν1, hν1, hν1μ, hJ2⟩ := hJ1 μ hμ (hμm.trans (min_le_left _ _))
  obtain ⟨ν2, hν2, -, hX2⟩ := hX1 μ hμ (hμm.trans (min_le_right _ _))
  refine ⟨min ν1 ν2, lt_min hν1 hν2, (min_le_left _ _).trans_lt hν1μ, fun μ₀ hμ₀ hμ₀m => ?_⟩
  intro b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨Q1, hJ3⟩ := hJ2 μ₀ hμ₀ (hμ₀m.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨Q2, hX3⟩ := hX2 μ₀ hμ₀ (hμ₀m.trans (min_le_right _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨max (max Q1 Q2) (⌈(10 : ℝ) ^ 18 * (Cvol + 3)⌉₊ + 1), fun qStar hqS qin cbox hcbox Cgrid hCgrid => ?_⟩
  have hqs := qStar_large (le_of_max_le_right hqS)
  obtain ⟨M1, hJ4⟩ := hJ3 qStar ((le_max_left _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨M2, hX4⟩ := hX3 qStar ((le_max_right _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨χ, hχ, hχ01, Kc, hKc0, hKc⟩ := exists_cutoff_multBound hF
  obtain ⟨M3, hM3⟩ := exists_M0_ellIn (max (Kc * 2 ^ 200) 100)
  refine ⟨max (max M1 M2) (max M3 1), fun M hM => ?_⟩
  intro Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ hR1 hinit g₀
    hg₀ t ht hs₀t htf qm H hH hcl G gs hG hT γ hj Y' hY' hY'1 N B assign xQ hB Yt j hjj g' hg' z G1 hratio i Kw
  have hMr1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hM1n : 1 ≤ M := by exact_mod_cast hMr1
  have hJc := hJ4 M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs
    c hc hdeg 𝒢 h𝒢 hord H₀ hH₀ hR1 hinit g₀ hg₀ t ht hs₀t htf H hH hcl G gs hG Y' hY' hY'1 N B assign xQ hB j hjj
  have hXc := hX4 M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs
    c hc hdeg 𝒢 h𝒢 hord H₀ hH₀ hR1 hinit g₀ hg₀ t ht hs₀t htf H hH hcl G gs hG Y' hY' hY'1 N B assign xQ hB j hjj
  obtain ⟨hgs, hGj⟩ := hG j hjj
  have hGj' : G j = shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ j) (gs j) := hGj
  have hLbig := hM3 M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) b₁ b₂ cbox Θ ℓ hset
  have hL100 : (100 : ℝ) ≤ ℓin := (le_max_right _ _).trans hLbig
  have hLK : Kc * 2 ^ 200 ≤ ℓin := (le_max_left _ _).trans hLbig
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1n hset
  have hL1 : (1 : ℝ) ≤ ℓin := by linarith
  have hL2 : (2 : ℝ) ≤ ℓin := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hKL : Kc * 2 ^ 200 ≤ ℓin ^ (99 : ℝ) :=
    hLK.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) ≤ 99))
  -- sizes from the orders
  obtain ⟨hord1, -, -, -⟩ := hord
  have hΘ0 : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
  have hn3 : ((M8.sideLength ℓ : ℕ) : ℝ) ^ 3 ≤ ℓin ^ Cvol := by
    nlinarith [sq_nonneg ℓ, sq_nonneg (M : ℝ)]
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by
    nlinarith [sq_nonneg (M : ℝ), pow_nonneg (Nat.cast_nonneg (M8.sideLength ℓ) : (0 : ℝ) ≤ M8.sideLength ℓ) 3]
  have hn1 : 1 ≤ M8.sideLength ℓ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
  -- the parameter
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hη0 : 0 < M8.eta ℓ j := mul_pos (pow_pos two_pos j) (Real.rpow_pos_of_pos hℓ0 _)
  have him : 0 < (M8.param E ℓ j).im := hzim ▸ hη0
  have hzinv : (M8.param E ℓ j).im⁻¹ ≤ ℓin ^ Cvol := by
    rw [hzim]
    have h1 : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ (by norm_num))
    have h2 : (ℓ ^ (-2 : ℝ))⁻¹ = ℓ ^ 2 := by rw [Real.rpow_neg hℓ0.le, inv_inv, Real.rpow_two]
    exact (inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _) h1).trans (h2.le.trans hℓ2)
  -- the time
  have ht1 : t < 1 := by
    have h : t ≤ 1 - ℓ ^ (-2 : ℝ) := htf
    linarith [Real.rpow_pos_of_pos hℓ0 (-2 : ℝ)]
  have ht0 : 0 ≤ t := by
    have h : 1 - ℓin ^ (-2 : ℝ) ≤ t := hs₀t
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hst := stableAt_of (M := M) hStab hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1) hc hdeg hM1n ht0 ht1.le him
  have htot : 0 < 1 - t + (M8.param E ℓ j).im := by linarith
  have hT0 : 0 < heightLength (1 - t) 0 := QD.Lib.Moment.heightLength_pos (by linarith)
  -- the band at `gs j`
  obtain ⟨gb, hgb, hband⟩ := band_of_stopClauses hcl (Nat.le_add_right _ _) hL1 hT0 hjj
  have e2 : gb = gs j := (hst H hH).1.unique hgb hgs
  subst e2
  -- norms
  have hH1 : (H + ((1 : ℝ) : ℂ) • Yt).IsHermitian := by
    rw [Complex.ofReal_one, one_smul]
    exact hH.add (QD.Lib.M8Path.isHermitian_truncatedCorrection _ _ _ _ _ _ _ _)
  have hnG := QD.Lib.M8GoodSet.norm_shifted_le_inv_im hc' hdeg hH ht1.le hgs
  have hnG1 := QD.Lib.M8GoodSet.norm_shifted_le_inv_im hc' hdeg hH1 ht1.le hg'
  obtain ⟨hBsz, -⟩ := sizes_shift hL2 hzinv
  obtain ⟨-, hn3'⟩ := sizes_shift hL2 hn3
  have hcard : (Λ.card : ℝ) ≤ ((M8.sideLength ℓ : ℕ) : ℝ) ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube hΛ]
    push_cast
    exact le_rfl
  -- the change clauses at `u = 1`
  have hch := ((hJc 1 zero_le_one le_rfl).1 g' hg').1
  have hX := ((hXc 1 zero_le_one le_rfl).1 g' hg').1.2.2
  rw [hGj'] at hch hX
  rw [hGj']
  change matOpNorm (twoRes G1 G1ᴴ - _) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) ^ 2 at hX
  rw [← hzim] at hX
  refine disp_jump_core (by omega) hχ hχ01 (hKc i) hKc0 hKL hL2 (by linarith) hn1 hn3' hcard hqs
    (qStar_le_qMax_sub hL1 ht qStar) (abs_coord_le_of_cube hΛ i) htot
    (one_le_heightLength_of_ratio (by linarith) hL2 hs₀t hratio) hT0 hratio hBsz hnG hnG1 hband
    (fun k hk x y => (hch k hk).2.1 x y) hX Kw

end QD.M8Distances
