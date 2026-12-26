module

public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8XjumpClaim
public import QD.Statements.M1.Stability
public import QD.Proofs.M8Distances.CorrDist
public import QD.Proofs.M8Distances.CorrOrder
public import QD.Proofs.M8Distances.Band
public import QD.Lib.M8Lengths
public import QD.Lib.M8Shared

/-!
# Lemma 13.8: the jumps at a correction, at the level of §13 (proof of Lemma 13.8)

It instantiates (13.17) and (13.18) (their constants are the minima, maxima) and supplies every
hypothesis of `correction_jump_le` (with the interval `[min a 0, max b 0]`, which contains `Re z_j`):
the parts (`truncatedCorrection_parts`), `q_* ≤ q_max - 3` (`qStar_le_qMax_sub`), the distances and the band from the stopping
clauses at the solution `gs j` (uniqueness, Proposition 5.1), the change clauses at the orders `≤ q_max - 3`, the derivative
clauses at order zero (`norm_pairGap_le_of_jump`, `mul_le_of_le_heightSq`), and `ℓ_in` large (`exists_M0_ellIn`).
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

/-- `ℓ_in ≥ L₀` once `M` is large, uniformly over the setups. -/
lemma exists_M0_ellIn (L₀ : ℝ) : ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ b₁ b₂ cbox Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ →
    L₀ ≤ M8.ellIn M Θ := by
  set e : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with he
  have he0 : 0 < e := by rw [he]; positivity
  refine ⟨max 1 (max L₀ 1 ^ e⁻¹), fun M hM b₁ b₂ cbox Θ ℓ hset => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM1n : 1 ≤ M := by exact_mod_cast hM1
  have hb := (QD.Lib.M8Lengths.ellIn_bounds hM1n hset).1
  rw [← he] at hb
  have hx0 : 0 ≤ max L₀ 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max L₀ 1 ^ e⁻¹) ^ e ≤ (M : ℝ) ^ e :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) ((le_max_right _ _).trans hM) he0.le
  rw [Real.rpow_inv_rpow hx0 he0.ne'] at h1
  linarith [le_max_left L₀ 1]

/-- **The jumps at a correction**, in the constant order of the statement. -/
theorem correction_jumps (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt) (hJump : QD.M8Jump.Stmt)
    (hStab : QD.Stability.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hLoc : QD.M3LocderivClaim.Stmt)
    (hXj : QD.M8XjumpClaim.Stmt) (hW : QD.WardPairClaim.Stmt) :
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
        (∀ x y : Λ, ‖block (G1 - G j) x y‖ ≤ ℓin ^ (-1000 : ℝ)) ∧
        (∀ (w : Λ → ℂ) (K : Matrix Λ Λ ℂ),
          distOpp S 𝒬 (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
              (traceGap g' (fun x => conj (g' x))) (twoRes G1 G1ᴴ) w K ≤
            distOpp S 𝒬 (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
              (traceGap (gs j) (fun x => conj (gs j x))) (twoRes (G j) (G j)ᴴ) w K +
              ENNReal.ofReal (ℓin ^ (-700 : ℝ))) ∧
        ∀ K : Matrix Λ Λ ℂ, distSame (1 - t) z.im (twoRes G1 G1) K ≤
          distSame (1 - t) z.im (twoRes (G j) (G j)) K + ℓin ^ (-900 : ℝ) := by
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
  obtain ⟨q, hq, hev⟩ := correction_jump_le hEnt hSums hFl hLoc hW hc0 hc1 (lt_min ha (by norm_num : (-2 : ℝ) < 0))
    ((min_le_right a 0).trans (le_max_right b 0)) (max_lt hb (by norm_num : (0 : ℝ) < 2)) hc₁ hC₁ hCvol
  refine ⟨max (max Q1 Q2) ⌈(10 : ℝ) ^ 8 * (Cvol + q + 1)⌉₊, fun qStar hqS qin cbox hcbox Cgrid hCgrid => ?_⟩
  have hqs : Cvol + q + 1 ≤ (1 / 10 ^ 8 : ℝ) * qStar := by
    have h1 : ((⌈(10 : ℝ) ^ 8 * (Cvol + q + 1)⌉₊ : ℕ) : ℝ) ≤ qStar := by exact_mod_cast (le_max_right _ _).trans hqS
    have h2 := (Nat.le_ceil ((10 : ℝ) ^ 8 * (Cvol + q + 1))).trans h1
    linarith
  obtain ⟨M1, hJ4⟩ := hJ3 qStar ((le_max_left _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨M2, hX4⟩ := hX3 qStar ((le_max_right _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((hev Cgrid).and (eventually_ge_atTop (28 : ℝ)))
  obtain ⟨M3, hM3⟩ := exists_M0_ellIn L₀
  refine ⟨max (max M1 M2) (max M3 1), fun M hM => ?_⟩
  intro Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ hR1 hinit g₀
    hg₀ t ht hs₀t htf qm H hH hcl G gs hG hT γ hj Y' hY' hY'1 N B assign xQ hB Yt j hjj g' hg' z G1
  have hMr1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hM1n : 1 ≤ M := by exact_mod_cast hMr1
  have hJc := hJ4 M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs
    c hc hdeg 𝒢 h𝒢 hord H₀ hH₀ hR1 hinit g₀ hg₀ t ht hs₀t htf H hH hcl G gs hG Y' hY' hY'1 N B assign xQ hB j hjj
  have hXc := hX4 M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs
    c hc hdeg 𝒢 h𝒢 hord H₀ hH₀ hR1 hinit g₀ hg₀ t ht hs₀t htf H hH hcl G gs hG Y' hY' hY'1 N B assign xQ hB j hjj
  obtain ⟨hgs, hGj⟩ := hG j hjj
  have hGj' : G j = shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ j) (gs j) := hGj
  rw [hGj'] at hJc hXc
  rw [hGj']
  obtain ⟨hevL, hL28⟩ := hL₀ ℓin (hM3 M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) b₁ b₂ cbox Θ ℓ hset)
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1n hset
  have hL1 : (1 : ℝ) ≤ ℓin := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  -- sizes from the orders
  obtain ⟨hord1, -, -, -⟩ := hord
  have hΘ0 : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
  have hn3 : ((M8.sideLength ℓ : ℕ) : ℝ) ^ 3 ≤ ℓin ^ Cvol := by
    nlinarith [sq_nonneg ℓ, sq_nonneg (M : ℝ)]
  have hM2 : (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := by
    nlinarith [sq_nonneg ℓ, pow_nonneg (Nat.cast_nonneg (M8.sideLength ℓ) : (0 : ℝ) ≤ M8.sideLength ℓ) 3]
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by
    nlinarith [sq_nonneg (M : ℝ), pow_nonneg (Nat.cast_nonneg (M8.sideLength ℓ) : (0 : ℝ) ≤ M8.sideLength ℓ) 3]
  have hn1 : 1 ≤ M8.sideLength ℓ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
  -- the parameter
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hη0 : 0 < M8.eta ℓ j := mul_pos (pow_pos two_pos j) (Real.rpow_pos_of_pos hℓ0 _)
  have him : 0 < (M8.param E ℓ j).im := hzim ▸ hη0
  have him1 : (M8.param E ℓ j).im ≤ 1 := hzim ▸ QD.Lib.M8Shared.eta_le_one hℓ1 hL28 hjj
  have hzinv : (M8.param E ℓ j).im⁻¹ ≤ ℓin ^ Cvol := by
    rw [hzim]
    have h1 : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ (by norm_num))
    have h2 : (ℓ ^ (-2 : ℝ))⁻¹ = ℓ ^ 2 := by rw [Real.rpow_neg hℓ0.le, inv_inv, Real.rpow_two]
    exact (inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _) h1).trans (h2.le.trans hℓ2)
  have hfin : M8.finTime ℓ ≤ 1 := by
    unfold M8.finTime
    linarith [Real.rpow_nonneg hℓ0.le (-2 : ℝ)]
  have hre := QD.Lib.M8Shared.param_re_mem hE hfin j
  -- the time
  have ht1 : t < 1 := by
    have h : t ≤ 1 - ℓ ^ (-2 : ℝ) := htf
    linarith [Real.rpow_pos_of_pos hℓ0 (-2 : ℝ)]
  have ht0 : 0 ≤ t := by
    have h : 1 - ℓin ^ (-2 : ℝ) ≤ t := hs₀t
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hst := stableAt_of (M := M) hStab hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1) hc hdeg hM1n ht0 ht1.le him
  have htot : 0 < 1 - t + M8.eta ℓ j := by linarith
  -- the parts
  have hηi : ∀ i, 0 ≤ M8.eta ℓ i := fun i => (mul_pos (pow_pos two_pos i) (Real.rpow_pos_of_pos hℓ0 _)).le
  obtain ⟨hYsum, hpartH, hpartN⟩ := truncatedCorrection_parts (P := Finset.range (jfin + 1)) (K := M8.ordersUpTo qm)
    (ℓin := ℓin) (ℓw := ℓin) (γ' := γ) (h := hj) (G := G) (qmax := qm) (γ := γ) (hT := hT) (B := B) (assign := assign) (xQ := xQ)
    (fun i _ => (Real.rpow_nonneg (by linarith [hηi i] :
      (0 : ℝ) ≤ 1 - t + M8.eta ℓ i) _ : 0 ≤ heightLength (1 - t) (M8.eta ℓ i))) hY' (by linarith)
  -- the stopping clauses at `gs j`
  obtain ⟨gc, hgc, hdc, hdSc, -⟩ := hcl j hjj
  have e1 : gc = gs j := (hst H hH).1.unique hgc hgs
  subst e1
  obtain ⟨gb, hgb, hband⟩ := band_of_stopClauses hcl (Nat.le_add_right _ _) hL1 (Real.rpow_pos_of_pos (by linarith) _)
    hjj
  have e2 : gb = gs j := (hst H hH).1.unique hgb hgs
  subst e2
  have key := hevL qStar hqs (M8.sideLength ℓ) Λ hΛ hn1 hn3 c hc hdeg 𝒢 h𝒢 M hM1n hM2 (M8.param E ℓ j) hre him him1
    hzinv t hs₀t ht1 hst H hH B assign xQ hB ℓin qm γ (M8.fejerAverage hT (M8.weightFull jfin qm ℓin γ hj G)) Y' _ rfl
    hpartH hpartN Yt hYsum (qm - 3) (qStar_le_qMax_sub hL1 ht qStar) μ hμ.le
    (hμm.trans ((min_le_left _ _).trans (hμ1'.trans (by norm_num)))) (gs j) hgs hdc.le hdSc.le hband
    (fun u hu gu hgu => by
      have h1 := (hJc u hu.1 hu.2).1 gu hgu
      have h2 := (hXc u hu.1 hu.2).1 gu hgu
      rw [hzim]
      exact ⟨fun k hk x y => (h1.1 k hk).2.1 x y, h2.1.2.2, h2.2.2.2⟩)
    (fun u hu T' gc' hgc' => by
      obtain ⟨dG, hdG, hk, -⟩ := (hJc u hu.1 hu.2).2 T' gc' hgc'
      exact ⟨dG, hdG, fun x => norm_pairGap_le_of_jump (fun k hk' x y => (hk k hk').2.1 x y) x⟩)
    (fun u hu T' gc' hgc' => by
      obtain ⟨⟨dX, hdX, -, -, hop⟩, -⟩ := (hXc u hu.1 hu.2).2 T' gc' hgc'
      exact ⟨dX, hdX, (mul_le_of_le_heightSq hη0.le htot (norm_nonneg _) hop).1⟩)
    g' hg'
  exact key

end QD.M8Distances
