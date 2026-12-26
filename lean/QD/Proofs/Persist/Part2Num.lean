module

public import QD.Proofs.Persist.Upsilon
public import QD.Proofs.Persist.Budget

/-!
# Persistence, part 2 (block): the numerics

Proposition 8.11 (Steps 1, 3 and 4 for the block test). The coefficients of Lemma 8.20 carry the
ratio `υ/𝖻` of the fourth-power parameter to the block threshold: for the continuation
`υ/𝖻 = R² h_d^{1/2} h⁻¹ / (J^{10⁻⁴} h^{-1/2}) ≤ R² C_d^{1/2} J^{10⁻⁸/2 - 10⁻⁴}` (`h_d ≤ C_d J^{10⁻⁸} h`), with jumps
`υ/𝖻 = L^{-0.03}`; both are at most `Υ = (√|C_d| + 2) R² L^{-9·10⁻⁵}` (`upsilonCont_div_bCont_le`, `jump_ratio_le`).
`eventually_block_budget`: the drift error `C R^200 Υ · 2R ≤ 1/16` and the variance `2 (C M⁻¹ R⁴ Υ) R ≤ V` for large `L`.
`block_count_le`: the count of the events of part 2 is at most `exp(A M L^{10⁻⁶})`. `exists_window`, `qmax_antitone`: the window
of a multi-index with jumps.
-/

public section

open Filter

namespace QD.Persist

/-- **`υ/𝖻` for the continuation.** -/
lemma upsilonCont_div_bCont_le {Cd J h hJ R : ℝ} (hCd : 1 ≤ Cd) (hJ1 : 1 ≤ J) (hh : 0 < h) (hJ0 : 0 ≤ hJ)
    (hJle : hJ ≤ h) :
    M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J h hJ) h / M4.bCont J h ≤
      (Real.sqrt |Cd| + 2) * R ^ 2 * J ^ (-(9 / 10 ^ 5 : ℝ)) := by
  have hJ0' : 0 < J := by linarith
  have hd0 : 0 ≤ M3.familyLength Cd M3.baseLengthExp J h hJ :=
    (mul_nonneg (by linarith) hh.le).trans (le_familyLength hh.le)
  have hdle : M3.familyLength Cd M3.baseLengthExp J h hJ ≤ Cd * J ^ M3.baseLengthExp * h :=
    familyLength_le hCd hJ1 (by unfold M3.baseLengthExp; norm_num) hh hJ0 hJle
  set hd := M3.familyLength Cd M3.baseLengthExp J h hJ
  set s := Real.sqrt h with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.2 hh
  have hs : h ^ (-(1 / 2 : ℝ)) = s⁻¹ := by rw [hs_def, Real.sqrt_eq_rpow, Real.rpow_neg hh.le]
  have hsq : h⁻¹ = (s * s)⁻¹ := by rw [hs_def, Real.mul_self_sqrt hh.le]
  have hj0 : 0 < J ^ (1 / 10 ^ 4 : ℝ) := Real.rpow_pos_of_pos hJ0' _
  have hdsq : hd ^ (1 / 2 : ℝ) ≤ Real.sqrt Cd * J ^ (1 / (2 * 10 ^ 8) : ℝ) * s := by
    calc hd ^ (1 / 2 : ℝ) ≤ (Cd * J ^ M3.baseLengthExp * h) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hd0 hdle (by norm_num)
      _ = Real.sqrt Cd * J ^ (1 / (2 * 10 ^ 8) : ℝ) * s := by
          rw [Real.mul_rpow (by positivity) hh.le, Real.mul_rpow (by linarith) (by positivity),
            ← Real.rpow_mul hJ0'.le, hs_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          unfold M3.baseLengthExp
          norm_num
  have hpow : J ^ (1 / (2 * 10 ^ 8) : ℝ) / J ^ (1 / 10 ^ 4 : ℝ) ≤ J ^ (-(9 / 10 ^ 5 : ℝ)) := by
    rw [← Real.rpow_sub hJ0']
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hsqrt : Real.sqrt Cd ≤ Real.sqrt |Cd| + 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  unfold M4.upsilonCont M4.bCont
  rw [hs, hsq]
  calc R ^ 2 * hd ^ (1 / 2 : ℝ) * (s * s)⁻¹ / (J ^ (1 / 10 ^ 4 : ℝ) * s⁻¹) =
        R ^ 2 * hd ^ (1 / 2 : ℝ) / (J ^ (1 / 10 ^ 4 : ℝ) * s) := by
        field_simp
    _ ≤ R ^ 2 * (Real.sqrt Cd * J ^ (1 / (2 * 10 ^ 8) : ℝ) * s) / (J ^ (1 / 10 ^ 4 : ℝ) * s) := by gcongr
    _ = R ^ 2 * Real.sqrt Cd * (J ^ (1 / (2 * 10 ^ 8) : ℝ) / J ^ (1 / 10 ^ 4 : ℝ)) := by
        field_simp
    _ ≤ R ^ 2 * Real.sqrt Cd * J ^ (-(9 / 10 ^ 5 : ℝ)) := by gcongr
    _ ≤ (Real.sqrt |Cd| + 2) * R ^ 2 * J ^ (-(9 / 10 ^ 5 : ℝ)) := by
        have : 0 ≤ R ^ 2 * J ^ (-(9 / 10 ^ 5 : ℝ)) := by positivity
        nlinarith

/-- **`υ/𝖻` with jumps**, with the extra term `L^{-20}` of the bracket of Lemma 8.20. -/
lemma jump_ratio_le {L R Cd : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    M4.upsilonJump L / M4.bJump L + L ^ (-20 : ℤ) ≤ (Real.sqrt |Cd| + 2) * R ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have h1 : M4.upsilonJump L / M4.bJump L ≤ L ^ (-(9 / 10 ^ 5 : ℝ)) := by
    unfold M4.upsilonJump M4.bJump
    rw [← Real.rpow_sub hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : L ^ (-20 : ℤ) ≤ L ^ (-(9 / 10 ^ 5 : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h3 : 2 ≤ (Real.sqrt |Cd| + 2) * R ^ 2 := by
    have : 1 ≤ R ^ 2 := one_le_pow₀ hR
    nlinarith [Real.sqrt_nonneg |Cd|]
  have h4 : 0 ≤ L ^ (-(9 / 10 ^ 5 : ℝ)) := by positivity
  nlinarith

/-- **The budget of part 2**: drift error and variance for large `L`. -/
lemma eventually_block_budget (C Cd : ℝ) : ∀ᶠ L in atTop, ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
    C * M3.lengthR L ν₀ ^ 200 * ((Real.sqrt |Cd| + 2) * M3.lengthR L ν₀ ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ))) *
        (2 * M3.lengthR L ν₀) ≤ 1 / 16 ∧
      ∀ M : ℕ, 1 ≤ M → 2 * (C * (M : ℝ)⁻¹ * M3.lengthR L ν₀ ^ 4 *
        ((Real.sqrt |Cd| + 2) * M3.lengthR L ν₀ ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ)))) * M3.lengthR L ν₀ ≤
          budgetV M L := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_mul_rpow_le (2 * |C| * (Real.sqrt |Cd| + 2)) (a := 203 / 10 ^ 16 - 9 / 10 ^ 5) (b := 0)
      (by norm_num) (ε := 1 / 16) (by norm_num),
    eventually_mul_rpow_le (2 * |C| * (Real.sqrt |Cd| + 2)) (a := 7 / 10 ^ 16 - 9 / 10 ^ 5) (b := -(6 / 10 ^ 5))
      (by norm_num) (ε := 1) (by norm_num)] with L hL2 h1 h2
  intro ν₀ hν0 hν
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  set R := M3.lengthR L ν₀
  have hR0 : 0 ≤ R := by linarith
  have hpowR : ∀ k : ℕ, R ^ k ≤ L ^ ((k : ℝ) / 10 ^ 16) := by
    intro k
    calc R ^ k ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ k := pow_le_pow_left₀ hR0 hR k
      _ = L ^ ((k : ℝ) / 10 ^ 16) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hc : 0 ≤ 2 * |C| * (Real.sqrt |Cd| + 2) := by positivity
  have hp : 0 < L ^ (-(9 / 10 ^ 5 : ℝ)) := by positivity
  refine ⟨?_, fun M hM => ?_⟩
  · have e1 : C * R ^ 200 * ((Real.sqrt |Cd| + 2) * R ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ))) * (2 * R) =
        2 * C * (Real.sqrt |Cd| + 2) * (R ^ 203 * L ^ (-(9 / 10 ^ 5 : ℝ))) := by ring
    have e2 : R ^ 203 * L ^ (-(9 / 10 ^ 5 : ℝ)) ≤ L ^ (203 / 10 ^ 16 - 9 / 10 ^ 5 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
      exact (hpowR 203).trans_eq (by norm_num)
    rw [e1]
    have h0 : 0 ≤ (Real.sqrt |Cd| + 2) * (R ^ 203 * L ^ (-(9 / 10 ^ 5 : ℝ))) := by positivity
    calc 2 * C * (Real.sqrt |Cd| + 2) * (R ^ 203 * L ^ (-(9 / 10 ^ 5 : ℝ)))
        ≤ 2 * |C| * (Real.sqrt |Cd| + 2) * (R ^ 203 * L ^ (-(9 / 10 ^ 5 : ℝ))) := by
          nlinarith [le_abs_self C]
      _ ≤ 2 * |C| * (Real.sqrt |Cd| + 2) * L ^ (203 / 10 ^ 16 - 9 / 10 ^ 5 : ℝ) :=
          mul_le_mul_of_nonneg_left e2 hc
      _ ≤ 1 / 16 * L ^ (0 : ℝ) := h1
      _ = 1 / 16 := by rw [Real.rpow_zero, mul_one]
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have e1 : 2 * (C * (M : ℝ)⁻¹ * R ^ 4 * ((Real.sqrt |Cd| + 2) * R ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ)))) * R =
        (M : ℝ)⁻¹ * (2 * C * (Real.sqrt |Cd| + 2) * (R ^ 7 * L ^ (-(9 / 10 ^ 5 : ℝ)))) := by ring
    have e2 : R ^ 7 * L ^ (-(9 / 10 ^ 5 : ℝ)) ≤ L ^ (7 / 10 ^ 16 - 9 / 10 ^ 5 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
      exact (hpowR 7).trans_eq (by norm_num)
    rw [e1, budgetV]
    gcongr
    have h0 : 0 ≤ (Real.sqrt |Cd| + 2) * (R ^ 7 * L ^ (-(9 / 10 ^ 5 : ℝ))) := by positivity
    calc 2 * C * (Real.sqrt |Cd| + 2) * (R ^ 7 * L ^ (-(9 / 10 ^ 5 : ℝ)))
        ≤ 2 * |C| * (Real.sqrt |Cd| + 2) * (R ^ 7 * L ^ (-(9 / 10 ^ 5 : ℝ))) := by
          nlinarith [le_abs_self C]
      _ ≤ 2 * |C| * (Real.sqrt |Cd| + 2) * L ^ (7 / 10 ^ 16 - 9 / 10 ^ 5 : ℝ) :=
          mul_le_mul_of_nonneg_left e2 hc
      _ ≤ 1 * L ^ (-(6 / 10 ^ 5) : ℝ) := h2
      _ = L ^ (-(6 / 10 ^ 5 : ℝ)) := by rw [one_mul]

/-- `x ≤ exp x`. -/
lemma le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- **The count of part 2**: families × multi-indices × (orientations, sites, net pairs, rotations) × pieces. -/
lemma block_count_le {F B Lc Nc Tc M : ℕ} {R ℓ Qc lg : ℝ} (hM : 1 ≤ M) (hℓ : 1 ≤ ℓ) (hRℓ : R ≤ ℓ)
    (hR2 : R ^ 2 ≤ ℓ) (hlg0 : 0 ≤ lg) (hlg : lg + 1 ≤ ℓ) (hQc : 0 ≤ Qc) (hΛ : (Lc : ℝ) ≤ Real.exp (3 * R))
    (hN : (Nc : ℝ) ≤ Real.exp (400 * M * R ^ 2)) (hT : (Tc : ℝ) ≤ lg) (hB : (B : ℝ) ≤ Qc + lg) :
    ((F * (B + 1) ^ 3 * (2 * Lc * Lc * Nc * Nc * 4) * (Tc + 1) : ℕ) : ℝ) ≤
      Real.exp ((F + 3 * Qc + 813) * M * ℓ) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hF : (F : ℝ) ≤ Real.exp F := le_exp_self _
  have hB1 : ((B : ℝ) + 1) ≤ Real.exp Qc * Real.exp ℓ := by
    have e1 : Qc + 1 ≤ Real.exp Qc := Real.add_one_le_exp Qc
    have e2 : ℓ ≤ Real.exp ℓ := le_exp_self ℓ
    calc (B : ℝ) + 1 ≤ (Qc + 1) * (lg + 1) := by nlinarith
      _ ≤ Real.exp Qc * Real.exp ℓ := mul_le_mul e1 (hlg.trans e2) (by linarith) (Real.exp_pos _).le
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith
  have hT1 : (Tc : ℝ) + 1 ≤ Real.exp ℓ := by linarith [le_exp_self ℓ]
  have hR3 : Real.exp (3 * R) ≤ Real.exp (3 * ℓ) := Real.exp_le_exp.2 (by linarith)
  have hN2 : Real.exp (400 * M * R ^ 2) ≤ Real.exp (400 * M * ℓ) := Real.exp_le_exp.2 (by nlinarith)
  push_cast
  have hL0 : (0 : ℝ) ≤ Lc := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ ((B : ℝ) + 1) ^ 3 := by positivity
  calc (F : ℝ) * ((B : ℝ) + 1) ^ 3 * (2 * Lc * Lc * Nc * Nc * 4) * ((Tc : ℝ) + 1)
      = (F : ℝ) * ((B : ℝ) + 1) ^ 3 * (8 * (Lc * Lc) * (Nc * Nc)) * ((Tc : ℝ) + 1) := by ring
    _ ≤ Real.exp F * (Real.exp Qc * Real.exp ℓ) ^ 3 *
          (Real.exp 3 * (Real.exp (3 * ℓ) * Real.exp (3 * ℓ)) * (Real.exp (400 * M * ℓ) * Real.exp (400 * M * ℓ))) *
          Real.exp ℓ := by
        gcongr
        · exact hΛ.trans hR3
        · exact hΛ.trans hR3
        · exact hN.trans hN2
        · exact hN.trans hN2
    _ = Real.exp (F + 3 * Qc + 3 + 10 * ℓ + 800 * M * ℓ) := by
        simp only [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp ((F + 3 * Qc + 813) * M * ℓ) := by
        apply Real.exp_le_exp.2
        have hMℓ : 1 ≤ (M : ℝ) * ℓ := by nlinarith
        have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
        nlinarith

/-- **The window** of a property that only gets lost with time. -/
lemma exists_window {Q : NNReal → Prop} (hQ : ∀ s t, s ≤ t → Q t → Q s) (sFin : NNReal) :
    ∃ w ≤ sFin, (∀ t, t < w → Q t) ∧ ∀ t, t ≤ sFin → Q t → t ≤ w := by
  classical
  let S := {t | t ≤ sFin ∧ Q t}
  have hbdd : BddAbove S := ⟨sFin, fun t ht => ht.1⟩
  refine ⟨sSup S, csSup_le' fun t ht => ht.1, fun t ht => ?_, fun t ht hQt => le_csSup hbdd ⟨ht, hQt⟩⟩
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty] at ht
    exact absurd ht (not_lt_zero)
  · obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup h ht
    exact hQ t t' htt'.le ht'.2

/-- The largest order with jumps does not increase. -/
lemma qmax_antitone {T : Finset NNReal} {qmax : NNReal → ℕ} {qmaxIn : ℕ}
    (hq : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) {s t : NNReal} (hst : s ≤ t) :
    qmax t ≤ qmax s := by
  rw [hq, hq]
  refine Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) _
  intro v hv
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.trans hst⟩

end QD.Persist
