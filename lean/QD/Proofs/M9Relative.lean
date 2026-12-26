module

public import QD.Proofs.M9Relative.Average
public import QD.Proofs.M9Relative.Geometry
public import QD.Proofs.M9Relative.Mean
public import QD.Statements.M9.M9Relative
public import QD.Statements.M2.M2Entries
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M2.M2Range
public import QD.Statements.M1.M1NormsClaim
public import QD.Statements.M1.EnergyFormClaim
public import QD.Lib.EnergyForm
public import QD.Lib.RelNorm
public import QD.Lib.SiteFacts

/-!
# Lemma 14.13: a relative estimate for the change of a form

Proof of `QD.M9Relative.Stmt`, proof of Lemma 14.13. The martingale differences are in `M9Relative/Average`, the
enlarged boxes in `M9Relative/Geometry`, the finite range part of the mean in `M9Relative/Mean`. The inputs used are
Corollary 6.11, Lemma 6.12 and `M1NormsClaim`; the energy floor of `Φ` comes from the library.
-/

@[expose] public section

open MeasureTheory QD.Lib.CoordLaw
open scoped Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M9Relative

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `Φ = ℰ_τ` with `τ = J^{-2}` has the energy floor at `r = J` (§14.9). -/
lemma floor_walk {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J : ℝ} (hJ : 0 < J) :
    IsEnergyFloor (walkMatrix c Λ) (energyForm (walkMatrix c Λ) (tauOf J) 0) J (1 / 2) := by
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ _
  have hsymm : (walkMatrix c Λ).IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  have hJτ : J ≤ tauOf J ^ (-(1 / 2 : ℝ)) := by
    refine le_of_eq ?_
    unfold tauOf
    rw [← Real.rpow_mul hJ.le]
    norm_num
  obtain ⟨-, hE⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 (show 0 < 0 + tauOf J by linarith only [hτ])
  have h := QD.Lib.EnergyForm.isEnergyFloor_cfc hsymm hL hτ le_rfl hJ hJτ
  rwa [← hE] at h

/-- The estimate of `∑_Ω Y_Ω` by Corollary 6.11 (proof of Lemma 14.13). -/
lemma sum_bound (hEnt : QD.M2Entries.Stmt) {cstar : ℝ} (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12) :
    ∃ Cent : ℝ, 0 < Cent ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ J : ℝ, 1 ≤ J →
      ∀ (K m : ℕ) (Z : Fin K → Matrix Λ Λ ℂ) (U : Fin K → Finset (Fin 3 → ℤ)) (o : Fin K → Λ) (n₁ s η : ℝ),
        (∀ k, HasZeroSums (Z k)) → (∀ k, (o k).1 ∈ U k) → (∀ k, IsBoxWithSidesAtMost n₁ (U k)) →
        HasOverlapAtMost m U → J ≤ n₁ → 0 ≤ s → 0 ≤ η → (∀ k, ‖Z k‖ ≤ s) →
        (∀ k (x y : Λ), ¬ (x.1 ∈ U k ∧ y.1 ∈ U k) → ‖Z k x y‖ ≤ η) →
        relNorm (energyForm (walkMatrix c Λ) (tauOf J) 0) (∑ k, Z k) ≤
          ENNReal.ofReal (Cent * m * (n₁ / J) ^ 2 * (s + K * ((n : ℝ) ^ 6 * η)) +
            Cent * (1 + tauOf J * n ^ 2) * (K * ((n : ℝ) ^ 6 * η))) := by
  obtain ⟨Cent, hCent, h⟩ := hEnt cstar (1 / 2) hc hc' (by norm_num)
  refine ⟨Cent, hCent, fun n Λ hΛ c hcs hdeg J hJ K m Z U o n₁ s η hz ho hbox hov hJn hs hη hs' hent => ?_⟩
  have hJ0 : 0 < J := by linarith only [hJ]
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have h1 := h n Λ hΛ c hcs hdeg (tauOf J) 0 J hτ0 hτ1 le_rfl hJ0
    (floor_walk (fun x j => hc.le.trans (hcs x j)) hdeg hJ0) (Fin K) Z hz U U o n₁ n₁ m m
    (fun k => ⟨subset_rfl, ho k⟩) (fun k => ⟨hbox k, hbox k⟩) hov hov hJn le_rfl
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hβ1 : (⨆ k : Fin K, ∑ p : Λ × Λ with (p.1.1 ∈ U k ∧ p.2.1 ∈ U k) ∧ ¬(p.1.1 ∈ U k ∧ p.2.1 ∈ U k),
      ‖Z k p.1 p.2‖) = 0 := by
    have e : ∀ k : Fin K, (∑ p : Λ × Λ with (p.1.1 ∈ U k ∧ p.2.1 ∈ U k) ∧ ¬(p.1.1 ∈ U k ∧ p.2.1 ∈ U k),
        ‖Z k p.1 p.2‖) = 0 := fun k => by
      rw [Finset.filter_eq_empty_iff.2 fun p _ h => h.2 h.1, Finset.sum_empty]
    simp only [e, Real.iSup_const_zero]
  have hsup : (⨆ k, matOpNorm (Z k)) ≤ s :=
    Real.iSup_le (fun k => (Matrix.cstar_norm_def (Z k)).symm.trans_le (hs' k)) hs
  set β := ∑ k : Fin K, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U k ∧ p.2.1 ∈ U k), ‖Z k p.1 p.2‖ with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hβ2 : β ≤ K * ((n : ℝ) ^ 6 * η) := by
    have hk : ∀ k : Fin K, (∑ p : Λ × Λ with ¬(p.1.1 ∈ U k ∧ p.2.1 ∈ U k), ‖Z k p.1 p.2‖) ≤ (n : ℝ) ^ 6 * η := by
      intro k
      refine (Finset.sum_le_card_nsmul _ _ η fun p hp => hent k _ _ (Finset.mem_filter.1 hp).2).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hη
      refine (Nat.cast_le.2 (Finset.card_le_univ _)).trans_eq ?_
      rw [Fintype.card_prod, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
      push_cast
      ring
    refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hβ1]
  simp only [add_zero, mul_zero]
  have hτn : 0 ≤ 1 + tauOf J * n ^ 2 := by positivity
  gcongr

/-- The bound for the mean: remove the entries outside the range and use Lemma 6.12 and (5.31)
(proof of Lemma 14.13). -/
lemma mean_bound (hRange : QD.M2Range.Stmt) (hNorms : QD.M1NormsClaim.Stmt) {cstar : ℝ} (hc : 0 < cstar)
    (hc' : cstar ≤ 1 / 12) :
    ∃ Crg Cnm : ℝ, 0 < Crg ∧ 0 < Cnm ∧ ∀ (n : ℕ), 0 < n → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ J : ℝ, 1 ≤ J →
      ∀ (E : Matrix Λ Λ ℂ) (R η μ : ℝ), HasZeroSums E → Eᵀ = E → J ≤ R → 0 ≤ η → ‖E‖ ≤ μ →
        (∀ x y : Λ, R < supDist x.1 y.1 → ‖E x y‖ ≤ η) →
        relNorm (energyForm (walkMatrix c Λ) (tauOf J) 0) E ≤
          ENNReal.ofReal (Crg * (R / J) ^ 2 * (μ + 2 * (n : ℝ) ^ 3 * η)) +
            ENNReal.ofReal ((1 + Cnm * tauOf J * n ^ 2) * (2 * (n : ℝ) ^ 3 * η)) := by
  obtain ⟨Crg, hCrg, hrg⟩ := hRange cstar (1 / 2) hc hc' (by norm_num)
  obtain ⟨Cnm, hCnm, hnm⟩ := hNorms cstar hc hc'
  refine ⟨Crg, Cnm, hCrg, hCnm, fun n hn Λ hΛ c hcs hdeg J hJ E R η μ hz hsym hJR hη hμ hfar => ?_⟩
  have hJ0 : 0 < J := by linarith only [hJ]
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  obtain ⟨Z, hrange, hZsym, hZz, hDz, hD⟩ := exists_range_part E hz hsym (hJ0.le.trans hJR) hη hfar
  have hcard : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ, Nat.cast_pow]
  rw [hcard] at hD
  have hZn : ‖Z‖ ≤ μ + 2 * (n : ℝ) ^ 3 * η := by
    have h1 : Z = E - (E - Z) := by abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add hμ hD)
  have h1 : relNorm (energyForm (walkMatrix c Λ) (tauOf J) 0) Z ≤
      ENNReal.ofReal (Crg * (R / J) ^ 2 * (μ + 2 * (n : ℝ) ^ 3 * η)) := by
    have h := (hrg n Λ hΛ c hcs hdeg _ J hJ0 (floor_walk (fun x j => hc.le.trans (hcs x j)) hdeg hJ0) R Z hJR
      hrange hZz.2).2 hZsym
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact (Matrix.cstar_norm_def Z).symm.trans_le hZn
  have h2 : relNorm (energyForm (walkMatrix c Λ) (tauOf J) 0) (E - Z) ≤
      ENNReal.ofReal ((1 + Cnm * tauOf J * n ^ 2) * (2 * (n : ℝ) ^ 3 * η)) := by
    obtain ⟨a, ha⟩ := hΛ
    have hle : (fun i => a i + 1) ≤ fun i => a i + (n : ℤ) := fun i => by
      change a i + 1 ≤ a i + (n : ℤ)
      omega
    have hside : ∀ i, boxSide (fun i => a i + 1) (fun i => a i + (n : ℤ)) i ≤ n := fun i => by
      unfold boxSide
      dsimp only
      omega
    have h := ((hnm Λ _ _ n hle ha hside c hcs hdeg 0 (tauOf J) (tauOf J) le_rfl hτ0.le le_rfl
      (by linarith only [hτ0])).2.2.1 (E - Z) hDz).1
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact (Matrix.cstar_norm_def (E - Z)).symm.trans_le hD
  have e : E = Z + (E - Z) := by abel
  conv_lhs => rw [e]
  exact (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans (add_le_add h1 h2)

/-- The error terms of the first estimate are at most `n^{-10}`. -/
lemma first_numeric {N e G μ a Cent κ τ : ℝ} {K : ℕ} (he0 : 0 ≤ e) (hN : 1 ≤ N) (heN : e * N = 1)
    (hG : G ≤ N) (ha : 0 ≤ a) (hCent : 0 ≤ Cent) (hτ : τ ≤ 1)
    (hK : (K : ℝ) ≤ N ^ 3) (hbig : a + 2 * Cent ≤ N) (hκ0 : 0 ≤ κ) (hκ : κ ≤ e ^ 99) :
    a * G * (2 * μ + K * (N ^ 6 * κ)) + Cent * (1 + τ * N ^ 2) * (K * (N ^ 6 * κ)) ≤
      2 * a * G * μ + e ^ 10 := by
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hpow : ∀ k j : ℕ, N ^ k * e ^ (k + j) = e ^ j := fun k j => by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm N, heN, one_pow, one_mul]
  have he1 : e ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hN he0
    rwa [mul_one, heN] at h
  set β := (K : ℝ) * (N ^ 6 * κ) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ e ^ 90 := by
    refine (mul_le_mul hK (mul_le_mul_of_nonneg_left hκ (pow_nonneg hN0 6)) (by positivity)
      (pow_nonneg hN0 3)).trans_eq ?_
    rw [← mul_assoc, ← pow_add]
    exact hpow 9 90
  have h1 : a * G * β ≤ a * N ^ 2 * β := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG.trans ?_) ha) hβ0
    exact le_self_pow₀ hN two_ne_zero
  have h2 : Cent * (1 + τ * N ^ 2) * β ≤ 2 * Cent * N ^ 2 * β := by
    have h3 : 1 + τ * N ^ 2 ≤ 2 * N ^ 2 := by
      have := mul_le_mul_of_nonneg_right hτ (sq_nonneg N)
      have := one_le_pow₀ (n := 2) hN
      linarith
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 hCent).trans_eq ?_) hβ0
    ring
  have h4 : (a + 2 * Cent) * (N ^ 2 * β) ≤ e ^ 10 := by
    refine (mul_le_mul hbig (mul_le_mul_of_nonneg_left hβ1 (sq_nonneg N)) (by positivity) hN0).trans ?_
    rw [← mul_assoc, ← pow_succ']
    refine (hpow 3 87).trans_le (pow_le_pow_of_le_one he0 he1 (by norm_num))
  linarith only [h1, h2, h4]

/-- The error terms of the mean are at most `n^{-10}`. -/
lemma second_numeric {N e G μ Crg Cnm τ : ℝ} (he0 : 0 ≤ e) (hN : 1 ≤ N) (heN : e * N = 1) (hG : G ≤ N)
    (hCrg : 0 ≤ Crg) (hCnm : 0 ≤ Cnm) (hτ : τ ≤ 1) (hbig : 2 * Crg + 2 * (1 + Cnm) ≤ N) :
    Crg * G * (μ + 2 * N ^ 3 * e ^ 100) + (1 + Cnm * τ * N ^ 2) * (2 * N ^ 3 * e ^ 100) ≤
      Crg * G * μ + e ^ 10 := by
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hpow : ∀ k j : ℕ, N ^ k * e ^ (k + j) = e ^ j := fun k j => by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm N, heN, one_pow, one_mul]
  have he1 : e ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hN he0
    rwa [mul_one, heN] at h
  set β := N ^ 3 * e ^ 100 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h1 : Crg * G * (2 * β) ≤ 2 * Crg * (N ^ 2 * β) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hG.trans (le_self_pow₀ hN two_ne_zero)) hβ0) (show 0 ≤ 2 * Crg by linarith only [hCrg])
    linarith only [h]
  have h2 : (1 + Cnm * τ * N ^ 2) * (2 * β) ≤ 2 * (1 + Cnm) * (N ^ 2 * β) := by
    have h3 : 1 + Cnm * τ * N ^ 2 ≤ (1 + Cnm) * N ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCnm hτ) (sq_nonneg N)
      have := one_le_pow₀ (n := 2) hN
      linarith
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    ring
  have h4 : (2 * Crg + 2 * (1 + Cnm)) * (N ^ 2 * β) ≤ e ^ 10 := by
    refine (mul_le_mul_of_nonneg_right hbig (by positivity)).trans ?_
    have h5 : N * (N ^ 2 * β) = N ^ 6 * e ^ 100 := by
      rw [hβ]
      ring
    rw [h5]
    exact (hpow 6 94).trans_le (pow_le_pow_of_le_one he0 he1 (by norm_num))
  have h6 : 2 * N ^ 3 * e ^ 100 = 2 * β := by
    rw [hβ]
    ring
  rw [h6]
  linarith only [h1, h2, h4]

/-- The union bound over the boxes is at most `n^{-D_out}` (proof of Lemma 14.13). -/
lemma prob_numeric {N L Dout c D' : ℝ} {K : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hLN : L ≤ N) (hK : (K : ℝ) ≤ N ^ 3)
    (hD : Dout + c + 104 ≤ D') :
    (K : ℝ≥0∞) * (ENNReal.ofReal (L * N ^ (c - D')) / ENNReal.ofReal (N⁻¹ ^ 100)) ≤ ENNReal.ofReal (N ^ (-Dout)) := by
  have hN0 : 0 < N := by linarith only [hN]
  rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_natCast K,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_pow, div_inv_eq_mul]
  have h0 : 0 ≤ N ^ (c - D') := Real.rpow_nonneg hN0.le _
  calc (K : ℝ) * (L * N ^ (c - D') * N ^ 100) ≤ N ^ 3 * (N * N ^ (c - D') * N ^ 100) := by gcongr
    _ = N ^ (c - D') * N ^ (104 : ℕ) := by ring
    _ = N ^ (c - D' + 104) := by
        rw [Real.rpow_add hN0, ← Real.rpow_natCast N 104, Nat.cast_ofNat]
    _ ≤ N ^ (-Dout) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hD])

/-- **Lemma 14.13**. -/
theorem proof : QD.M2Entries.Stmt → QD.M2Boxes.Stmt → QD.M2Range.Stmt → QD.M1NormsClaim.Stmt →
    QD.EnergyFormClaim.Stmt → QD.M9Relative.Stmt := by
  intro hEnt _ hRange hNorms _ a b _ _ _ cstar hc hc'
  refine ⟨0, 0, fun _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp _ _ _ _ _ _ _ _ _ _ _ Cμ Ccmp Cl c₁₀₀ hCcmp => ?_⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hγ0, hγ⟩ := hp
  have hγ1 : p.γ₄ ≤ 1 / 2 := by
    refine (lt_of_lt_of_le hγ (min_le_right _ _)).le.trans ?_
    norm_num
  obtain ⟨Cent, hCent, hsum⟩ := sum_bound hEnt hc hc'
  obtain ⟨Crg, Cnm, hCrg, hCnm, hmean⟩ := mean_bound hRange hNorms hc hc'
  set m : ℕ := ⌈(Ccmp * (2 * Ccmp + 3)) ^ 3⌉₊ with hm
  set α : ℝ := Cent * m * (Ccmp + 3) ^ 2 with hα
  have hα0 : 0 ≤ α := by positivity
  set J₀ : ℝ := 1 + |Cl| + 2 * |Cμ| + α + 2 * Cent + 2 * Crg + 2 * (1 + Cnm) with hJ₀
  refine ⟨2 * α + Crg, J₀, fun Dout => ⟨Dout + c₁₀₀ + 104, fun D' hD' Jm hJm n M hn _ _ c hcs hdeg Ω mΩ P _ ℱ W
    hW Λ hΛ Pgrp hgrp => ?_⟩⟩
  intro S τ Φ w Y μ hμ0 hμC hYm hY hbad EY Good1
  have hCl := abs_nonneg Cl
  have hCμ := abs_nonneg Cμ
  have hJ1 : 1 ≤ Jm := by linarith only [hJm, hJ₀, hCl, hCμ, hα0, hCent, hCrg, hCnm]
  have hJ0 : 0 < Jm := by linarith only [hJ1]
  set N : ℝ := (n : ℝ) with hNdef
  have hJN : Jm ≤ N := (Real.self_le_rpow_of_one_le hJ1 (by norm_num)).trans hn
  have hN1 : 1 ≤ N := hJ1.trans hJN
  have hN0 : 0 < N := by linarith only [hN1]
  have hn0 : 0 < n := Nat.cast_pos.1 hN0
  have hbig : J₀ ≤ N := hJm.trans hJN
  set e : ℝ := N⁻¹ with hedef
  have he0 : 0 ≤ e := by positivity
  have heN : e * N = 1 := inv_mul_cancel₀ hN0.ne'
  have hrpow : ∀ k : ℕ, N ^ (-(k : ℝ)) = e ^ k := fun k => by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, inv_pow]
  have h100 : N ^ (-100 : ℝ) = e ^ 100 := by exact_mod_cast hrpow 100
  have h10 : N ^ (-10 : ℝ) = e ^ 10 := by exact_mod_cast hrpow 10
  -- the law of the coordinates
  set t : ℝ≥0 := (timeOf Jm).toNNReal with ht
  obtain ⟨hwm, hwlaw⟩ : Measurable w ∧ P.map w = coordLaw Λ M t := map_coords hW t
  set ν := coordLaw Λ M t with hν
  have hB : Bdd Y μ :=
    ⟨hYm, fun v => ⟨(hY v).1, by rw [← Matrix.mulVec_transpose]; exact (hY v).2.1⟩,
      fun v => (Matrix.cstar_norm_def (Y v)).trans_le (hY v).2.2⟩
  have hYi : Integrable Y ν := integrable_replace hB measurable_id
  have hEY : EY = ∫ v, Y v ∂ν := by
    ext x y
    rw [integral_entry hYi, ← hwlaw]
    exact (integral_map hwm.aemeasurable (hYm x y).aestronglyMeasurable).symm
  -- the boxes
  set K := Pgrp.parts.card with hKdef
  set box' : Fin K → Finset (Fin 3 → ℤ) := fun k => (Pgrp.parts.equivFin.symm k).1 with hbox'
  have hmem : ∀ k, box' k ∈ Pgrp.parts := fun k => (Pgrp.parts.equivFin.symm k).2
  have hinj : Function.Injective box' := Subtype.val_injective.comp Pgrp.parts.equivFin.symm.injective
  have hcover : ∀ x ∈ Λ, ∃ k, x ∈ box' k := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Pgrp.exists_mem hx
    exact ⟨Pgrp.parts.equivFin ⟨Q, hQ⟩, by simpa only [hbox', Equiv.symm_apply_apply] using hxQ⟩
  have hK : (K : ℝ) ≤ N ^ 3 := by
    have h := Pgrp.card_parts_le_card
    rw [← Fintype.card_coe Λ, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ] at h
    change (Pgrp.parts.card : ℝ) ≤ (n : ℝ) ^ 3
    exact_mod_cast h
  set A : ℝ := Jm ^ (1 + p.γ₄) with hAdef
  set r : ℝ := Jm ^ (1 + p.γ₄ / 2) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hJ0.le _
  have hrA : r ≤ A := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith only [hγ0])
  have hJA : Jm ≤ A := Real.self_le_rpow_of_one_le hJ1 (by linarith only [hγ0])
  have hA1 : 1 ≤ A := hJ1.trans hJA
  have hCc0 : 0 < Ccmp := by linarith only [hCcmp]
  set U : Fin K → Finset (Fin 3 → ℤ) := fun k => enlargeSites Λ (box' k) r with hU
  have hne : ∀ k, ∃ o : Λ, o.1 ∈ U k := by
    intro k
    obtain ⟨x, hx⟩ := Pgrp.nonempty_of_mem_parts (hmem k)
    have hxΛ : x ∈ Λ := Pgrp.le (hmem k) hx
    refine ⟨⟨x, hxΛ⟩, Finset.mem_filter.2 ⟨hxΛ, x, hx, ?_⟩⟩
    rwa [QD.Lib.Walk.supDist_self, Nat.cast_zero]
  choose o ho using hne
  set n₁ : ℝ := (Ccmp + 3) * A with hn₁
  have hUbox : ∀ k, IsBoxWithSidesAtMost n₁ (U k) := fun k =>
    isBoxWithSidesAtMost_enlarge hΛ (hgrp _ (hmem k)).1 (Pgrp.le (hmem k)) (hgrp _ (hmem k)).2.1 hr0
      (by rw [hn₁]; linarith only [hrA, hA1])
  have hov : HasOverlapAtMost m U := by
    refine overlap_enlarge_le Pgrp (d := Ccmp * A) (V := (A / Ccmp) ^ 3) (by positivity) hr0 (by positivity)
      (fun Q hQ => (hgrp Q hQ).2.1) (fun Q hQ => (hgrp Q hQ).2.2) ?_ box' hmem hinj
    have h1 : 2 * (Ccmp * A + r) + 1 ≤ (2 * Ccmp + 3) * A := by linarith only [hrA, hA1]
    refine (pow_le_pow_left₀ (by positivity) h1 3).trans ?_
    have h2 : ((2 * Ccmp + 3) * A) ^ 3 = (Ccmp * (2 * Ccmp + 3)) ^ 3 * (A / Ccmp) ^ 3 := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hJn₁ : Jm ≤ n₁ := hJA.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hCcmp]))
  set G : ℝ := Jm ^ (2 * p.γ₄) with hGdef
  have hG0 : 0 ≤ G := Real.rpow_nonneg hJ0.le _
  have hGN : G ≤ N := by
    refine le_trans ?_ hJN
    exact (Real.rpow_le_rpow_of_exponent_le hJ1 (show 2 * p.γ₄ ≤ 1 by linarith only [hγ1])).trans_eq
      (Real.rpow_one _)
  have hAJ : A / Jm = Jm ^ p.γ₄ := by
    rw [hAdef, Real.rpow_add hJ0, Real.rpow_one, mul_div_cancel_left₀ _ hJ0.ne']
  have hsq : (A / Jm) ^ 2 = G := by
    rw [hAJ, hGdef, mul_comm 2, Real.rpow_mul hJ0.le, Real.rpow_two]
  have hn₁sq : (n₁ / Jm) ^ 2 = (Ccmp + 3) ^ 2 * G := by
    rw [hn₁, mul_div_assoc, mul_pow, hsq]
  -- the localization of the changes
  set ε : ℝ := |Cl| * e ^ 100 with hε
  have hbadk : ∀ k, (ν.prod ν) (badSet Y (box' k) (U k) ε) ≤ ENNReal.ofReal (|Cl| * N ^ (c₁₀₀ - D')) := by
    intro k
    have hsub : badSet Y (box' k) (U k) ε ⊆ badSet Y (box' k) (U k) (Cl * N ^ (-100 : ℝ)) := by
      intro z hz hl
      refine hz (le_trans hl ?_)
      rw [h100]
      exact mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg he0 _)
    refine (measure_mono hsub).trans ?_
    have hmap : (P.prod P).map (Prod.map w w) = ν.prod ν := by
      rw [← Measure.map_prod_map P P hwm hwm, hwlaw]
    rw [← hmap, Measure.map_apply (hwm.prodMap hwm) (measurableSet_badSet hB _ _ _)]
    refine (measure_mono fun ωω h => ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact fun hall => h (hall _ (hmem k))
    exact mul_le_mul_of_nonneg_right (le_abs_self Cl) (Real.rpow_nonneg hN0.le _)
  obtain ⟨F, hF, hZ⟩ := exists_differences hB box' U hcover (ε := ε) (θ := e ^ 100) (by positivity)
    (by positivity) hbadk
  have hPF : P (w ⁻¹' F) ≤ ENNReal.ofReal (N ^ (-Dout)) := by
    refine (Measure.le_map_apply hwm.aemeasurable F).trans ?_
    rw [hwlaw]
    refine hF.trans (prob_numeric hN1 hCl ?_ hK hD')
    linarith only [hbig, hJ₀, hCμ, hα0, hCent, hCrg, hCnm]
  -- the fluctuation
  have hfluct : ∀ v ∉ F, relNorm Φ (Y v - EY) ≤ ENNReal.ofReal (2 * α * G * μ + e ^ 10) := by
    intro v hv
    obtain ⟨Z, hZsum, hZz, hZn, hZent⟩ := hZ v hv
    have hμ' : μ ≤ |Cμ| := hμC.trans (le_abs_self _)
    have hκ : ε + 2 * μ * e ^ 100 ≤ e ^ 99 := by
      have h1 : (|Cl| + 2 * μ) * e ≤ 1 := by
        have h2 : |Cl| + 2 * μ ≤ N := by linarith only [hbig, hJ₀, hμ', hα0, hCent, hCrg, hCnm]
        have h3 := mul_le_mul_of_nonneg_right h2 he0
        rwa [mul_comm N, heN] at h3
      have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg he0 99)
      rw [one_mul] at h4
      refine le_trans (le_of_eq ?_) h4
      rw [hε]
      ring
    have h := hsum n Λ hΛ c hcs hdeg Jm hJ1 K m Z U o n₁ (2 * μ) (ε + 2 * μ * e ^ 100) hZz ho hUbox hov hJn₁
      (by positivity) (by positivity) hZn hZent
    rw [hZsum, ← hEY] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : Cent * m * (n₁ / Jm) ^ 2 = α * G := by
      rw [hn₁sq, hα]
      ring
    rw [e1]
    refine first_numeric he0 hN1 heN hGN hα0 hCent.le
      (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)) hK ?_ (by positivity) hκ
    linarith only [hbig, hJ₀, hCl, hCμ, hCrg, hCnm]
  have hgood : ∀ ω, ω ∉ w ⁻¹' F → Good1 ω := by
    intro ω hω
    refine (hfluct (w ω) hω).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [h10]
    have h := mul_nonneg hCrg.le (mul_nonneg hG0 hμ0)
    linarith only [h]
  refine ⟨(measure_mono fun ω h => ?_).trans hPF, fun hsym hfar => (measure_mono fun ω h => ?_).trans hPF⟩
  · by_contra hω
    exact h (hgood ω hω)
  -- the mean
  by_contra hω
  refine h ⟨hgood ω hω, ?_⟩
  have hEYz : HasZeroSums EY := hEY ▸ hasZeroSums_integral hYi hB.zero
  have hEYn : ‖EY‖ ≤ μ := by
    rw [hEY]
    refine (norm_integral_le_of_norm_le_const (C := μ) (Filter.Eventually.of_forall hB.norm)).trans ?_
    simp
  have h1 := hmean n hn0 Λ hΛ c hcs hdeg Jm hJ1 EY A (e ^ 100) μ hEYz hsym hJA (pow_nonneg he0 _) hEYn
    (fun x y hxy => h100 ▸ hfar x y hxy)
  rw [hsq] at h1
  have h2 : relNorm Φ EY ≤ ENNReal.ofReal (Crg * G * μ + e ^ 10) := by
    refine h1.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by
      have : 0 ≤ tauOf Jm := Real.rpow_nonneg hJ0.le _
      positivity)]
    refine ENNReal.ofReal_le_ofReal (second_numeric he0 hN1 heN hGN hCrg.le hCnm.le
      (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)) ?_)
    linarith only [hbig, hJ₀, hCl, hCμ, hα0, hCent]
  have e2 : Y (w ω) = (Y (w ω) - EY) + EY := by abel
  rw [e2]
  refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ((add_le_add (hfluct (w ω) hω) h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), h10]
  congr 1
  ring

end QD.M9Relative
