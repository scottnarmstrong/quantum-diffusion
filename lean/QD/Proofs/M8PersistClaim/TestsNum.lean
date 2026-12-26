module

public import QD.Proofs.M8PersistClaim.Dist
public import QD.Lib.M8Shared
public import QD.Lib.M8Path
public import QD.Lib.PersistShared
public import QD.Defs.M4.Setting
public import QD.Defs.M4.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The numerics of Proposition 8.11 for the comparison (§13.5, §13.3)

Proposition 8.11 is applied with `L = ℓ_in`, `s_in = s₀`, the corrections `T` in `(s₀, s_fin]` and
`q_max^{in} = q_* + 3|T|`.
`qmaxP` is the top order of `JumpSystem`; at a time `t ≥ s₀` it is `q_* + 3·#{corrections after t}` (`qmaxP_eq_qMax`),
the top order of the right side of `t`. (P2): `|T|` and `q_max^{in} - q_*` are `≤ C log ℓ_in` by the count of corrections,
and `∫_{s₀}^{s_fin} h² ≤ log(ℓ²) ≤ C_vol log ℓ_in` (`dampingTime_le`). For large `ℓ_in`: `|T| · 32 ℓ_in^{-999} ≤ 1/8` and
`(j_fin + 1) e^{-ℓ_in^{4·10⁻⁵}} ≤ ε` (`eventually_numerics`).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace QD.M8PersistClaim

/-- The top order of `JumpSystem`: `q_max^{in} - 3·#{u ∈ T : u ≤ t}` with `q_max^{in} = q_* + 3|T|`. -/
noncomputable def qmaxP (qstar : ℕ) (T : Finset ℝ≥0) (t : ℝ≥0) : ℕ :=
  (qstar + 3 * T.card) - 3 * (T.filter fun u => u ≤ t).card

lemma qmaxP_eq (qstar : ℕ) (T : Finset ℝ≥0) (t : ℝ≥0) :
    qmaxP qstar T t = qstar + 3 * (T.filter fun u => t < u).card := by
  have h := Finset.card_filter_add_card_filter_not (s := T) (fun u => u ≤ t)
  have e : (T.filter fun u => ¬ u ≤ t) = T.filter fun u => t < u := by
    simp only [not_le]
  rw [e] at h
  unfold qmaxP
  omega

/-- The corrections after a time `t ≥ s₀` in `T` are those after `t`. -/
lemma image_filter_lt {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) {t : ℝ≥0} (ht : s₀ ≤ t) :
    ((↑) : ℝ≥0 → ℝ) '' ↑(T.filter fun u => t < u) = {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ (t : ℝ) < s'} := by
  ext s'
  simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu, htu⟩, rfl⟩
    exact ⟨((hT u).1 hu).1, htu⟩
  · rintro ⟨hc, hts⟩
    have h0 : 0 ≤ s' := t.2.trans hts.le
    refine ⟨s'.toNNReal, ⟨(hT _).2 ⟨by rwa [Real.coe_toNNReal _ h0], ?_⟩, ?_⟩, Real.coe_toNNReal _ h0⟩
    · rw [Real.coe_toNNReal _ h0]; linarith
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact hts

lemma card_filter_lt {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) {t : ℝ≥0} (ht : s₀ ≤ t) :
    (T.filter fun u => t < u).card = M8.correctionsAfter ℓ ℓin t := by
  rw [M8.correctionsAfter, ← image_filter_lt hT ht, Set.ncard_image_of_injective _ NNReal.coe_injective,
    Set.ncard_coe_finset]

/-- At a time `t ≥ s₀` the top order is that of the right side of `t`. -/
lemma qmaxP_eq_qMax {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) (qstar : ℕ) {t : ℝ≥0} (ht : s₀ ≤ t) :
    qmaxP qstar T t = M8.qMax qstar (M8.correctionsAfter ℓ ℓin t) := by
  rw [qmaxP_eq, card_filter_lt hT ht, M8.qMax]

/-- `|T|` is the number of corrections after `s₀`. -/
lemma card_eq_correctionsAfter {ℓ ℓin s₀ : ℝ} (hs₀ : 0 ≤ s₀) {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) :
    T.card = M8.correctionsAfter ℓ ℓin s₀ := by
  have e : (T.filter fun u => s₀.toNNReal < u) = T := Finset.filter_true_of_mem fun u hu => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs₀]; exact ((hT u).1 hu).2
  have := card_filter_lt hT (t := s₀.toNNReal) (by rw [Real.coe_toNNReal _ hs₀])
  rwa [e, Real.coe_toNNReal _ hs₀] at this

lemma correctionsAfter_le_from {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (s : ℝ) :
    M8.correctionsAfter ℓ ℓin s ≤ M8.correctionsFrom ℓ ℓin s :=
  Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.le⟩)
    ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).subset fun _ h => h.1)

/-- The number of corrections in `(s₀, s_fin]` is logarithmic. -/
lemma card_le_log {ℓ ℓin Cvol s₀ : ℝ} (hL : 1 ≤ ℓin) (hC : 0 ≤ Cvol) (hℓ : ℓ ≤ ℓin ^ Cvol) (hs₀ : 0 ≤ s₀)
    {T : Finset ℝ≥0} (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) :
    (T.card : ℝ) ≤ 2 * Cvol * Real.log ℓin + 3 := by
  rw [card_eq_correctionsAfter hs₀ hT]
  exact (Nat.cast_le.2 (correctionsAfter_le_from hL s₀)).trans (QD.Lib.M8Shared.correctionsFrom_le hL hC hℓ)

/-- `∫_{s₀}^{s_fin} h² ≤ log(ℓ²) ≤ C_vol log ℓ_in`. -/
lemma dampingTime_le {ℓ ℓin Cvol η : ℝ} (hL : 1 ≤ ℓin) (hℓ : ℓin ≤ ℓ) (hℓC : ℓ ^ 2 ≤ ℓin ^ Cvol) (hη : 0 ≤ η) :
    M3.dampingTime (fun t => heightLength (1 - t) η) (M8.startTime ℓin) (M8.finTime ℓ) ≤ Cvol * Real.log ℓin := by
  have hL0 : 0 < ℓin := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hb : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hab : ℓ ^ (-2 : ℝ) ≤ ℓin ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hL0 hℓ (by norm_num)
  have hb1 : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hst : M8.startTime ℓin ≤ M8.finTime ℓ := by rw [M8.startTime, M8.finTime]; linarith
  have hpos : ∀ t ∈ Set.Icc (M8.startTime ℓin) (M8.finTime ℓ), 0 < 1 - t := fun t ht => by
    have := ht.2; rw [M8.finTime] at this; linarith
  have hcf : ContinuousOn (fun t : ℝ => heightLength (1 - t) η ^ 2) (Set.Icc (M8.startTime ℓin) (M8.finTime ℓ)) := by
    unfold heightLength
    refine ((ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_)).pow 2
    have := hpos t ht; positivity
  have hcg : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Set.Icc (M8.startTime ℓin) (M8.finTime ℓ)) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => (hpos t ht).ne'
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst (hcf.intervalIntegrable_of_Icc hst)
    (hcg.intervalIntegrable_of_Icc hst) fun t ht => by
      have h1 := hpos t ht
      rw [QD.Lib.PersistShared.heightLength_sq (by linarith)]
      exact inv_anti₀ h1 (by linarith)
  have hint : ∫ t in M8.startTime ℓin..M8.finTime ℓ, (1 - t)⁻¹ = Real.log (ℓin ^ (-2 : ℝ) / ℓ ^ (-2 : ℝ)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹), integral_inv_of_pos (by rw [M8.finTime]; linarith)
      (by rw [M8.startTime]; linarith), M8.startTime, M8.finTime]
    ring_nf
  refine (hmono.trans_eq hint).trans ?_
  have hq : ℓin ^ (-2 : ℝ) / ℓ ^ (-2 : ℝ) ≤ ℓ ^ 2 := by
    rw [div_le_iff₀ ha, Real.rpow_neg hℓ0.le, Real.rpow_two, mul_inv_cancel₀ (by positivity)]
    exact hb1
  calc Real.log (ℓin ^ (-2 : ℝ) / ℓ ^ (-2 : ℝ)) ≤ Real.log (ℓin ^ Cvol) :=
        Real.log_le_log (div_pos hb ha) (hq.trans hℓC)
    _ = Cvol * Real.log ℓin := Real.log_rpow hL0 _

lemma one_le_log {L : ℝ} (hL : 3 ≤ L) : 1 ≤ Real.log L := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- (P2) for the comparison, with `C_cor = 6 C_vol + 9`. -/
lemma persistP2_of {ℓ ℓin Cvol η : ℝ} {sIn sF : ℝ≥0} {T : Finset ℝ≥0} (qstar : ℕ) (hL : 3 ≤ ℓin) (hC : 0 ≤ Cvol)
    (hℓ : ℓin ≤ ℓ) (hℓC : ℓ ^ 2 ≤ ℓin ^ Cvol) (hη : 0 ≤ η) (hsIn : (sIn : ℝ) = M8.startTime ℓin)
    (hsF : (sF : ℝ) = M8.finTime ℓ) (hcard : (T.card : ℝ) ≤ 2 * Cvol * Real.log ℓin + 3) :
    M4.PersistP2 (6 * Cvol + 9) ℓin η sIn sF T qstar (qstar + 3 * T.card) := by
  have hlog := one_le_log hL
  have hCl := mul_nonneg hC (by linarith : (0 : ℝ) ≤ Real.log ℓin)
  have hd := dampingTime_le (by linarith) hℓ hℓC hη
  rw [← hsIn, ← hsF] at hd
  refine ⟨by nlinarith, ?_, hd.trans (by nlinarith)⟩
  push_cast
  nlinarith

/-- `JumpSystem` for the comparison. -/
lemma jumpSystem_of {ℓ ℓin Cvol : ℝ} {sF : ℝ≥0} {qpol qstar M : ℕ} {Λ : Finset (Fin 3 → ℤ)} (T : Finset ℝ≥0)
    (hcube : IsCubeOfSide Λ (M8.sideLength ℓ)) (hM : 1 ≤ M) (hL1 : 1 ≤ ℓin) (hCvol : 0 < Cvol)
    (hqpol : 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol)
    (hord : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol) (hsF : (sF : ℝ) < 1) (hqs : 1 ≤ qstar) :
    M4.JumpSystem (Λ := Λ) (M := M) (1 / 10 ^ 16) sF ℓin qpol qstar T (qmaxP qstar T) (qstar + 3 * T.card) := by
  have hq : 1 ≤ qpol := by
    have : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
    exact_mod_cast this
  exact ⟨rfl, hsF, hq, QD.Lib.M8Shared.card_pow_le hcube hM hL1 hCvol hqpol hord, hqs, fun _ => rfl, by omega⟩

/-- `c · 32 L^{-999} ≤ 1/8` for `c ≤ L`, `L ≥ 256`. -/
lemma card_mul_eps_le {L c : ℝ} (hL : 256 ≤ L) (hc : c ≤ L) : c * (32 * L ^ (-999 : ℝ)) ≤ 1 / 8 := by
  have hL0 : 0 < L := by linarith
  have h1 : L * L ^ (-999 : ℝ) = L ^ (-998 : ℝ) := by
    rw [show (-998 : ℝ) = 1 + -999 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have h2 : L ^ (-998 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h2
  have h3 : L⁻¹ ≤ 1 / 256 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL
  have h4 : 0 ≤ L ^ (-999 : ℝ) := by positivity
  nlinarith

/-- `x e^{-x} → 0` along `x = L^{4·10⁻⁵}`. -/
lemma tendsto_rpow_mul_exp :
    Tendsto (fun L : ℝ => L ^ (4 / 10 ^ 5 : ℝ) * Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ)))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 10 ^ 5))
  simpa only [Function.comp_def, pow_one] using h

/-- `(2 C log L + 2) e^{-L^{4·10⁻⁵}} ≤ a x e^{-x}` with `x = L^{4·10⁻⁵} ≥ 1`, `a = 50000 C + 2`. -/
lemma log_mul_exp_le {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) :
    (2 * C * Real.log L + 2) * Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) ≤
      (50000 * C + 2) * (L ^ (4 / 10 ^ 5 : ℝ) * Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ)))) := by
  have hL0 : 0 < L := by linarith
  set x := L ^ (4 / 10 ^ 5 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  have hlog : Real.log x = 4 / 10 ^ 5 * Real.log L := Real.log_rpow hL0 _
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogL : Real.log L = 25000 * Real.log x := by rw [hlog]; ring
  have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  rw [hlogL, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ he
  nlinarith

/-- The numerical conditions for large `ℓ_in`. -/
lemma eventually_numerics {Cvol ε : ℝ} (hC : 0 ≤ Cvol) (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop,
    256 ≤ L ∧ 2 * Cvol * Real.log L + 3 ≤ L ∧
      (2 * Cvol * Real.log L + 2) * Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) ≤ ε := by
  have ha : 0 < 50000 * Cvol + 2 := by positivity
  have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (4 * Cvol + 4)) (by positivity)
  have h2 := tendsto_rpow_mul_exp.eventually (ge_mem_nhds (div_pos hε ha))
  filter_upwards [eventually_ge_atTop (256 : ℝ), h1, h2] with L hL h1 h2
  have hL0 : 0 < L := by linarith
  refine ⟨hL, ?_, ?_⟩
  · rw [id, Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg hL0.le] at h1
    have hk : 0 < 4 * Cvol + 4 := by positivity
    have : (4 * Cvol + 4) * Real.log L ≤ L := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk] at h1; linarith
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)]
  · refine (log_mul_exp_le hC (by linarith)).trans ?_
    rw [le_div_iff₀ ha] at h2
    linarith

end QD.M8PersistClaim
