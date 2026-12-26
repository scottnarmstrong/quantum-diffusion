module

public import QD.Proofs.M8Tail.Step2Case
public import QD.Proofs.M8Tail.Step2Large
public import QD.Proofs.M8Tail.Step3Case
public import QD.Proofs.M8Tail.Step3Zero
public import QD.Proofs.M8Tail.Step3Tail
public import QD.Proofs.M8Tail.Step4Count
public import QD.Lib.M8Lengths
public import QD.Lib.PersistShared
public import QD.Lib.M8TailShared

/-!
# Steps 2–3 of Lemma 13.9: the tail of the deterministic continuation

"In both cases the normalized tail of `X̄_{s'}` is `o(ℓ_in^{-3·10^{-8}})`."

* `rpow_large`, `det_large`: the conditions on a large `ℓ_in`;
* `stepStart_lt`: `s₁ < s'` when `s₁ > s₀`;
* `det_one`: the first clause of `DetTail` along one path, split into `step2_case` (`s₁ > s₀`) and `step3_case`
  (`s₁ = s₀`, the jump at `s₀` given in the form of `xjump_row`);
* **`det_tail`**: `DetTail` from `M8DetdampingClaim`, Lemma 7.11, Lemma 5.5 and `M8XjumpClaim`, with
  `μdet = min(μd, 3/C_d, 1/2, μJ)` (inputs at `[min a 0, max b 0]`), `μ₀det = min(μ₀J, μ/2)`, `q*₀ = qJ`; the second clause is
  `zero_case`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `cℓ^r ≤ ℓ` eventually, for `r < 1`. -/
lemma rpow_large {r : ℝ} (hr : r < 1) (c : ℝ) : ∀ᶠ ℓ : ℝ in Filter.atTop, c * ℓ ^ r ≤ ℓ := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.2 hr)).eventually_ge_atTop c] with ℓ h0 h
  calc c * ℓ ^ r ≤ ℓ ^ (1 - r) * ℓ ^ r := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h0.le _)
    _ = ℓ := by rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

/-- The conditions of `step2_case`, `step3_case` and `zero_case` on a large `ℓ_in`. -/
lemma det_large (Cvol Cpr q K hd : ℝ) : ∀ᶠ ℓ : ℝ in Filter.atTop,
    (28 ≤ ℓ ∧ 2304 ≤ M8.radius ℓ ∧ 2 * Cvol * Real.log ℓ + 2 ≤ M8.radius ℓ ∧ K ≤ ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ∧
    (ℓ ^ (-0.01 : ℝ) ≤ (M8.radius ℓ ^ 2)⁻¹ / 10 ∧ 2 * hd ≤ ℓ ∧ 8 * M8.radius ℓ ^ 4 ≤ ℓ ∧
      2 * ℓ⁻¹ ≤ ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) ∧
    (Cvol + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < q * (10 : ℝ) ^ (-8 : ℤ) →
      (2 * Cpr * q) ^ q * (ℓ ^ Cvol * ℓ) ≤ ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) ∧
    (Cvol + 1 + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < q * (10 : ℝ) ^ (-8 : ℤ) →
      (2 * (2 * Cpr) * q) ^ q * (ℓ ^ (Cvol + 1) * ℓ) ≤
        ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) := by
  filter_upwards [Filter.eventually_ge_atTop (28 : ℝ), step2_large Cvol K, QD.Lib.M8Shared.large_length Cvol,
    Filter.eventually_ge_atTop (2 * hd), rpow_large (r := (10 : ℝ) ^ (-16 : ℤ) * 4) (by norm_num) 8,
    rpow_large (r := 3 * (10 : ℝ) ^ (-8 : ℤ)) (by norm_num) 2, zero_large Cvol Cpr q,
    zero_large (Cvol + 1) (2 * Cpr) q] with ℓ h28 h2 hL h2hd h8 hj hz1 hz2
  have h0 : 0 < ℓ := by linarith
  refine ⟨⟨h28, h2.2.1, h2.2.2.1, h2.2.2.2⟩, ⟨hL.2.2.2, h2hd, ?_, ?_⟩, hz1, hz2⟩
  · rw [M8.radius, ← Real.rpow_mul_natCast h0.le]
    convert h8 using 3
  · have hp : 0 < ℓ ^ (3 * (10 : ℝ) ^ (-8 : ℤ)) := Real.rpow_pos_of_pos h0 _
    rw [Real.rpow_neg h0.le, le_inv_comm₀ (by positivity) hp, mul_inv, inv_inv, inv_mul_eq_div, le_div_iff₀ two_pos]
    linarith

/-- `s₁ < s'` when `s₁ > s₀` (the second branch of `stepStart`). -/
lemma stepStart_lt {ℓin η s' : ℝ} (hℓ : 1 < ℓin) (hτ : 0 < 1 - s' + η)
    (h : M8.startTime ℓin < stepStart ℓin η s') : stepStart ℓin η s' < s' := by
  have hL : 1 < ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) := Real.one_lt_rpow hℓ (by positivity)
  have he : stepStart ℓin η s' = 1 + η - (1 - s' + η) * ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) := by
    unfold stepStart at h ⊢
    exact max_eq_right ((lt_max_iff.1 h).resolve_left (lt_irrefl _)).le
  rw [he]
  nlinarith

/-- **The first clause of `DetTail` along one path** (proof of Lemma 13.9): `step2_case` if `s₁ > s₀`, `step3_case`
if
`s₁ = s₀` (the jump at `s₀` in the form of `xjump_row`, `hjump`). -/
theorem det_one {cstar a b μd hd Cd Cs Cw : ℝ} (hc0 : 0 < cstar) (ha : -2 < a) (hb : b < 2)
    (hDd : DetDampingAt cstar a b μd hd Cd) (hSp : SepAt cstar a b Cs) (hCo : ColumnAt cstar a b 1 1 Cw)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) {M : ℕ} (hM : 0 < M) [Nonempty Λ] {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cf : Cond}
    (hcf : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {Cpr qin μ₀ μ E ℓ ℓin Cvol c₁ C₁ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ}
    (hμ0 : 0 < μ) (hμ₀ : μ₀ < μ) (hμd : μ ≤ μd) (hμC : Cd * μ ≤ 3) (hμ2 : μ ≤ 1 / 2) (hq : 1 ≤ qStar)
    (hCvol : 0 ≤ Cvol) (hCpr : 1 ≤ Cpr) (hqin : 1 ≤ qin)
    (hℓin : 28 ≤ ℓin) (hRl : 2304 ≤ M8.radius ℓin) (hlog : 2 * Cvol * Real.log ℓin + 2 ≤ M8.radius ℓin)
    (hK : 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) + 1 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hshell : 1440 * 4 ^ 199 * Cs * Real.sqrt (54 * (Cpr * qin)) ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hbb : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10) (hhd : 2 * hd ≤ ℓin)
    (h8R : 8 * M8.radius ℓin ^ 4 ≤ ℓin) (hjbig : 2 * ℓin⁻¹ ≤ ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    (hbig : (2 * (2 * Cpr) * qin) ^ qin * (ℓin ^ (Cvol + 1) * ℓin) ≤
      ℓin ^ (qin * (10 : ℝ) ^ (-8 : ℤ)) * ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))
    (hℓ : ℓin ≤ ℓ) (hℓC : ℓ ^ 2 ≤ ℓin ^ Cvol) (hℓn : ℓ ≤ n) (hcard : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol)
    {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hHhat : ∀ u, (Hhat u).IsHermitian)
    (hrule : M8.IsCorrectionRule (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ Hhat Hdot
      Ytilde g₀)
    {s' : ℝ} {j : ℕ} (tr : Bool) (y : Λ) (hj : j ≤ M8.jFin ℓ ℓin) (hre : (M8.param E ℓ j).re ∈ Set.Icc a b)
    (hs0' : M8.startTime ℓin ≤ s') (hsF : s' ≤ M8.finTime ℓ)
    (hrange : heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hreach : M8.IsReachedRight (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
      (stepStart ℓin (M8.eta ℓ j) s'))
    (hun : stepStart ℓin (M8.eta ℓ j) s' < s' → M8.UnstoppedRight (walkMatrix cf Λ) (cellAverage 𝒢) E ℓ ℓin μ qpol
      qStar Hhat Ytilde g₀ (stepStart ℓin (M8.eta ℓ j) s'))
    {g₁ : Λ → ℂ} (hg₁ : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s'))
      (walkMatrix cf Λ) (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁)
    (hjump : M8.IsReachedRight (walkMatrix cf Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
        (M8.startTime ℓin) →
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) g₁ →
      normInfInf (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
        (M8.startTime ℓin) (M8.param E ℓ j) g₁ - xAt (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) (g₀ j)) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2 ∧
      normOneOne (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix cf Λ)
        (M8.startTime ℓin) (M8.param E ℓ j) g₁ - xAt (Hhat (M8.startTime ℓin)) (walkMatrix cf Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) (g₀ j)) ≤ ℓin ^ (-900 : ℝ) * heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2) :
    (heightLength (1 - s') (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (continuation (walkMatrix cf Λ) (s' - stepStart ℓin (M8.eta ℓ j) s')
          (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s')) (walkMatrix cf Λ)
            (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁))) (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) := by
  rcases (stepStart_ge ℓin (M8.eta ℓ j) s').lt_or_eq with hcase | hcase
  · have hsF1 : M8.finTime ℓ < 1 := by
      have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      unfold M8.finTime
      linarith
    have hη : 0 < M8.eta ℓ j := eta_pos (by linarith) j
    have hlt := stepStart_lt (by linarith) (by linarith) hcase
    exact step2_case hc0 ha hb hDd hSp hCo hCs hCw hM hΛ hcf hdeg 𝒢 hμ0 hμd hμC hμ2 hq hCvol hℓin hRl hlog hK hbb hhd
      hℓ hℓC hℓn hHhat hrule tr y hsF hj hre hcase hreach (hun hlt) hg₁
  · have hR2 : 2 ≤ M8.radius ℓin := by linarith
    have hreach' := hreach
    have hg₁' := hg₁
    rw [← hcase] at hreach' hg₁'
    exact step3_case hc0 ha hb hDd hSp hCs hM hΛ hcf hdeg 𝒢 hμ0 hμ₀ hμd hμC hCpr hqin hℓin hhd hℓ hℓn hcard h8R hR2
      hbb hbig hshell hjbig hHhat hrule tr y hj hre hs0' hsF hrange hcase.symm hreach hun hg₁ (hjump hreach' hg₁')

/-- The facts of `M8.Orders` used by `det_tail`. -/
lemma orders_facts_det {M : ℕ} {Θ ℓ ℓin Cvol : ℝ} {qpol qStar qin : ℕ} (hΘ : 0 ≤ Θ) (hCvol : 0 < Cvol)
    (hord : M8.Orders M Θ ℓ ℓin (M8.sideLength ℓ) Cvol qpol qStar qin) {Λ : Finset (Fin 3 → ℤ)}
    (hΛ : IsCubeOfSide Λ (M8.sideLength ℓ)) :
    ℓ ^ 2 ≤ ℓin ^ Cvol ∧ (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol ∧ 1 ≤ qStar ∧ (1 : ℝ) ≤ qin ∧
      Cvol + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < qin * (10 : ℝ) ^ (-8 : ℤ) ∧
      Cvol + 1 + 1 + 3 * (10 : ℝ) ^ (-8 : ℤ) < qin * (10 : ℝ) ^ (-8 : ℤ) := by
  obtain ⟨h1, -, h3, h4⟩ := hord
  have hn : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hM : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have h8 : (10 : ℝ) ^ (-8 : ℤ) = 1 / 10 ^ 8 := by norm_num
  rw [h8] at h3 ⊢
  have hq0 : (0 : ℝ) ≤ qStar := Nat.cast_nonneg _
  have hqS : 0 < (qStar : ℝ) := by nlinarith
  refine ⟨by linarith, ?_, by exact_mod_cast hqS, by nlinarith, by nlinarith, by nlinarith⟩
  rw [Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ, Nat.cast_pow]
  nlinarith [sq_nonneg ℓ]

/-- **Steps 2–3 of Lemma 13.9**: the tail of the deterministic continuation along one path. -/
theorem det_tail (hD : QD.M8DetdampingClaim.Stmt) (hS3 : QD.M3Separated.Stmt) (hW : QD.M1Walk.Stmt)
    (hXjump : QD.M8XjumpClaim.Stmt) : DetTail := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  have ha' : -2 < min a 0 := lt_min ha (by norm_num)
  have hab' : min a 0 ≤ max b 0 := (min_le_right _ _).trans (le_max_right _ _)
  have hb' : max b 0 < 2 := max_lt hb (by norm_num)
  obtain ⟨μd, hd, Cd, hμd, hCd, hDd⟩ := xbar_det hD hc0 hc1 ha' hab' hb'
  obtain ⟨Cs, hCs, hSp⟩ := xbar_sep hS3 hc0 hc1 ha' hab' hb'
  obtain ⟨Cw, hCw, hCo⟩ := walk_column hW hc0 hc1 ha' hab' hb' le_rfl one_pos
  obtain ⟨μJ, hμJ, hJ⟩ := xjump_row hXjump cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min (min μd (3 / Cd)) (min (1 / 2) μJ), lt_min (lt_min hμd (by positivity)) (lt_min (by norm_num) hμJ),
    fun μ hμ0 hμ1 => ?_⟩
  have hμd' : μ ≤ μd := hμ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμC : Cd * μ ≤ 3 := by
    have h := hμ1.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hCd] at h
    linarith
  have hμ2 : μ ≤ 1 / 2 := hμ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨μ₀J, hμ₀J, hJ⟩ := hJ μ hμ0 (hμ1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min μ₀J (μ / 2), lt_min hμ₀J (by linarith), fun μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  have hμ₀ : μ₀ < μ := (hμ₀1.trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨qJ, hJ⟩ := hJ μ₀ hμ₀0 (hμ₀1.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨qJ, fun qStar hqS qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨MJ, hJ⟩ := hJ qStar hqS qin cbox hcbox Cgrid hCgrid
  obtain ⟨Mn, hMn⟩ := exists_large (det_large Cvol Cpr qin
    (max (1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) + 1) (1440 * 4 ^ 199 * Cs * Real.sqrt (54 * (Cpr * qin)))) hd)
  refine ⟨max (max MJ Mn) 1, fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hMJ : MJ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMn' : Mn ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
    exact_mod_cast this
  obtain ⟨⟨h28, hR, hlog, hK⟩, ⟨hbb, hhd, h8R, hjbig⟩, hz1, hz2⟩ := hMn M hMn' b₁ b₂ cbox Θ ℓ hset
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL1 : 1 ≤ M8.ellIn M Θ := by linarith
  have hJ' := hJ M hMJ Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord (by omega) hL1
  have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
  obtain ⟨hℓC, hcard, hqS1, hqin1, hqz1, hqz2⟩ := orders_facts_det hΘ hCvol hord hΛ
  have hcf' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hsF1 : M8.finTime ℓ ≤ 1 := by
    have : 0 ≤ ℓ ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    unfold M8.finTime
    linarith
  have hs₀0 : 0 ≤ M8.startTime (M8.ellIn M Θ) := by
    unfold M8.startTime
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs₀1 : M8.startTime (M8.ellIn M Θ) ≤ 1 := by
    unfold M8.startTime
    linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M8.ellIn M Θ) (-2 : ℝ)]
  intro S 𝒬 ℓin s₀ sFin jfin Hhat Hdot Ytilde g₀ hHhat hHdot hrule L
  refine ⟨fun s' j tr y hs0' hsF hj hrange => ?_, fun j tr y hj hrange => ?_⟩
  · intro s₁ z hreach hun g₁ hg₁ G₁
    have hs₀F : s₀ ≤ sFin := hs0'.trans hsF
    refine det_one hc0 ha' hb' hDd hSp hCo hCs.le hCw.le (by omega) hΛ hc hdeg 𝒢 hμ0 hμ₀ hμd' hμC hμ2 hqS1
      hCvol.le hCpr hqin1 h28 hR hlog (hK.trans' (le_max_left _ _)) (hK.trans' (le_max_right _ _)) hbb hhd h8R hjbig
      (hz2 hqz2) hLℓ hℓC (QD.Lib.M8TailShared.le_sideLength hℓ1) hcard (fun u => (hHhat u).1) hrule tr y hj
      (QD.Lib.M8Shared.param_re_mem hE hsF1 j) hs0' hsF hrange hreach hun hg₁ fun hr hg => ?_
    have hgl : IsUpperSolution (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde (M8.startTime (M8.ellIn M Θ)))
        (walkMatrix c Λ) (M8.startTime (M8.ellIn M Θ)) (M8.param E ℓ j) (g₀ j) := by
      rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ]
      exact hr.1.2.1 j hj
    have h := hJ' Hhat Hdot Ytilde g₀ hHhat hHdot hrule (M8.startTime (M8.ellIn M Θ)) (Or.inl rfl) le_rfl hs₀F hs₀0
      hs₀1 hr j hj (g₀ j) g₁ hgl hg
    simp only [QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ] at h
    simp only [xAt]
    exact h
  · intro z hreach g hg G
    have hR4 : M8.radius ℓin ^ 2 ≤ M8.radius ℓin ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact zero_case (by omega) hcf' hdeg 𝒢 (fun u => (hHhat u).1) (by linarith) (by linarith) (by linarith) hLℓ hcard
      (by linarith) (hz1 hqz1) tr y hj hreach hg

end QD.M8Tail
