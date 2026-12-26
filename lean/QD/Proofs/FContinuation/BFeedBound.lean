module

public import QD.Proofs.FContinuation.BFeedSmall
public import QD.Proofs.FContinuation.BFeedGood
public import QD.Proofs.FContinuation.BFeed
public import QD.Proofs.FContinuation.BStep2Gap
public import QD.Proofs.FContinuation.BErrUnionNum
public import QD.Proofs.FContinuation.BErrUnionIn
public import QD.Proofs.FContinuation.FromStmt
public import QD.Proofs.FContinuation.AUnion

/-!
# Proposition 11.5, part (b): the per-point bound `FeedBound`

`feedBound` proves `FeedBound` (`BErrUnionShape.lean`) from `feed_mesh` (`BFeed.lean`),
the failure event of part (a) (`partA_union`, with `d = J^{0.00003} h_a^{-1/2}`) and `M7aInversesClaim` (`feedGood_of`), as
planned
in `BErr.lean` 4(g): `w = J^{0.00005}`, the blocks and radii of `radii_facts`, `K = (C_g + 1)n²` (`cube_gap`), the thresholds
`u_i = √(2wv_i)` with `v_i` the variances of the tails plus `ε_i²` (so the tails are `2|Λ|e^{-w}`), `N = 2000` in
`ε₂ = (n + M)^{-N}`. Outside the event of part (a), the good event `FeedGood` holds, and the error `feedErr` is at most
`h_a^{-0.2}/4` (`err_small`, `small_of_large`); the probabilities add up by `fail_total`.
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.CubeBox

/-- The blocks and radii of `radii_facts`, as numbers. -/
lemma exists_radii {h : ℝ} (hh : 1 ≤ h) : ∃ L R₁ R₂ : ℕ,
    0 < L ∧ R₁ < L ∧ R₁ ≤ R₂ ∧ M7.radiusNear h / 100 ≤ R₁ ∧ M7.radiusFar h / 100 ≤ R₂ ∧ h ≤ (L : ℝ) + 2 * R₁ ∧
      (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ 36 * h ^ (2e-6 : ℝ) ∧ (L : ℝ) ≤ 8 * h ^ 7 ∧ (R₂ : ℝ) ≤ 8 * h ^ 7 ∧
      (L : ℝ) + 2 * R₂ ≤ 8 * h ^ 7 :=
  ⟨_, _, _, radii_facts hh⟩

/-- The gap of a pair in `U`: `|Δ| ≤ J^{0.005}η` (`M6.IsAdmissibleSecondParam`; `Δ = 0` at a real energy). -/
lemma norm_gap_le {J η : ℝ} {n : ℕ} {U : List ℂ}
    (hU : (η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η))
    {z₁ z₂ : ℂ} (h₁ : z₁ ∈ U) (h₂ : z₂ ∈ U) : ‖specGap z₁ (conj z₂)‖ ≤ J ^ (0.005 : ℝ) * η := by
  rcases hU with ⟨rfl, E, rfl⟩ | ⟨-, ⟨-, η', -, -, -, hadm⟩, hU⟩
  · rw [List.mem_singleton] at h₁ h₂
    subst h₁ h₂
    simp [specGap, Complex.conj_ofReal]
  · have := (hadm z₁ h₁ z₂ h₂).2
    rwa [hU z₁ h₁] at this

/-- The tail variance: `A V²ε² s ≤ A V² ε² + ε²` for `s ≤ 1`. -/
lemma var_le {A V ε s : ℝ} (hA : 0 ≤ A) (hs : s ≤ 1) : A * (V ^ 2 * ε ^ 2) * s ≤ A * V ^ 2 * ε ^ 2 + ε ^ 2 := by
  have h0 : 0 ≤ A * (V ^ 2 * ε ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_left hs h0
  nlinarith [sq_nonneg ε]

/-- On the event, `M > 0`: the evolution conditions fail for `M = 0` (`false_of_M_zero`). -/
lemma M_pos_of_hyp {M n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {Ω : Type} {c : Cond}
    {J ν₀ ε₂ η : ℝ} (hR : 0 < J ^ ν₀) {U : List ℂ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {sJ sF : ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    {gP : ℂ → ℝ≥0 → Ω → Λ → ℂ} {B : Set Ω} (hB : EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B)
    {ω : Ω} (hω : ω ∈ B) (hσ : sJ ≤ σ ω) {z : ℂ} (hz : z ∈ U) : 0 < M := by
  obtain ⟨x, hx⟩ : Λ.Nonempty := by
    rw [← Finset.card_pos, QD.Lib.PersistShared.card_cube hΛ]
    exact pow_pos hn 3
  refine Nat.pos_of_ne_zero fun hM => ?_
  subst hM
  have h := hB ω hω sJ le_rfl hσ z hz
  exact false_of_M_zero hR ⟨x, hx⟩ h.1 h.2.2.2.1

/-- **`FeedBound`**: the per-point bound of Steps 1–3. -/
theorem feedBound (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hrc : QD.BrownianRightCont.Stmt) (hlocz : QD.M2Localization.Stmt) (hloc : QD.ContinuationLocal.Stmt)
    (hinv : QD.M7aInversesClaim.Stmt) (hboxes : QD.M2Boxes.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ} (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd)
    {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀)
    (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) : FeedBound cstar a b Cgrid qStar Cd further ν₀ := by
  obtain ⟨C₁, c₁, C, c', C₂, εF, hC₁, hc₁, hC, hc', hC₂, hεF, hPF⟩ := feed_mesh hInc hob hstab hIF hito hcont hIE hmax
    hex haug hrc hlocz hloc hc0 hc1 ha hab hb hCg hq hCd hfur hν0 hν1
  obtain ⟨KA, cA, εA, JA, hKA, hcA, hεA, hPA⟩ := partA_union hInc hob hstab haug hrc hex hc0 hc1 ha hab hb hq hCd hfur
  obtain ⟨cf, KF, εG, hcf, hKF, hεG, hG⟩ := feedGood_of hinv hc0 hc1 ha hab hb
  obtain ⟨Cg, hCg0, hgap⟩ := cube_gap hboxes hc0 hc1
  obtain ⟨H, hH1, hH⟩ := small_of_large (errConst C₁ C C₂ Cd cf KF Cg)
  refine ⟨min εF (min εA εG), lt_min hεF (lt_min hεA hεG), fun ε₂ hε0 hε => ?_⟩
  have hεF' : ε₂ ≤ εF := hε.trans (min_le_left _ _)
  have hεA' : ε₂ ≤ εA := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεG' : ε₂ ≤ εG := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨JF, hJF⟩ := hPF ε₂ hε0 hεF' 2000
  refine ⟨KA + 2 * C₁ + 2 * C + 8, min (min cA c₁) (min c' 1), max (max JF JA) (max (2 * H) 2), by positivity,
    lt_min (lt_min hcA hc₁) (lt_min hc' one_pos), ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr B hB
    k sa sb h1 h2 h3 h4 s' hs'a hs'b z₁ hz₁ z₂ hz₂ A hA
  classical
  have hJF' : JF ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJA : JA ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJH : 2 * H ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  obtain ⟨hJ2, -, -, hn1, hMJ, hlog, hη0, hηJ, hηn, hUim, hU0⟩ := setting_facts hset hUc
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith) ν₀
  by_cases hM : ¬ 0 < M
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hω⟩, -⟩
    exact hM (M_pos_of_hyp hΛ hn1 hR hB hω (hσr ω).1 hz₁)
  push Not at hM
  -- times and heights
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  obtain ⟨hF1, hF0⟩ := finalTime_le_one hn1 η
  have hsaF : (sa : ℝ) ≤ sF := NNReal.coe_le_coe.2 ((hs'a.trans hs'b).trans h2)
  have hs'F : (s' : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 (hs'b.trans h2)
  have hsbF : (sb : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 h2
  have hposF : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hposb : 0 < 1 - (sb : ℝ) + η := pos_of_le_finalTime hn1 hηn hsbF
  have hpos' : 0 < 1 - (s' : ℝ) + η := pos_of_le_finalTime hn1 hηn hs'F
  have hs'1 : (s' : ℝ) ≤ 1 := hs'F.trans hF1
  have hsasb : (sa : ℝ) ≤ sb := NNReal.coe_le_coe.2 (hs'a.trans hs'b)
  have hs1 : (sb : ℝ) - sa ≤ 1 := by linarith [hsbF.trans hF1, sa.coe_nonneg]
  have hdbl := heightLength_doubling (NNReal.coe_le_coe.2 hs'a) (NNReal.coe_le_coe.2 hs'b) hposb h4
  set ha0 : ℝ := heightLength (1 - (sa : ℝ)) η with hha0d
  have hJh : J / 2 ≤ ha0 := by
    have h0 := half_le_heightLength_sJ hJ1 hη0 hηJ
    rw [← hsJ] at h0
    rw [h3]
    exact h0.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  have hh1 : 1 ≤ ha0 := by linarith
  have hh0 : 0 < ha0 := by linarith
  have hhn : ha0 ≤ n := (heightLength_le hsaF hposF).trans (hsF ▸ heightLength_finalTime_le hn1 hηn)
  have hHh : H ≤ ha0 := by linarith
  have hJ2h : J ≤ 2 * ha0 := by linarith
  -- the parameters
  set w : ℝ := J ^ (0.00005 : ℝ) with hwd
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ≤ J := by
    calc w ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J := Real.rpow_one J
  have hRJ : J ^ ν₀ ≤ J := by
    calc J ^ ν₀ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1
          (hν1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
      _ = J := Real.rpow_one J
  have hM2h : (M : ℝ) ≤ 2 * ha0 := (hMJ.trans hRJ).trans hJ2h
  obtain ⟨L, R₁, R₂, hL0, hRL, hR12, hRn, hRf, hhL, hq₁, hLY, hR₂Y, hLRY⟩ := exists_radii hh1
  have hcard : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by
    rw [Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ]; push_cast; ring
  set ε₁ : ℝ := ha0 ^ (-(10 : ℝ) ^ (5 : ℕ)) with hε₁d
  set ε₂' : ℝ := ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) with hε₂d
  have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos hh0 _
  have hε₂ : 0 < ε₂' := Real.rpow_pos_of_pos (by positivity) _
  set v₁ : ℝ := 4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * ε₁ ^ 2 + ε₁ ^ 2 with hv₁d
  set v₂ : ℝ := 4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * (Fintype.card Λ : ℝ) ^ 2 * ε₂' ^ 2 + ε₂' ^ 2 with hv₂d
  have hv₁ : 0 < v₁ := add_pos_of_nonneg_of_pos (by positivity) (pow_pos hε₁ 2)
  have hv₂ : 0 < v₂ := add_pos_of_nonneg_of_pos (by positivity) (pow_pos hε₂ 2)
  have hu₁ : 0 < √(2 * w * v₁) := Real.sqrt_pos.2 (by positivity)
  have hu₂ : 0 < √(2 * w * v₂) := Real.sqrt_pos.2 (by positivity)
  have hA4 : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) := by positivity
  have hK1 : 1 ≤ (Cg + 1) * (n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hn1')
  have hKη : 0 < η → 1 ≤ (Cg + 1) * (n : ℝ) ^ 2 * η := by
    intro hp
    obtain ⟨hp0, hinvη⟩ := inv_le_sq_of_rpow hn1 (hηn.resolve_left hp.ne')
    have h1' : 1 ≤ (n : ℝ) ^ 2 * η := by
      rw [inv_le_iff_one_le_mul₀ hp0] at hinvη; linarith
    have e : (Cg + 1) * (n : ℝ) ^ 2 * η = Cg * ((n : ℝ) ^ 2 * η) + (n : ℝ) ^ 2 * η := by ring
    rw [e]
    linarith [mul_nonneg hCg0.le (zero_le_one.trans h1')]
  have hgapK : ∀ f : Λ → ℂ, ∑ x, f x = 0 →
      ∑ x, ‖f x‖ ^ 2 ≤ (Cg + 1) * (n : ℝ) ^ 2 * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re := by
    intro f hf
    have hg := hgap n Λ hΛ hn1 c hc hdeg f hf
    have hre : 0 ≤ (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re :=
      (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < Cg * (n : ℝ) ^ 2)).1
        ((Finset.sum_nonneg fun x _ => sq_nonneg _).trans hg)
    generalize (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re = r at hg hre ⊢
    have e : (Cg + 1) * (n : ℝ) ^ 2 * r = Cg * (n : ℝ) ^ 2 * r + (n : ℝ) ^ 2 * r := by ring
    rw [e]
    linarith [mul_nonneg (sq_nonneg (n : ℝ)) hre]
  set d : ℝ := J ^ (0.00003 : ℝ) * ha0 ^ (-(1 / 2 : ℝ)) with hdd
  have hd0 : 0 ≤ d := by positivity
  have hF := hJF M J hJF' n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr
    B hB k sa sb h1 h2 h3 h4 s' hs'a hs'b z₁ hz₁ z₂ hz₂ w hw1 L R₁ R₂ hL0 hR12 hRn hRf hhL ((Cg + 1) * (n : ℝ) ^ 2)
    hK1 hKη hgapK _ _ v₁ v₂ hu₁ hu₂ hv₁ hv₂ (var_le hA4 hs1) (var_le hA4 hs1) d KF hd0 hKF A hA
  dsimp only at hF
  -- the error
  obtain ⟨hvw, hGood⟩ := hG ε₂ hε0 hεG' n Λ hΛ c hc hdeg η z₁ z₂ hη0 hη1 (hUim z₁ hz₁) (hUim z₂ hz₂) (hUre z₁ hz₁)
    (hUre z₂ hz₂) (fun h0 => hU0 h0 z₁ hz₁ z₂ hz₂)
  have hposa : 0 < 1 - (sa : ℝ) + η := by linarith
  have hsq : (ha0 ^ 2)⁻¹ = 1 - (sa : ℝ) + η := QD.Lib.FContinuationShared.heightLength_sq_inv hposa
  have hh2 : 0 < ha0 ^ 2 := by positivity
  have hτη : (1 - (s' : ℝ) + η) * ha0 ^ 2 ≤ 1 := by
    have h' : 1 - (s' : ℝ) + η ≤ (ha0 ^ 2)⁻¹ := by rw [hsq]; linarith [NNReal.coe_le_coe.2 hs'a]
    calc _ ≤ (ha0 ^ 2)⁻¹ * ha0 ^ 2 := mul_le_mul_of_nonneg_right h' hh2.le
      _ = 1 := inv_mul_cancel₀ hh2.ne'
  have hJ5 : (J ^ (0.0005 : ℝ)) ^ (10 : ℕ) = J ^ (0.005 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hJ51 : 1 ≤ J ^ (0.005 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hτad : (1 - (s' : ℝ) + ‖specGap z₁ (conj z₂)‖) * ha0 ^ 2 ≤ (J ^ (0.0005 : ℝ)) ^ 10 := by
    rw [hJ5]
    have hτ0 : 0 ≤ 1 - (s' : ℝ) := by linarith
    have h' : 1 - (s' : ℝ) + ‖specGap z₁ (conj z₂)‖ ≤ J ^ (0.005 : ℝ) * (1 - (s' : ℝ) + η) := by
      linarith [mul_le_mul_of_nonneg_right hJ51 hτ0, norm_gap_le hUc hz₁ hz₂]
    calc _ ≤ J ^ (0.005 : ℝ) * (1 - (s' : ℝ) + η) * ha0 ^ 2 := mul_le_mul_of_nonneg_right h' hh2.le
      _ = J ^ (0.005 : ℝ) * ((1 - (s' : ℝ) + η) * ha0 ^ 2) := by ring
      _ ≤ J ^ (0.005 : ℝ) * 1 := mul_le_mul_of_nonneg_left hτη (by linarith)
      _ = _ := mul_one _
  have hdab : d ≤ J ^ (0.0005 : ℝ) * ha0 ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul (rpow_le_a hJ1 (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
      (Real.rpow_nonneg hh0.le _) (by positivity)
  have hCd1 : 1 ≤ Cd := by linarith
  have hυ : 0 ≤ (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hh0.le _)
  have hSt := st_final (Cg := Cg) hC₂.le hCg0.le hh1 hhn hRL hR12 hq₁ hLY hR₂Y hLRY hM2h (by positivity)
    (hwJ.trans hJ2h) (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Λ) hcard.le (incrementBound_nonneg (R := J ^ ν₀) (w := w) hC.le hυ)
    (sub_nonneg.2 hsasb) hs1
  have hE := (err_small hC₁.le hC.le hC₂.le hCd1 hcf (by linarith) hCg0.le hh1 (Real.one_le_rpow hJ1 (by norm_num))
    (Real.rpow_nonneg hh0.le _) (main_pow_le hJ1 hh1 hJ2h) hη0 hτη hτad hvw (incrementBound_nonneg (R := J ^ ν₀) (w := w) hC₁.le hυ)
    (bnd_le hC₁.le hJ1 hν0 hν1 hCd1 hh1) (bnd_le hC.le hJ1 hν0 hν1 hCd1 hh1) hd0 hdab hSt).trans (hH ha0 hHh)
  -- part (a)
  obtain ⟨hok, hrng, hsel⟩ := hyp_facts hstab hc0 hc1 (isBox_of_isCubeOfSide hΛ hn1) hc hdeg hM hBI (hsF.le.trans hF1) hr₀
    (fun ω => (hσr ω).2) hB
  have hGP : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω) = selR c t z (H' t ω) :=
    fun ω hω t ht1 ht2 z hz => by simp only [selR]; rw [hsel ω hω t ht1 ht2 z hz]
  have hA' := hPA ε₂ hε0 hεA' ν₀ M J hJA n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI σ hσ
    (fun ω => (hσr ω).2) B hok hrng (fun z t ω => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) hGP A hA
  have hUn := (measure_union_le _ _).trans (add_le_add hA' hF)
  refine le_trans (measure_mono ?_) (hUn.trans ?_)
  · rintro ω ⟨hωAB, s₁, s₂, g1, g2, g3, g4, hne⟩
    by_cases hblk : ∀ z ∈ U, ∀ x y : Λ, matOpNorm (block (shiftedResolvent (H' s₂ ω) (walkMatrix c Λ) s₂ z (gP z s₂ ω) -
        shiftedResolvent (H' s₁ ω) (walkMatrix c Λ) s₁ z (gP z s₁ ω)) x y) ≤ d
    · right
      refine ⟨hωAB, s₁, s₂, g1, g2, g3, g4, ?_, fun hm => hne (meshEst_mono hm hE)⟩
      have hJs₁ : sJ ≤ s₁ := h1.trans g1
      exact hGood M _ sa s₁ s₂ s' d g1 g2 g3 hs'1 (fun h0 => hs'F.trans_lt (hF0 h0)) hdbl.2
        (fun _ => small_of_distFromWalk hε0.le (hUim z₁ hz₁) (hUim z₂ hz₂)
          ((hB ω hωAB.2 s₁ hJs₁ (g2.trans g4) z₁ hz₁).2.2.2.2.2.1 z₂ hz₂).1)
        (fun _ => small_of_distFromWalk hε0.le (hUim z₁ hz₁) (hUim z₂ hz₂)
          ((hB ω hωAB.2 s₂ (hJs₁.trans g2) g4 z₁ hz₁).2.2.2.2.2.1 z₂ hz₂).1)
        (fun x => hblk z₁ hz₁ x x) (fun x => hblk z₂ hz₂ x x)
    · left
      push Not at hblk
      obtain ⟨z, hz, x, y, hxy⟩ := hblk
      exact ⟨hωAB, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3.trans hs'b, g4, z, hz, x, y, hxy⟩
  -- the probabilities
  have hnR : (n : ℝ) ≤ Real.exp (J ^ ν₀) := by
    have hpos : 0 < (n : ℝ) + M := by positivity
    have := (Real.log_le_iff_le_exp hpos).1 hlog
    linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have ex₁ : -(√(2 * w * v₁) ^ 2) / (2 * v₁) = -w := by rw [neg_div, thr_sq (by positivity) hv₁]
  have ex₂ : -(√(2 * w * v₂) ^ 2) / (2 * v₂) = -w := by rw [neg_div, thr_sq (by positivity) hv₂]
  have hcardE : ((Fintype.card Λ : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) ^ 3) := by
    rw [← hcard, ENNReal.ofReal_natCast]
  rw [← add_mul, ex₁, ex₂, hcardE, hcard]
  gcongr ?_ * _
  refine (fail_total (n := (n : ℝ)) (R := J ^ ν₀) (w := w) (cA := cA) (c₁ := c₁) (c' := c') (by positivity) hnR hR.le
    (by positivity) hKA.le hC₁.le hC.le).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (feed_exp_le hR.le (by positivity) (by linarith) le_rfl) (by positivity)

end QD.FContinuation
