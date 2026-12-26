module

public import QD.Statements.M13.RowsInitial
public import QD.Statements.M13.RowsEventClaim
public import QD.Statements.M9.Endnorm
public import QD.Statements.M9.Induction
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.Propagation
public import QD.Statements.M7.M7aListboundClaim
public import QD.Statements.M1.Stability
public import QD.Statements.Exist.ExistLevel
import QD.Lib.CrudeMono
import QD.Lib.LengthLarge
import QD.Lib.M9RemovalBlocks
import QD.Lib.MomentKernel
import QD.Lib.PositiveUnique
import QD.Lib.ProfileBounds
import QD.Lib.SiteFacts
import QD.Lib.WalkKernelReal

/-!
# Proof of Lemma 18.3 (comparison of blocks) 

The event of §18 at the real reference gives (G1) at `E`. The first assertion of Lemma 14.2 gives the inverse bound at `E`
(`inverse_at_E`), Proposition 12.1 compares the resolvents at `s_J` (`compare_from_E`), and the block changes of
Proposition 11.6, part of the event, carry the comparison to later times (`later_bound`).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder NNReal

namespace QD.RowsInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The inverse bound at `E`** ("By Lemma 14.2 the inverse is less than `J^{0.001}` on `ℓ^∞` at `E`"): from (G1) and
the first assertion of Lemma 14.2, once `J` and `M` are large. -/
lemma inverse_at_E (hEnd : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {A E J R : ℝ} (hE : |E| ≤ A) (hA : A < 2)
    (hJ : 1 ≤ J) (hR : 0 < R) {g : Λ → ℂ} (hpb : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (him : ∀ x, (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
        ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((R : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x)).PosSemidef)
    (hX : tauOf J * ‖twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
      walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ 1 / 4)
    (hK : tauOf J * (8 / (4 - A ^ 2)) ≤ 1 / 4)
    (hnum : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ)) :
    normInfInf (traceSolve (walkMatrix c Λ) (timeOf J)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ) := by
  set S := walkMatrix c Λ with hSdef
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hG
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hτ0 : 0 ≤ tauOf J := Real.rpow_nonneg (zero_le_one.trans hJ) _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J ≤ 1 := by linarith
  have hS : ‖cplx S‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hc' hdeg
  have hKn := QD.Lib.WalkKernelReal.norm_walkKernel_real_le (Λ := Λ) hE hA hc' hdeg hs0 hs1
  have hY : ‖((1 - timeOf J : ℝ) : ℂ) • (twoRes G G * cplx S)‖ ≤ 1 / 2 := by
    rw [hst, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h1 : ‖twoRes G G * cplx S‖ ≤ 8 / (4 - A ^ 2) + ‖twoRes G G - walkKernel S (timeOf J) (mscBoundary E)
        (mscBoundary E)‖ :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans
        ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hKn le_rfl)))
    have h2 := mul_le_mul_of_nonneg_left h1 hτ0
    rw [mul_add] at h2
    linarith
  have h := (hEnd.1 cstar hc0 hc1 n Λ hcube c hc hdeg M hM H hH (timeOf J) hs0 hs1 E 0 le_rfl g
    (Or.inr ⟨rfl, hpb⟩) hY).2 (R ^ 2) fun x y => by
      have hx := (QD.Lib.SiteFacts.im_g_bounds hM hpb.2.1.2 him x).2
      have hy := (QD.Lib.SiteFacts.im_g_bounds hM hpb.2.1.2 him y).1
      calc (g x).im ≤ R := hx
        _ = R ^ 2 * R⁻¹ := by field_simp
        _ ≤ R ^ 2 * (g y).im := mul_le_mul_of_nonneg_left hy (sq_nonneg R)
  rw [hst] at h
  rw [traceSolve, hst]
  exact h.trans_lt hnum

/-- **Proposition 12.1 at `s_J`**, from the real energy `E` to any parameter within `2J^{-10}`: the new branch exists
and
every block of the resolvent moves by at most `J^{-7}`. -/
lemma compare_from_E (hPC : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → 0 ≤ J →
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 0 < M → ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
    ∀ (E : ℝ) (g : Λ → ℂ), IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
    let G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g
    (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) →
    (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) →
    normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) G) < J ^ (0.001 : ℝ) →
    ∀ s : ℝ, s = timeOf J → ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * J ^ (-10 : ℝ) → ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) →
      (∃ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) s z g') ∧
      ∀ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) s z g' → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) s z g' -
          shiftedResolvent H (walkMatrix c Λ) s (E : ℂ) g) x y) ≤ J ^ (-7 : ℝ) := by
  obtain ⟨h₀, hh⟩ := hPC 2 two_pos
  refine ⟨h₀, fun J hJ hJ0 cstar hc0 hc1 n Λ _ hcube c hc hdeg M hM H hH E g hpb => ?_⟩
  intro G hb hi ht s hs z hz0 hz1 hzE
  subst s
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hr : (0 : ℝ) ≤ 2 * J ^ (-10 : ℝ) := mul_nonneg zero_le_two (Real.rpow_nonneg hJ0 _)
  have hE0 : (E : ℂ).im = 0 := Complex.ofReal_im E
  have hbr : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) (E : ℂ) g := Or.inr ⟨hE0, hpb⟩
  have hU : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) := by
    rw [← hst]
    exact hpb.2.2.2
  have key := hh J hJ cstar hc0 hc1 n Λ hcube c hc hdeg M hM H hH (E : ℂ) (E : ℂ) z z g g
    hE0.ge (hE0.le.trans hr) hE0.ge (hE0.le.trans hr) hz0 hz1 hz0 hz1 hzE hzE hbr hbr
    ⟨hU, fun _ => ⟨hb, hi, ht⟩, fun h => absurd hE0 h.ne'⟩ ⟨hU, fun _ => ⟨hb, hi, ht⟩, fun h => absurd hE0 h.ne'⟩
  refine ⟨key.1, fun g' hg' x y => ?_⟩
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((key.2.2 g' g' hg' hg').1 x x y)

/-- **The later times** ("Proposition 11.6 bounds the change of each block at fixed `z` by `J^{-1/4}`"), added to
the comparison at `s_J`. -/
lemma later_bound {S : Matrix Λ Λ ℝ} {Cpr J η b : ℝ} {q₁ : ℕ} {U : List ℂ} {sJ sF s : ℝ≥0}
    {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hlong : M13.LongprofileGood S Cpr q₁ J η U sJ sF Hs) (hs : sJ ≤ s) (hsF : s ≤ sF) {z : ℂ} (hz : z ∈ U)
    (hcmp : (∃ g' : Λ → ℂ, M4.IsStabilityBranch (Hs sJ) S sJ z g') ∧
      ∀ g' : Λ → ℂ, M4.IsStabilityBranch (Hs sJ) S sJ z g' → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (Hs sJ) S sJ z g' - G) x y) ≤ b)
    {g : Λ → ℂ} (hg : M4.IsStabilityBranch (Hs s) S s z g) (x y : Λ) :
    matOpNorm (block (shiftedResolvent (Hs s) S s z g - G) x y) ≤ J ^ (-(1 / 4 : ℝ)) + b := by
  classical
  obtain ⟨hex, hchange⟩ := hlong
  have hsel : ∀ t, sJ ≤ t → t ≤ sF → ∃ f : ℂ → Λ → ℂ, ∀ w ∈ U, M4.IsStabilityBranch (Hs t) S t w (f w) := by
    intro t ht ht'
    refine ⟨fun w => if h : w ∈ U then (hex t ht ht' w h).choose else g, fun w hw => ?_⟩
    simp only [dite_eq_left hw]
    exact (hex t ht ht' w hw).choose_spec
  obtain ⟨g₁, h₁⟩ := hsel sJ le_rfl (hs.trans hsF)
  obtain ⟨g₂, h₂⟩ := hsel s hs hsF
  have h₂' : ∀ w ∈ U, M4.IsStabilityBranch (Hs s) S s w (Function.update g₂ z g w) := by
    intro w hw
    rcases eq_or_ne w z with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact h₂ w hw
  have hlater := (hchange sJ s le_rfl hs hsF g₁ _ h₁ h₂' z hz x y).2.1
  rw [Function.update_self] at hlater
  have hfirst := hcmp.2 (g₁ z) (h₁ z hz) x y
  rw [QD.Lib.M9RemovalBlocks.block_sub] at hlater hfirst ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (block (shiftedResolvent (Hs sJ) S sJ z (g₁ z)) x y) _).trans
    (add_le_add hlater hfirst)

/-- The conditions "`J` large": `n = ⌈r⁴⌉ ≤ J^{800B} + 1` turns the bound of Lemma 14.2 into `K log J · J^ν`. -/
lemma endnorm_numeric {J r B ν : ℝ} (hB : 0 ≤ B) (hν : 0 ≤ ν) (hν1 : ν ≤ 10 ^ (-16 : ℤ)) (hJ : 3 ≤ J)
    (hlogJ : 1 ≤ Real.log J) (hr0 : 0 ≤ r) (hr : r < J ^ (200 * B))
    (hlog : (2 + 3 * (800 * B + 1) / Real.log 2) * Real.log J ≤ J ^ (0.0004 : ℝ)) :
    1 + (⌈3 * Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1)⌉ : ℝ) * J ^ ν < J ^ (0.001 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : r ^ 4 ≤ J ^ (800 * B) := by
    refine (pow_le_pow_left₀ hr0 hr.le 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    congr 1
    push_cast
    ring
  have h1 : 1 ≤ J ^ (800 * B) := Real.one_le_rpow hJ1 (by linarith)
  have hn : (⌈r ^ 4⌉₊ : ℝ) + 1 ≤ J * J ^ (800 * B) := by
    have := (Nat.ceil_lt_add_one (pow_nonneg hr0 4)).le
    have := mul_le_mul_of_nonneg_right hJ (zero_le_one.trans h1)
    linarith
  have hlb : Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1) ≤ (800 * B + 1) * Real.log J / Real.log 2 := by
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ((Real.log_le_log (by positivity) hn).trans_eq ?_) hl2.le
    rw [Real.log_mul hJ0.ne' (by positivity), Real.log_rpow hJ0]
    ring
  have hceil : (⌈3 * Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1)⌉ : ℝ) + 1 ≤
      (2 + 3 * (800 * B + 1) / Real.log 2) * Real.log J := by
    have h := (Int.ceil_lt_add_one (3 * Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1))).le
    have e : (2 + 3 * (800 * B + 1) / Real.log 2) * Real.log J =
        2 * Real.log J + 3 * ((800 * B + 1) * Real.log J / Real.log 2) := by ring
    linarith
  have hν' : 1 ≤ J ^ ν := Real.one_le_rpow hJ1 hν
  calc 1 + (⌈3 * Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1)⌉ : ℝ) * J ^ ν
      ≤ ((⌈3 * Real.logb 2 ((⌈r ^ 4⌉₊ : ℝ) + 1)⌉ : ℝ) + 1) * J ^ ν := by
        rw [add_mul, one_mul, add_comm]
        exact add_le_add le_rfl hν'
    _ ≤ J ^ (0.0004 : ℝ) * J ^ ν := mul_le_mul_of_nonneg_right (hceil.trans hlog) (zero_le_one.trans hν')
    _ = J ^ (0.0004 + ν) := (Real.rpow_add hJ0 _ _).symm
    _ < J ^ (0.001 : ℝ) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      norm_num at hν1 ⊢
      linarith

/-- **Lemma 18.3**. -/
theorem proof : QD.Endnorm.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.Propagation.Stmt →
    QD.Stability.Stmt → QD.Induction.Stmt → QD.M7aListboundClaim.Stmt → QD.ExistLevel.Stmt → QD.RowsEventClaim.Stmt →
    QD.RowsInitial.Stmt := by
  intro hEnd _ hPC _ _ _ _ _ _ cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp _ _ _ _ _ _ Cemp _ _ _ _ a b ha _ hb κ _ _ hq₀ hCpr => ?_⟩
  obtain ⟨hν0, hν1, -, hb3, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp
  have hB : 1 ≤ p.B := by
    have h1 : 1000 * p.b₃ < p.B := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hBmax
    have h2 : (1 : ℝ) ≤ 26000 * 10 ^ 16 := by norm_num
    linarith
  set A : ℝ := max |a₀| |b₀| with hAdef
  have hA : A < 2 := max_lt (abs_lt.2 ⟨ha₀, by linarith⟩) (abs_lt.2 ⟨by linarith, hb₀⟩)
  obtain ⟨h₀, hcmp⟩ := compare_from_E hPC
  have hbig : ∀ᶠ J : ℝ in atTop, 3 ≤ J ∧ h₀ ≤ J ∧ J ^ (-2 : ℝ) * (8 / (4 - A ^ 2)) ≤ 1 / 4 ∧
      (2 + 3 * (800 * p.B + 1) / Real.log 2) * Real.log J ≤ J ^ (0.0004 : ℝ) ∧ 1 ≤ Real.log J := by
    have h2 : Tendsto (fun J : ℝ => J ^ (-2 : ℝ) * (8 / (4 - A ^ 2))) atTop (𝓝 (0 * (8 / (4 - A ^ 2)))) :=
      (tendsto_rpow_neg_atTop two_pos).mul_const _
    rw [zero_mul] at h2
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop h₀, h2.eventually_le_const (u := 1 / 4) (by norm_num),
      QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2 + 3 * (800 * p.B + 1) / Real.log 2)
        (by norm_num : (0 : ℝ) < 0.0004), Real.tendsto_log_atTop.eventually_ge_atTop 1] with J h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hsame : Tendsto (fun M : ℕ => (M : ℝ) ^ (-Numbers.sameSignExp)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [Numbers.sameSignExp])).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    ((hsame.eventually_le_const (u := 1 / 4) (by norm_num)).and
      (QD.Lib.LengthLarge.eventually_forall_lengthJ hB hbig)))
  refine ⟨2, 1, M₀, two_pos, one_pos, fun μ _ _ M hMM c hc hdeg j r hlev ν₁ _ Λ _ hcube 𝒢 E hE 𝓛 Ta hreal hentry
    Hs hHs hev => ?_⟩
  intro J S sJ n
  obtain ⟨hM, hsm, hlarge⟩ := hM₀ M hMM
  obtain ⟨hJ3, hJh, hJK, hJlog, hlogJ⟩ := hlarge j
  change 1 ≤ Real.log J at hlogJ
  change 3 ≤ J at hJ3
  change h₀ ≤ J at hJh
  change J ^ (-2 : ℝ) * (8 / (4 - A ^ 2)) ≤ 1 / 4 at hJK
  change (2 + 3 * (800 * p.B + 1) / Real.log 2) * Real.log J ≤ J ^ (0.0004 : ℝ) at hJlog
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ10 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have hEA : |E| ≤ A := abs_le_max_abs_abs (ha.le.trans hE.1) (hE.2.trans hb.le)
  -- (G1) at the real reference
  have hgood := (hev _ hreal).1
  obtain ⟨hH, -, g, hpb, hreg, -⟩ := hgood
  obtain ⟨⟨⟨-, hIm, hblk⟩, hss, -⟩, -⟩ := hreg
  set R : ℝ := J ^ (p.ν₀ / 2) with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos hJ0 _
  have hRlt : R < J ^ (0.001 : ℝ) := by
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    norm_num at hν1 ⊢
    linarith
  have hR2 : R ^ 2 = J ^ p.ν₀ := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have hnum : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ) := by
    have hr0 : 0 ≤ r := (Real.rpow_nonneg hJ0.le 200).trans hlev.1
    rw [hR2]
    exact endnorm_numeric (by linarith) hν0.le hν1 hJ3 hlogJ hr0 hlev.2 hJlog
  have hinv := inverse_at_E hEnd hc0 hc1 hcube hc hdeg hM hH hEA hA hJ1 hR hpb hIm (hss.trans hsm) hJK hnum
  have hb : ∀ x y, matOpNorm (block (shiftedResolvent (Hs sJ) S (timeOf J) (E : ℂ) g) x y) < J ^ (0.001 : ℝ) :=
    fun x y => (hblk x y).trans_lt <| (mul_le_of_le_one_right hR.le
      (QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr) (Nat.cast_nonneg _) hJ0.le _ _)).trans_lt
        hRlt
  have hi : ∀ x, matOpNorm (matImPart (block (shiftedResolvent (Hs sJ) S (timeOf J) (E : ℂ) g) x x))⁻¹ <
      J ^ (0.001 : ℝ) :=
    fun x => (QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR) (hIm x).1).trans_lt
      ((inv_inv R).trans_lt hRlt)
  have hnear := hcmp J hJh hJ0.le cstar hc0 hc1 n Λ hcube c hc hdeg M hM _ hH E g hpb hb hi hinv sJ hsJ
  have hpbJ : IsPositiveBranch (Hs sJ) S sJ E g := by rwa [hsJ]
  refine ⟨⟨g, hpbJ⟩, fun gE hgE => ?_⟩
  have hgEg : gE = g := QD.Lib.PositiveUnique.positiveBranch_unique hM hH (fun x j => hc0.le.trans (hc x j)) hdeg
    sJ.2 hgE hpbJ
  subst gE
  intro GE
  change ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * J ^ (-10 : ℝ) → ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) →
    (∃ g' : Λ → ℂ, M4.IsStabilityBranch (Hs sJ) S sJ z g') ∧
    ∀ g' : Λ → ℂ, M4.IsStabilityBranch (Hs sJ) S sJ z g' → ∀ x y : Λ,
      matOpNorm (block (shiftedResolvent (Hs sJ) S sJ z g' - GE) x y) ≤ J ^ (-7 : ℝ) at hnear
  refine ⟨fun e he hη z hz s hs hsF gz hgz x y => ?_, fun E' hE' => ?_⟩
  · obtain ⟨-, ⟨h0, -⟩ | ⟨-, hηJ, hzU, -⟩⟩ := hentry e he
    · exact absurd h0 hη.ne'
    obtain ⟨hzim, hzre⟩ := hzU z hz
    have hz0 : 0 ≤ z.im := hzim ▸ hη.le
    have hz1 : z.im ≤ J ^ (-10 : ℝ) := hzim ▸ hηJ
    have hzE : ‖z - (E : ℂ)‖ ≤ 2 * J ^ (-10 : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_of_nonneg hz0, two_mul]
      exact add_le_add hzre hz1
    have hcz := hnear z hz0 (hz1.trans (le_mul_of_one_le_left hJ10 one_le_two)) hzE
    have h74 : J ^ (-7 : ℝ) ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h14 : 0 ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hJ0.le _
    have hsF' : s ≤ (M7.finalTime n e.2.1).toNNReal := by
      rw [← NNReal.coe_le_coe]
      exact hsF.trans (Real.le_coe_toNNReal _)
    obtain ⟨-, -, -, hlong, -⟩ := hev e he
    refine ⟨?_, fun h => ?_⟩
    · refine (later_bound hlong hs hsF' hz hcz hgz x y).trans ?_
      linarith
    · subst s
      exact hcz.2 gz hgz x y
  · have h2 : |E' - E| ≤ 2 * J ^ (-10 : ℝ) := hE'.trans (le_mul_of_one_le_left hJ10 one_le_two)
    have hcz := hnear (E' : ℂ) (Complex.ofReal_im E').ge
      ((Complex.ofReal_im E').le.trans (mul_nonneg zero_le_two hJ10))
      (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
    have hreal' : ∀ g' : Λ → ℂ, M4.IsStabilityBranch (Hs sJ) S sJ (E' : ℂ) g' → IsPositiveBranch (Hs sJ) S sJ E' g' := by
      rintro g' (h | ⟨-, h⟩)
      · exact absurd (Complex.ofReal_im E') h.1.ne'
      · rwa [Complex.ofReal_re] at h
    obtain ⟨g', hg'⟩ := hcz.1
    refine ⟨⟨g', hreal' g' hg'⟩, fun g'' hg'' x y => ?_⟩
    exact hcz.2 g'' (Or.inr ⟨Complex.ofReal_im E', by rwa [Complex.ofReal_re]⟩) x y

end QD.RowsInitial
