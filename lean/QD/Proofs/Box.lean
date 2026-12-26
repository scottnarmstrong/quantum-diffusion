module

public import QD.Statements.M8.Box
public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.Continuation
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.Ward
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.Persist
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4RankClaim
public import QD.Statements.M8.M8Distances
public import QD.Statements.M8.M8Init
public import QD.Statements.M8.M8Insert
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8Square
public import QD.Statements.M8.M8Tail
public import QD.Statements.M8.M8O11Claim
public import QD.Statements.M8.M8XjumpClaim
public import QD.Statements.M8.M8LawClaim
public import QD.Statements.M8.M8PersistClaim
public import QD.Statements.M8.M8RankClaim
public import QD.Statements.Exist.M8CorrectionRuleClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.BrownianRightCont
public import QD.Proofs.Box.Init
public import QD.Proofs.Box.Sample
public import QD.Proofs.Box.Large
public import QD.Lib.CubeBox
public import QD.Lib.FContinuationShared
public import QD.Lib.InitialMeasurable
public import QD.Lib.Semicircle
public import QD.Lib.PropagationShared

/-!
# Proposition 13.2: the box estimate (Proposition 13.2; proof Proposition 13.2)

The assembly of Section 13. The constants are fixed in the order of the paper; the initial event is read from the hypothesis in
the first case and derived from Proposition 10.1 and Proposition 10.3 in the second (`Box/Init.lean`). If the estimate failed
with
probability larger than `e^{-2Θ}`, then under the law conditioned on failure (`M8LawClaim`, regularized in `Box/Triple.lean`)
the
corrections of `M8CorrectionRuleClaim` give a comparison path on which, on some sample of the failure event, all the events of
`M8InitlawClaim`, `M8PersistClaim`, `M8RankClaim` and Lemma 13.10 hold (`Box/Sample.lean`); the positive clipping
(`Box/Final.lean`, `Box/Clip.lean`) then gives the matrix of (13.3), a contradiction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder NNReal ENNReal

namespace QD.Box

/-- The constant `κ` with `Im msc ≥ κ` on the bulk `|Re z| ≤ A`. -/
lemma msc_bounds {A x η : ℝ} (hA : A < 2) (hx : |x| ≤ A) (hη : 0 < η) (hη1 : η ≤ 1) {z : ℂ}
    (hz : z = (x : ℂ) + Complex.I * (η : ℂ)) :
    ‖scStieltjes z‖ ≤ 1 ∧ √(4 - A ^ 2) / 8 ≤ (scStieltjes z).im := by
  have hre : z.re = x := by simp [hz]
  have him : z.im = η := by simp [hz]
  have hz0 : 0 < z.im := by rwa [him]
  have hm0 := QD.Lib.PropagationShared.im_scStieltjes_pos' hz0
  obtain ⟨hroot, -⟩ := QD.Lib.Semicircle.scStieltjes_equation hz0
  have h := QD.Lib.Semicircle.root_bounds (z := z) (m := scStieltjes z) (A := A) hroot (by rwa [hre]) hA
    (by rw [him, abs_of_pos hη]; exact hη1) (mul_nonneg hz0.le hm0.le) hm0.ne'
  refine ⟨h.1, ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg x).trans hx
  have h4 : 0 ≤ 4 - A ^ 2 := by nlinarith only [hA, hA0]
  have h5 : (√(4 - A ^ 2) / 8) ^ 2 ≤ (scStieltjes z).im ^ 2 := by
    rw [div_pow, Real.sq_sqrt h4]
    refine le_trans (le_of_eq ?_) h.2.2
    norm_num
  exact (sq_le_sq₀ (by positivity) hm0.le).1 h5

/-- **Proposition 13.2** from its inputs. -/
theorem proof : QD.M1Walk.Stmt → QD.M5Clipping.Stmt → QD.M8Distances.Stmt → QD.M8Init.Stmt → QD.M8Insert.Stmt →
    QD.M8Jump.Stmt → QD.M8Square.Stmt → QD.M8Tail.Stmt → QD.M4Coefficients.Stmt → QD.Ward.Stmt →
    QD.Continuation.Stmt → QD.Initial.Stmt → QD.Orbitalbounds.Stmt → QD.Persist.Stmt → QD.Short.Stmt →
    QD.Stability.Stmt → QD.M4DriftClaim.Stmt → QD.M4RankClaim.Stmt → QD.M8O11Claim.Stmt → QD.M8XjumpClaim.Stmt →
    QD.M8CorrectionRuleClaim.Stmt → QD.M8InitlawClaim.Stmt → QD.M8LawClaim.Stmt → QD.M8PersistClaim.Stmt →
    QD.M8RankClaim.Stmt → QD.AugmentBrownian.Stmt → QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt →
    QD.Box.Stmt := by
  intro _ hclip _ _ _ _ hsquare _ _ _ _ hinit _ _ hshort hstab _ _ _ _ hcorr hinitlaw hlaw hpersist hrank haug _ _
  obtain ⟨Claw, hClaw, hlaw⟩ := hlaw
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr
  obtain ⟨Cpr₀, -, hinitL⟩ := init_large hshort hinit (a' := min a 0) (b' := max b 0) (lt_min ha (by norm_num))
    ((min_le_right _ _).trans (le_max_right _ _)) (max_lt hb two_pos) hc0 hc1
  set C := max Cpr Cpr₀ with hC
  obtain ⟨C₁, -, hinitL⟩ := hinitL C (le_max_right _ _)
  have hC1 : 1 ≤ C := hCpr.trans (le_max_left _ _)
  have hC0 : 0 < C := by linarith
  set A := max |a| |b| with hA
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  set κ := √(4 - A ^ 2) / 8 with hκd
  have hκ : 0 < κ := div_pos (Real.sqrt_pos.2 (by nlinarith only [hA0, hA2])) (by norm_num)
  have hκ1 : κ ≤ 1 := by
    have h : √(4 - A ^ 2) ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by nlinarith only [sq_nonneg A])
    rw [hκd]
    linarith
  obtain ⟨μp, hμp, hμp16, hpersist⟩ :=
    hpersist cstar hc0 hc1 a b ha hab hb C hC1 (1 / 2) 3 (by norm_num) le_rfl le_rfl
  obtain ⟨μr, hμr, -, hrank⟩ := hrank cstar hc0 hc1 a b ha hab hb C hC1 (1 / 2) 3 (by norm_num) le_rfl le_rfl
  obtain ⟨μs, hμs, -, hsquare⟩ := hsquare cstar hc0 hc1 a b ha hab hb C hC1 (1 / 2) 3 (by norm_num) le_rfl le_rfl
  set μ := min μp (min μr μs) with hμd
  have hμ : 0 < μ := lt_min hμp (lt_min hμr hμs)
  obtain ⟨μ₀p, hμ₀p, -, hpersist⟩ := hpersist μ hμ (min_le_left _ _)
  obtain ⟨μ₀r, hμ₀r, -, hrank⟩ := hrank μ hμ ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨μ₀s, hμ₀s, -, hsquare⟩ := hsquare μ hμ ((min_le_right _ _).trans (min_le_right _ _))
  set μ₀ := min μ₀p (min μ₀r (min μ₀s (κ / 4))) with hμ₀d
  have hμ₀ : 0 < μ₀ := lt_min hμ₀p (lt_min hμ₀r (lt_min hμ₀s (by positivity)))
  have hμ₀κ : μ₀ ≤ κ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨μ₀, hμ₀, fun b₁ b₂ hb₁ hb₁₂ => ?_⟩
  have hb₂ : 2 ≤ b₂ := hb₁.trans hb₁₂
  set Cvol : ℝ := (10 : ℝ) ^ (34 : ℕ) * (300 * b₂ + 20) with hCvol
  have hCvol0 : 0 < Cvol := mul_pos (by positivity) (by linarith)
  set qpol := ⌈2 * (10 : ℝ) ^ (5 : ℕ) * Cvol⌉₊ with hqpol
  have hqpol' : 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol := Nat.le_ceil _
  obtain ⟨qp, hpersist⟩ := hpersist μ₀ hμ₀ (min_le_left _ _) b₁ b₂ hb₁ hb₁₂ Cvol hCvol0 qpol hqpol'
  obtain ⟨qr, hrank⟩ := hrank μ₀ hμ₀ ((min_le_right _ _).trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol0
    qpol hqpol'
  obtain ⟨qs, hsquare⟩ := hsquare μ₀ hμ₀ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    b₁ b₂ hb₁ hb₁₂ Cvol hCvol0 qpol hqpol'
  set qStar := max (max qp (max qr qs)) (⌊(10 : ℝ) ^ (18 : ℕ) * Cvol⌋₊ + 1) with hqStar
  set qn : ℕ := ⌈(10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1)⌉₊ + 1 with hqn
  have hqqp : qp ≤ qStar := (le_max_left _ _).trans (le_max_left _ _)
  have hqqr : qr ≤ qStar := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hqqs : qs ≤ qStar := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hqStarV : (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * qStar := by
    have h1 : (10 : ℝ) ^ (18 : ℕ) * Cvol < qStar := by
      refine (Nat.lt_floor_add_one _).trans_le ?_
      have h2 : ⌊(10 : ℝ) ^ (18 : ℕ) * Cvol⌋₊ + 1 ≤ qStar := le_max_right _ _
      exact_mod_cast h2
    have e : ∀ x : ℝ, (10 : ℝ) ^ (10 : ℕ) * x = (10 : ℝ) ^ (-8 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) * x) := fun x => by
      rw [← mul_assoc, show (10 : ℝ) ^ (-8 : ℤ) * (10 : ℝ) ^ (18 : ℕ) = (10 : ℝ) ^ (10 : ℕ) by norm_num]
    rw [e Cvol]
    exact mul_lt_mul_of_pos_left h1 (by positivity)
  have hqnV : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < qn := by
    rw [hqn, Nat.cast_add_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hqn4 : 4 ≤ qn := by
    have h1 : (4 : ℝ) < qn := by
      refine lt_of_le_of_lt ?_ hqnV
      have h2 : (0 : ℝ) ≤ qStar := Nat.cast_nonneg _
      linarith
    exact_mod_cast h1.le
  refine ⟨qn, fun qin hqin => ?_⟩
  refine ⟨κ / 4, max 10 (C₁ + 1), by positivity, lt_max_of_lt_left (by norm_num), fun cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M₀p, hpersist⟩ := hpersist qStar hqqp qn cbox hcbox Cgrid hCgrid (1 / 10) (by norm_num)
  obtain ⟨Cr, -, M₀r, hrank⟩ := hrank qStar hqqr qn cbox hcbox Cgrid hCgrid Claw hClaw
  obtain ⟨Cs, -, M₀s, hsquare⟩ := hsquare qStar hqqs qn cbox hcbox Cgrid hCgrid
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlargeL : ∀ᶠ M : ℕ in atTop, ∀ L : ℝ, (M : ℝ) ^ (9 / 10 * (10 : ℝ) ^ (-9 : ℤ)) ≤ L →
      2 ≤ L ∧ 2 * (L ^ ((10 : ℝ) ^ (-16 : ℤ)) + 1 + 3) ^ 3 ≤ L ∧ L ^ (-0.01 : ℝ) ≤ κ / 4 ∧ L ^ (-0.01 : ℝ) ≤ 1 ∧
        Cr * L ^ (-8 : ℝ) ≤ 1 / 10 ∧ Cs * (L ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ (8 : ℕ) / L ^ (10 : ℕ) ≤ 1 / 10 := by
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (large_L (κ := κ) (Cr := Cr) (Cs := Cs) hκ)
    have he : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
    filter_upwards [((tendsto_rpow_atTop he).comp hcast).eventually_ge_atTop L₀] with M hM L hL
    exact hL₀ L (le_trans hM hL)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hinitL qn hqn4 ((10 : ℝ) ^ (25 : ℕ) * b₂) μ₀ hμ₀).and
    (hlargeL.and ((large_nObs hκ hcbox).and (eventually_ge_atTop 1))))
  refine ⟨max (max M₀p M₀r) (max M₀s N), fun M hM Θ ℓ hset hcell E hE Λ hΛ Λobs hsub hΛobs c hc hdeg 𝒢 h𝒢 Ω mΩ P ℱ W
    hW s₀ hs₀ => ?_⟩
  intro S ℓin hinitial
  have hMp : M₀p ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMr : M₀r ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMs : M₀s ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMN : N ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hinitM, hL, hnobs, hM1⟩ := hN M hMN
  have hM0 : 0 < M := hM1
  obtain ⟨hL2, hKℓ, hdκ, hd1, hCr, hCs⟩ := hL ℓin (QD.Lib.M8Lengths.ellIn_bounds hM1 hset).1
  obtain ⟨hn, hsmall⟩ := hnobs Θ hset.2.2.2.1 hcell
  obtain ⟨hΘ1, hℓinℓ, h10ℓ, hℓside, hvol, hℓM⟩ := volume_bounds hM1 hset hL2
  change 2 ≤ ℓin at hL2
  change 2 * (M8.radius ℓin + 1 + 3) ^ 3 ≤ ℓin at hKℓ
  change ℓin ≤ ℓ at hℓinℓ
  change ℓin ^ (10 : ℕ) ≤ ℓ at h10ℓ
  change Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol at hvol
  set nobs := M8.nObs M Θ cbox with hnobsd
  have hℓ2 : 2 ≤ ℓ := hL2.trans hℓinℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓin0 : 0 < ℓin := by linarith
  have hOrd : M8.Orders M Θ ℓ ℓin (M8.sideLength ℓ) Cvol qpol qStar qn := ⟨hvol, hqpol', hqStarV, hqnV⟩
  have hside1 : 1 ≤ M8.sideLength ℓ := by
    have h : (1 : ℝ) ≤ M8.sideLength ℓ := by linarith
    exact_mod_cast h
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hside1
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hside1
  have hsq4 : ℓ ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hℓ0.le, Real.rpow_two, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith only [hℓ2])
  have hsq0 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hsF0 : 0 ≤ M8.finTime ℓ := by
    unfold M8.finTime
    linarith
  set sF : ℝ≥0 := ⟨M8.finTime ℓ, hsF0⟩ with hsFd
  have hsF : (sF : ℝ) = M8.finTime ℓ := rfl
  have hsFpos : 0 < sF := by
    refine NNReal.coe_pos.1 ?_
    rw [hsF, M8.finTime]
    linarith
  have hsF1 : (sF : ℝ) ≤ 1 := by
    rw [hsF, M8.finTime]
    linarith
  have hE' : √(M8.finTime ℓ) * E ∈ Set.Icc (min a 0) (max b 0) ∧ |√(M8.finTime ℓ) * E| ≤ A := by
    have h0 : 0 ≤ √(M8.finTime ℓ) := Real.sqrt_nonneg _
    have h1 : √(M8.finTime ℓ) ≤ 1 := by
      rw [Real.sqrt_le_one, M8.finTime]
      linarith
    have key : ∀ x y : ℝ, x ≤ E → E ≤ y → x ≤ 0 → 0 ≤ y →
        x ≤ √(M8.finTime ℓ) * E ∧ √(M8.finTime ℓ) * E ≤ y := by
      intro x y hx hy hx0 hy0
      constructor
      · nlinarith only [h0, h1, mul_le_mul_of_nonneg_left hx h0, hx0]
      · nlinarith only [h0, h1, mul_le_mul_of_nonneg_left hy h0, hy0]
    refine ⟨key _ _ ((min_le_left _ _).trans hE.1) (hE.2.trans (le_max_left _ _)) (min_le_right _ _)
      (le_max_right _ _), ?_⟩
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_le.2 ⟨?_, ?_⟩)
    · have h2 : -|a| ≤ E := (neg_abs_le a).trans hE.1
      linarith [le_max_left |a| |b|]
    · exact (hE.2.trans (le_abs_self b)).trans (le_max_right _ _)
  -- initialization: in both cases, on a suitable grid
  have hinitW : ∃ 𝒢' : Finpartition Λ, (M3.gridDiameter 𝒢' : ℝ) ≤ Cgrid * ℓin ∧
      (9 / 10 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate S (cellAverage 𝒢') C qn μ₀ E ℓ ℓin Λobs (hermitianBM S W s₀ ω)} ∧
      (¬ M8.IsSmallOrbitalCase M Θ → P {ω | ¬ ∀ g : Λ → ℂ,
        IsUpperSolution (hermitianBM S W s₀ ω) S s₀ (M8.param E ℓ 0) g → ∀ x : Λ,
          ‖block (shiftedResolvent (hermitianBM S W s₀ ω) S s₀ (M8.param E ℓ 0) g) x x‖ ≤ C₁} ≤
        (1 / 10 : ℝ≥0∞)) := by
    by_cases hs : M8.IsSmallOrbitalCase M Θ
    · refine ⟨𝒢, h𝒢, (hinitial hs).trans (measure_mono fun ω hω => ?_), fun h => absurd hs h⟩
      have h1 : (qn : ℝ) ≤ qin := hqin
      exact initialEstimate_mono (by linarith) (le_max_left _ _) (Nat.cast_pos.2 (by omega)) h1 hℓin0 hω
    · have e : ℓin = (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
        change M8.ellIn M Θ = _
        rw [M8.ellIn, ite_eq_right hs]
      have h := hinitM ℓ
      rw [← e] at h
      obtain ⟨h1, h2⟩ := h h10ℓ (hℓM hs) E hE'.1 Λ hΛ Λobs hsub c hc hdeg Ω mΩ P ℱ W hW s₀ hs₀
      refine ⟨M6.singletonGrid Λ, ?_, h1, fun _ => h2⟩
      rw [QD.Lib.GridSingleton.gridDiameter_singletonGrid, Nat.cast_zero]
      exact mul_nonneg hCgrid.le hℓin0.le
  obtain ⟨𝒢', h𝒢', hinit9, hdiag⟩ := hinitW
  -- the failure event, read at the time `s_fin`
  set small : Prop := M8.IsSmallOrbitalCase M Θ with hsmalld
  set T : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    Subtype.val '' {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good (κ / 4) (max 10 (C₁ + 1)) E ℓ ℓin nobs Λobs small H.1} with hT
  have hTm : MeasurableSet T := measurableSet_goodSet hℓ0 hℓin0.le
  have hHerm : ∀ (V : LatticeDirection M → ℝ≥0 → Ω → ℝ) t ω, (hermitianBM S V t ω).IsHermitian :=
    fun V t ω => QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _
  have hHs : ∀ ω, (((√(sF : ℝ))⁻¹ : ℝ) • hermitianBM S W sF ω).IsHermitian := fun ω =>
    (hHerm W sF ω).smul (IsSelfAdjoint.all _)
  set F : Set Ω := {ω | ((√(sF : ℝ))⁻¹ : ℝ) • hermitianBM S W sF ω ∈ Tᶜ} with hF
  have hgoal : P {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      M8.BoxBounds (κ / 4) (max 10 (C₁ + 1)) E ℓ ℓin nobs Λobs (hermitianBM S W 1 ω) Y ∧
      (¬ small → M8.BoxDiagBound (max 10 (C₁ + 1)) Λobs Y)} = P F := by
    have h := measure_scaled hW S hsFpos hTm.compl
    rw [hF, h]
    congr 1
    ext ω
    exact not_congr (mem_goodSet (hHerm W 1 ω)).symm
  rw [hgoal]
  by_contra hcon
  have hlt : ENNReal.ofReal (Real.exp (-(2 * Θ))) < P F := not_le.1 hcon
  have hWm : ∀ i t, Measurable[ℱ t] (W i t) := hW.2.2.2.1
  have hFm : MeasurableSet[ℱ sF] F := by
    have h1 : Measurable[ℱ sF] fun ω => ((√(sF : ℝ))⁻¹ : ℝ) • hermitianBM S W sF ω := by
      have h2 : Measurable[ℱ sF] fun ω => hermitianBM S W sF ω :=
        QD.Lib.M8Stretch.measurable_hermitianBM S fun i => hWm i sF
      refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ sF) _ fun p q => ?_
      have h3 : Measurable[ℱ sF] fun ω => hermitianBM S W sF ω p q :=
        (measurable_pi_apply q).comp ((measurable_pi_apply p).comp h2)
      exact h3.const_smul ((√(sF : ℝ))⁻¹ : ℝ)
    exact h1 hTm.compl
  have hFm' : MeasurableSet F := ℱ.le sF _ hFm
  have hF0 : P F ≠ 0 := (lt_of_le_of_lt bot_le hlt).ne'
  have hPW : IsProbabilityMeasure P := hW.1
  set P' := P[|F] with hP'
  have hP'prob : IsProbabilityMeasure P' := cond_isProbabilityMeasure hF0
  have hP'F : P' F = 1 := cond_apply_self hF0 (measure_ne_top _ _)
  -- the law under the conditioned measure
  have hc' : ∀ x j, 0 < c x j := fun x j => hc0.trans_le (hc x j)
  obtain ⟨ℱ', What₀, Hdot₀, l1, l2, l3, l4, l5, l6, l7⟩ :=
    hlaw (M8.sideLength ℓ) Λ hΛ c hc' hdeg M hM1 Ω mΩ P ℱ W hW sF hsFpos hsF1 Θ hΘ1 F hFm hlt
  obtain ⟨ℱ'', What, Hdot, hIL, hcont, hdm, hen⟩ := regularize haug hWm
    (show M8.IsLawDrift P' ℱ ℱ' S W What₀ Hdot₀ sF from ⟨l1, l2, l3, l4, l5, l6⟩)
  have hW' : IsBrownianFamily P' ℱ'' What := hIL.2.1
  have hs₀' : (M8.startTime ℓin).toNNReal = s₀ := by rw [← hs₀, Real.toNNReal_coe]
  have hs₀1 : (s₀ : ℝ) ≤ 1 := by
    rw [hs₀, M8.startTime]
    linarith [Real.rpow_nonneg hℓin0.le (-2 : ℝ)]
  have hzim : ∀ j, 0 < (M8.param E ℓ j).im := by
    intro j
    have e : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
    rw [e, M8.eta]
    exact mul_pos (pow_pos two_pos _) hsq0
  -- the initial trace fields
  have hu : ∀ j, ∃ u : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} → Λ → ℂ, Continuous u ∧
      ∀ H, IsUpperSolution H.1 S s₀ (M8.param E ℓ j) (u H) := by
    intro j
    obtain ⟨u, huc, hu, -⟩ := QD.Lib.ClauseSetOpen.exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM0 (hzim j)
      (X := {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian}) (H := fun H => H.1) (u := fun _ => (s₀ : ℝ))
      continuous_subtype_val continuous_const (fun H => H.2) (fun _ => s₀.2) (fun _ => hs₀1)
    exact ⟨u, huc, hu⟩
  choose u huc huU using hu
  set g₀ : Ω → ℕ → Λ → ℂ := fun ω j => u j ⟨hermitianBM S What s₀ ω, hHerm What s₀ ω⟩ with hg₀d
  have hg₀m : ∀ j, Measurable[ℱ'' s₀] fun ω => g₀ ω j := by
    intro j
    have h1 : Measurable[ℱ'' s₀] fun ω => hermitianBM S What s₀ ω :=
      QD.Lib.M8Stretch.measurable_hermitianBM S fun i => hW'.2.2.2.1 i s₀
    exact (huc j).measurable.comp (h1.subtype_mk (h := fun ω => hHerm What s₀ ω))
  have hℓin1 : 1 ≤ ℓin := by linarith
  have hcr := hcorr cstar hc0 hc1 (1 / 2) 3 (by norm_num) le_rfl le_rfl ℓ ℓin hℓin1 hℓinℓ (M8.sideLength ℓ) Λ hΛ
    hℓside c hc hdeg M hM1 (cellAverage 𝒢') C qn μ₀ μ E Λobs qpol qStar Ω mΩ P' ℱ ℱ'' W What Hdot sF hIL hcont hdm g₀
  rw [hs₀'] at hcr
  obtain ⟨Ytilde, hYm, hrule⟩ := hcr hg₀m
  -- the five events
  have hB1 : P' {ω | ¬ M8.InitialEstimate S (cellAverage 𝒢') C qn μ₀ E ℓ ℓin Λobs
      (hermitianBM S What (M8.startTime ℓin).toNNReal ω)} ≤ ENNReal.ofReal (1 / 10) := by
    rw [hs₀']
    have h9 := ((hinitlaw (M8.sideLength ℓ) Λ hΛ c M Ω Ω mΩ mΩ P P' ℱ ℱ'' W What hW hW' s₀).2 (cellAverage 𝒢')
      C qn μ₀ E ℓ ℓin Λobs hs₀) hinit9
    have hm : MeasurableSet {ω | M8.InitialEstimate S (cellAverage 𝒢') C qn μ₀ E ℓ ℓin Λobs
        (hermitianBM S What s₀ ω)} := by
      have h1 : Measurable fun ω => hermitianBM S What s₀ ω :=
        QD.Lib.M8Stretch.measurable_hermitianBM S fun i => (hW'.2.2.2.1 i s₀).mono (ℱ''.le s₀) le_rfl
      exact h1 (QD.Lib.InitialMeasurable.measurableSet_initialEstimate (M := M) S (cellAverage 𝒢') C qn μ₀ E ℓ ℓin
        Λobs)
    rw [← Set.compl_ofPred, prob_compl_eq_one_sub hm]
    refine (tsub_le_tsub_left h9 1).trans (le_of_eq ?_)
    have e : (1 : ℝ≥0∞) - 9 / 10 = 1 / 10 := by
      refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) ?_
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 9 = 10 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
    rw [e, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    norm_num
  have hrule' : ∀ ω, M8.IsCorrectionRule S (cellAverage 𝒢') C qn μ₀ μ E ℓ ℓin Λobs qpol qStar (1 / 2) 3
      (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω) := hrule
  have hB2 := hpersist M hMp Θ ℓ hset hcell E hE Λ hΛ Λobs hsub hΛobs c hc hdeg 𝒢' h𝒢' hOrd Ω mΩ P ℱ W hW sF hsF F
    hFm' hF0 ℱ'' What Hdot hIL g₀ Ytilde hYm hrule'
  have hen' : M8.lawEnergy P' Hdot sF ≤ ENNReal.ofReal (Claw * Θ) := hen.trans_le l7
  have hB3 := hrank M hMr Θ ℓ hset hcell E hE Λ hΛ Λobs hsub hΛobs c hc hdeg 𝒢' h𝒢' hOrd Ω mΩ P ℱ W hW sF hsF F
    hFm' hF0 ℱ'' What Hdot hIL hen' g₀ Ytilde hYm hrule'
  have hstart : M8.startTime ℓin ≤ M8.finTime ℓ := by
    unfold M8.startTime M8.finTime
    have := Real.rpow_le_rpow_of_nonpos hℓin0 hℓinℓ (by norm_num : (-2 : ℝ) ≤ 0)
    linarith
  have hB4 := hsquare M hMs Θ ℓ hset hcell E hE Λ hΛ Λobs hsub hΛobs c hc hdeg 𝒢' h𝒢' hOrd Ω mΩ P ℱ W hW sF hsF F
    hFm' hF0 ℱ'' What Hdot hIL g₀ Ytilde hYm hrule' 0 (Nat.zero_le _) (M8.finTime ℓ) hstart le_rfl true
  have hB5 : P' {ω | ¬ small ∧ ¬ ∀ g' : Λ → ℂ,
      IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin) (M8.param E ℓ 0) g' →
        ∀ x : Λ, ‖block (shiftedResolvent (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
          (M8.param E ℓ 0) g') x x‖ ≤ C₁} ≤ ENNReal.ofReal (1 / 10) := by
    rw [hs₀', ← hs₀]
    by_cases hs : small
    · simp [hs]
    · have h1 := diag_transfer hstab hinitlaw hc0 hc1 hΛ hbox hc hdeg hM0 hW hW' hs₀1 (hzim 0) C₁
      refine le_trans (measure_mono fun ω hω => hω.2) (h1.trans_le ((hdiag hs).trans (le_of_eq ?_)))
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
  have hae : ∀ᵐ ω ∂P', (∀ p q, IntervalIntegrable (fun u => Hdot u ω p q) volume 0 (M8.finTime ℓ)) ∧
      hermitianBM S W sF ω = hermitianBM S What (M8.finTime ℓ).toNNReal ω +
        M8.driftIncrement (fun u => Hdot u ω) 0 (M8.finTime ℓ) := by
    filter_upwards [hIL.2.2.2.2.1, hIL.2.2.2.2.2] with ω h1 h2
    have e : (M8.finTime ℓ).toNNReal = sF := Real.toNNReal_of_nonneg hsF0
    rw [e]
    exact ⟨h1, h2 sF le_rfl⟩
  have hg₀U : ∀ ω j, IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
      (M8.param E ℓ j) (g₀ ω j) := by
    intro ω j
    rw [hs₀', ← hs₀]
    exact huU j ⟨_, hHerm What s₀ ω⟩
  have hη0 : M8.eta ℓ 0 = ℓ ^ (-2 : ℝ) := by rw [M8.eta, pow_zero, one_mul]
  have hmsc := msc_bounds (A := A) (x := √(M8.finTime ℓ) * E) (η := M8.eta ℓ 0) hA2 hE'.2 (hη0 ▸ hsq0)
    (hη0 ▸ hsq4.trans (by norm_num)) (z := M8.param E ℓ 0) rfl
  have hR1 : (M8.nObs M Θ cbox : ℝ) = nobs := rfl
  have hBound : Cs * M8.radius ℓin ^ (8 : ℕ) * (M8.nObs M Θ cbox : ℝ) ^ (5 : ℕ) ≤
      ℓin ^ (10 : ℕ) * (nobs : ℝ) ^ 5 / 10 := by
    rw [hR1]
    have h1 : Cs * M8.radius ℓin ^ (8 : ℕ) ≤ 1 / 10 * ℓin ^ (10 : ℕ) := (div_le_iff₀ (pow_pos hℓin0 _)).1 hCs
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
    ring
  have hB3' : P' {ω | ¬ (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ M8.IsReachedRight S (cellAverage 𝒢') C qn μ₀
        μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) (g₀ ω) s'),
      ((M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s') s' - Ytilde ω s').rank : ℝ)) ≤
        Θ * ℓin ^ (20050 : ℝ)} ≤ ENNReal.ofReal (1 / 10) :=
    le_trans hB3 (ENNReal.ofReal_le_ofReal hCr)
  obtain ⟨ω, hωF, hgood⟩ := good_sample hstab hclip hc0 hc1 hbox hc hdeg hM0 (P' := P') hP'F (W := W) (What := What)
    (sF := sF) (𝒬 := cellAverage 𝒢') (Cpr := C) (qin := qn) (μ₀ := μ₀) (μ := μ) (E := E) (ℓ := ℓ) (ℓin := ℓin) (κ := κ)
    (C₁ := C₁) (r := Θ * ℓin ^ (20050 : ℝ)) (Λobs := Λobs) (n := nobs) (qpol := qpol) (qStar := qStar)
    (Hdot := fun ω u => Hdot u ω) (Ytilde := Ytilde) (g₀ := g₀) (small := small)
    (B := Cs * M8.radius ℓin ^ (8 : ℕ) * (M8.nObs M Θ cbox : ℝ) ^ (5 : ℕ)) hsF hC0.le (Nat.cast_nonneg _) hL2 hℓinℓ
    hKℓ hκ hκ1 hmsc.1 hmsc.2 hμ₀κ hdκ hd1 hn hΛobs hsub hsmall hBound hrule' hg₀U hae hB1 hB2 hB3' hB4 hB5
  exact hωF ((mem_goodSet (hHs ω)).2 hgood)

end QD.Box
