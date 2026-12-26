module

public import QD.Proofs.Propagation.ConstInputs
public import QD.Proofs.Propagation.Exponents
public import QD.Lib.BranchRegularity.Margin

/-!
# Proposition 11.1: the constants of the statement

§11.1. The constants of the statement, chosen in its order from
the inputs (`QD.Propagation.ConstInputs`): `C_dist` (from Proposition 5.9, the lemmas of §5 and the bulk margin), `q*₀`, `C_d⁰`,
`μ₀`, `C_fam⁰`, then `C`, `δ`, `M₁` and `M₀`, `J₀`; and the two internal thresholds of the common stop, `ε₂` (below the thresholds
of Proposition 11.5 at `ν₀' = 10⁻¹⁶` without further families, of Proposition 8.11, of Lemma 7.12 and `M3MomentconsClaim`, below
a quarter of the bulk margin and below `(2C₂₀₀)^{-200}`; `J₀ ≥ 4C₂₀₀`) and the distance threshold `ε_d` (below `ε₂`, half the radius of Proposition 5.9, `1/256`, half the
bulk margin and `C_bulk/4` times the least radius of §5, so that `ε_d + ε_d/v_* ≤ c₀/2`). `μ₀` is small compared with `ε_d` (§11.2).
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

/-- `C_dist`. -/
noncomputable def cDist (hy : Hyps) (B : Base) : ℝ := 4 * cAll hy B * (1 + (bulkC B)⁻¹)

lemma cDist_pos (hy : Hyps) (B : Base) : 0 < cDist hy B := by
  have := one_le_cAll hy B
  have := bulkC_pos B
  unfold cDist
  positivity

/-- `q*₀`. -/
noncomputable def qStar0 (hy : Hyps) (B : Base) : ℕ := max (ciQ hy B) (persistQ hy B)

/-- `C_d⁰`: above `C_d⁰` of Lemma 11.2 and `C_fam⁰(q_*)` of Proposition 8.11 (which needs `C_fam⁰(q_*) ≤ C_d`). -/
noncomputable def cd0 (hy : Hyps) (B : Base) (qStar : ℕ) : ℝ := max (ciCd0 hy B qStar) (persistCfam hy B qStar)

lemma persistCfam_le_cd0 (hy : Hyps) (B : Base) (qStar : ℕ) : persistCfam hy B qStar ≤ cd0 hy B qStar :=
  le_max_right _ _

/-- `C₂₀₀` of `M3MomentconsClaim` at `C₀ = 1` (Step 2 needs `ε₂ ≤ (2C₂₀₀)^{-200}` and `J ≥ 4C₂₀₀`, proof of
Proposition 11.1). -/
noncomputable def mcC200 (hy : Hyps) (B : Base) : ℝ :=
  (hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose

lemma mcC200_pos (hy : Hyps) (B : Base) : 0 < mcC200 hy B :=
  (hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.1

/-- The threshold `ε₂` of the common stop. -/
noncomputable def εStop (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  min (bulkC B / 4) (min (persistEps hy B) (min (momentEps hy B) (min (mcEps hy B)
    (min (fcEps hy B qStar Cd) ((2 * mcC200 hy B) ^ (-200 : ℝ))))))

/-- The distance threshold `ε_d` of the common stop. -/
noncomputable def εDist (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  min (εStop hy B qStar Cd) (min (contR0 hy B / 2) (min (1 / 256) (min (bulkC B / 2) (cSmall hy B * bulkC B / 4))))

/-- `μ₀`. -/
noncomputable def mu0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  min 1 (min (ciMu0 hy B qStar Cd) (εDist hy B qStar Cd / (2 * (cDist hy B + 1))))

/-- `C_fam⁰`. -/
noncomputable def cfam0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℕ → ℝ :=
  fun q => max (persistCfam hy B q) (ciCfam hy B qStar Cd q)

/-- The constant `C` of the conclusions. -/
noncomputable def cBig (hy : Hyps) (B : Base) (_qStar : ℕ) (_Cd _ν₀ : ℝ) : ℝ :=
  7 + 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹)

/-- The error `ε` rounded down to the grid `1/(k+1)`: the errors `δ` at which `M3MomentconsClaim` (b) is used then form
a
countable set, so that its almost sure events can be intersected over all `ε > 0` of the `o_M(1)` clause. -/
noncomputable def epsGrid (ε : ℝ) : ℝ := 1 / ((⌊1 / ε⌋₊ : ℝ) + 1)

lemma epsGrid_pos (ε : ℝ) : 0 < epsGrid ε := by
  unfold epsGrid
  positivity

lemma epsGrid_le {ε : ℝ} (hε : 0 < ε) : epsGrid ε ≤ ε := by
  unfold epsGrid
  have h := Nat.lt_floor_add_one (1 / ε)
  rw [div_le_iff₀ (by positivity)]
  have e : ε * (1 / ε) = 1 := by field_simp
  nlinarith

lemma epsGrid_eq (ε : ℝ) : ∃ k : ℕ, epsGrid ε = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩

/-- The bound on Step 1's `ε₂ = C(μ + J^{-0.1})` that the `o_M(1)` clause needs at the error `ε`: below `ε₂'` of
`M3MomentconsClaim` (b) at `δ = epsGrid ε / 2 ≤ ε/2`, below `ε₂₀` of Lemma 7.12, and below `(ε/(20 C₂₀₀'))^{200}` with `C₂₀₀'` of
Lemma 7.12, so that its `C₂₀₀' ε₂^{1/200} ≤ ε/20` (`BadFin.lean`, the `o_M(1)` part). -/
noncomputable def omEps (hy : Hyps) (B : Base) (ε : ℝ) : ℝ :=
  min (mcEps2 hy B (epsGrid ε / 2)) (min (momentEps hy B) ((ε / (20 * momC200 hy B)) ^ (200 : ℝ)))

/-- `δ` of the `o_M(1)` clause. -/
noncomputable def deltaFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ → ℝ :=
  fun ε => omEps hy B ε / (4 * (cDist hy B + cBig hy B qStar Cd 0 + 1))

/-- `M₁` of the `o_M(1)` clause. -/
noncomputable def mOneFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ → ℝ :=
  fun ε => max (2 * mcH0 hy B (epsGrid ε / 2)) (max (2 * (mcDelta hy B (epsGrid ε / 2))⁻¹ ^ (5 : ℕ))
    (max ((4 * (cDist hy B + cBig hy B qStar Cd 0 + 1) / omEps hy B ε) ^ (10 : ℕ)) (3 / ε)))

/-- `M₀`. -/
noncomputable def mZero (_hy : Hyps) (_B : Base) (_qStar : ℕ) (_Cd : ℝ) (_q₀ : ℕ) (_further : List (ℕ × ℝ)) (_ν₀ : ℝ) :
    ℝ :=
  1

/-! ### The facts on `ε₂`, `ε_d`, `μ₀` -/

lemma εStop_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 < εStop hy B qStar Cd :=
  lt_min (by have := bulkC_pos B; positivity) (lt_min (persistEps_pos hy B) (lt_min (momentEps_pos hy B)
    (lt_min (mcEps_pos hy B) (lt_min (fcEps_pos hy B qStar Cd) (by have := mcC200_pos hy B; positivity)))))

/-- `ε₂ ≥ 0`. -/
lemma εStop_nonneg (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 ≤ εStop hy B qStar Cd :=
  (εStop_pos hy B qStar Cd).le

lemma εStop_le_bulkC (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ bulkC B / 4 := min_le_left _ _

lemma εStop_le_quarter (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ 1 / 4 := by
  have := εStop_le_bulkC hy B qStar Cd
  have := bulkC_le B
  linarith

/-- The margin `2ε₂ < δ` of `isClosed_stopSet`, with `δ = bulkC B`. -/
lemma two_mul_εStop_lt_bulkC (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 2 * εStop hy B qStar Cd < bulkC B := by
  have := εStop_le_bulkC hy B qStar Cd
  have := bulkC_pos B
  linarith

/-- `ε₂ ≤ ε₂₀` of Proposition 8.11. -/
lemma εStop_le_persistEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ persistEps hy B :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `ε₂ ≤ ε₂₀` of Lemma 7.12 (`C₀ = 1`). -/
lemma εStop_le_momentEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ momentEps hy B :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- `ε₂ ≤ ε₂₀` of `M3MomentconsClaim` (`C₀ = 1`). -/
lemma εStop_le_mcEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ mcEps hy B :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

lemma εStop_le_fcEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εStop hy B qStar Cd ≤ fcEps hy B qStar Cd :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))))

/-- `ε₂ ≤ (2C₂₀₀)^{-200}` (Step 2, `ε₃ ≤ 1`). -/
lemma εStop_le_mc200 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) :
    εStop hy B qStar Cd ≤ (2 * mcC200 hy B) ^ (-200 : ℝ) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))))

/-- `ε₂ ≤ ε₂₀` of Proposition 11.5 (no further families, `ν₀' = 10^{-16}`). -/
lemma εStop_le_fc (hy : Hyps) (B : Base) {qStar : ℕ} {Cd : ℝ} (h : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd) :
    εStop hy B qStar Cd ≤ (hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar h.1 Cd h.2 []
      (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose := by
  have := εStop_le_fcEps hy B qStar Cd
  rwa [fcEps, dite_eq_left h] at this

lemma εDist_le_εStop (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ εStop hy B qStar Cd :=
  min_le_left _ _

lemma εDist_le_half_contR0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ contR0 hy B / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The distance threshold is below the radius of Proposition 5.9. -/
lemma εDist_le_contR0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ contR0 hy B := by
  have := εDist_le_half_contR0 hy B qStar Cd
  have := contR0_pos hy B
  linarith

/-- `ε_d ≤ 1/256` (`isClosed_stopSet`). -/
lemma εDist_le_small (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ 1 / 256 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma εDist_le_bulkC (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ bulkC B / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

/-- `ε_d ≤ c₀ C_bulk / 4`, so that `ε_d + ε_d/v_* ≤ c₀/2` where `v_* ≥ C_bulk`. -/
lemma εDist_le_cSmall_bulkC (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) :
    εDist hy B qStar Cd ≤ cSmall hy B * bulkC B / 4 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

lemma εDist_le_cSmall (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : εDist hy B qStar Cd ≤ cSmall hy B / 4 := by
  have h := εDist_le_cSmall_bulkC hy B qStar Cd
  have h1 := bulkC_le B
  have h2 := cSmall_pos hy B
  have h3 : cSmall hy B * bulkC B ≤ cSmall hy B * 1 := mul_le_mul_of_nonneg_left (by linarith only [h1]) h2.le
  linarith only [h, h3]

/-- The smallness `ε + ‖T - 1‖ ≤ c₀` of §5 from the conditions of the stop at a real parameter: `ε_d + ε_d/v ≤ c₀/2` for
`v ≥ C_bulk`, with `c₀` the least radius of §5. -/
lemma εDist_add_div_le {hy : Hyps} {B : Base} {qStar : ℕ} {Cd εd v : ℝ} (h0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd)
    (hv : bulkC B ≤ v) : εd + εd / v ≤ cSmall hy B / 2 := by
  have hb := bulkC_pos B
  have h1 := εDist_le_cSmall_bulkC hy B qStar Cd
  have h2 := εDist_le_cSmall hy B qStar Cd
  have h3 : εd / v ≤ εd / bulkC B := div_le_div_of_nonneg_left h0 hb hv
  have h4 : εd / bulkC B ≤ cSmall hy B / 4 := by
    rw [div_le_iff₀ hb]
    linarith only [hεd, h1]
  linarith only [hεd, h2, h3, h4]

lemma εDist_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 < εDist hy B qStar Cd := by
  have := contR0_pos hy B
  have := bulkC_pos B
  have := cSmall_pos hy B
  exact lt_min (εStop_pos hy B qStar Cd) (lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity)
    (by positivity))))

lemma mu0_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 < mu0 hy B qStar Cd := by
  have := εDist_pos hy B qStar Cd
  have := cDist_pos hy B
  exact lt_min one_pos (lt_min (ciMu0_pos hy B qStar Cd) (by positivity))

lemma mu0_le_one (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : mu0 hy B qStar Cd ≤ 1 := min_le_left _ _

/-- `μ₀ ≤ μ₀` of Lemma 11.2 (at the least input order). -/
lemma mu0_le_ciMu0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : mu0 hy B qStar Cd ≤ ciMu0 hy B qStar Cd :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `μ₀` is small compared with the distance threshold: `(C_dist + 1) μ₀ ≤ ε_d / 2`. -/
lemma cDist_mul_mu0_le (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) :
    (cDist hy B + 1) * mu0 hy B qStar Cd ≤ εDist hy B qStar Cd / 2 := by
  have hc := cDist_pos hy B
  have h' : mu0 hy B qStar Cd ≤ εDist hy B qStar Cd / (2 * (cDist hy B + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc (cDist hy B + 1) * mu0 hy B qStar Cd ≤ (cDist hy B + 1) * (εDist hy B qStar Cd / (2 * (cDist hy B + 1))) :=
        mul_le_mul_of_nonneg_left h' (by linarith)
    _ = εDist hy B qStar Cd / 2 := by field_simp

lemma mu0_le_εDist (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : mu0 hy B qStar Cd ≤ εDist hy B qStar Cd / 2 := by
  have h := cDist_mul_mu0_le hy B qStar Cd
  have := mu0_pos hy B qStar Cd
  have := cDist_pos hy B
  nlinarith

/-! ### The bulk margin conditions of `isClosed_stopSet` -/

lemma sq_le_of_abs_le {B : Base} {E : ℝ} (hE : |E| ≤ max |B.a| |B.b|) : E ^ 2 ≤ max |B.a| |B.b| ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg E) hE 2

lemma sq_lt_four_of_abs_le {B : Base} {E : ℝ} (hE : |E| ≤ max |B.a| |B.b|) : E ^ 2 < 4 := by
  have h1 := sq_le_of_abs_le hE
  have h2 := Standing.max_abs_lt_two (B := B)
  have h0 : 0 ≤ max |B.a| |B.b| := (abs_nonneg _).trans (le_max_left _ _)
  nlinarith

/-- The margin `1/2 + δ ≤ ‖m(E)^{-2} - 1/2‖` of `isClosed_stopSet` on `I`, with `δ = bulkC B`. -/
lemma half_add_bulkC_le {B : Base} {E : ℝ} (hE : |E| ≤ max |B.a| |B.b|) :
    1 / 2 + bulkC B ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by
  have h4 := sq_lt_four_of_abs_le hE
  have hA := sq_le_of_abs_le hE
  have hsq := QD.Lib.BranchRegularity.norm_lam_sub_half_sq h4.le
  have hb := bulkC_pos B
  have hb1 := bulkC_le B
  have hbdef : bulkC B = (4 - max |B.a| |B.b| ^ 2) / 64 := rfl
  have hn := norm_nonneg ((mscBoundary E * mscBoundary E)⁻¹ - 1 / 2)
  nlinarith

/-- `8 ε_d ≤ Im m(E)` on `I` (`isClosed_stopSet`). -/
lemma eight_mul_εDist_le {hy : Hyps} {B : Base} (qStar : ℕ) (Cd : ℝ) {E : ℝ} (hE : |E| ≤ max |B.a| |B.b|) :
    8 * εDist hy B qStar Cd ≤ (mscBoundary E).im := by
  rw [QD.Lib.BranchRegularity.mscBoundary_im]
  have h4 := sq_lt_four_of_abs_le hE
  have hA := sq_le_of_abs_le hE
  have hd := εDist_le_bulkC hy B qStar Cd
  have hbdef : bulkC B = (4 - max |B.a| |B.b| ^ 2) / 64 := rfl
  have hx : 0 ≤ 4 - E ^ 2 := by linarith
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg (4 - E ^ 2)
  -- `√x ≥ x/2` for `0 ≤ x ≤ 4`
  have hge : (4 - E ^ 2) / 2 ≤ Real.sqrt (4 - E ^ 2) := by
    have hle : Real.sqrt (4 - E ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  nlinarith

/-! ### `C` and `δ` -/

lemma cBig_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ν₀ : ℝ) : 0 < cBig hy B qStar Cd ν₀ := by
  have := one_le_cAll hy B
  have := bulkC_pos B
  have := geomK_pos
  unfold cBig
  positivity

lemma seven_le_cBig (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ν₀ : ℝ) : 7 ≤ cBig hy B qStar Cd ν₀ := by
  have := one_le_cAll hy B
  have := bulkC_pos B
  have := geomK_pos
  unfold cBig
  have : 0 ≤ 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) := by positivity
  linarith

/-- `C ≥ C_cont 2^{0.2}/(1 - 2^{-0.2})` (the equal-sign chain of Step 1). -/
lemma cont_le_cBig (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ν₀ : ℝ) :
    contC hy B * ((2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) ≤ cBig hy B qStar Cd ν₀ := by
  change contC hy B * geomK ≤ _
  have h1 := contC_add_one_le_cAll hy B
  have h2 := contC_pos hy B
  have hK := geomK_pos
  have hb := bulkC_pos B
  have hb' : 1 ≤ 1 + (bulkC B)⁻¹ := by have : 0 < (bulkC B)⁻¹ := inv_pos.2 hb; linarith
  unfold cBig
  have e1 : contC hy B * geomK ≤ cAll hy B * (geomK + 1) :=
    mul_le_mul (by linarith) (by linarith) hK.le (by linarith)
  have e2 : cAll hy B * (geomK + 1) ≤ 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) := by
    have : 0 ≤ cAll hy B * (geomK + 1) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ (bulkC B)⁻¹ := inv_nonneg.2 hb.le
    nlinarith
  linarith

/-- The products of the constants of §5 used at a real parameter. -/
lemma cAll_real (hy : Hyps) (B : Base) :
    exitC hy B * (chainC hy B + 1) ≤ cAll hy B ∧ chainC hy B + 1 ≤ cAll hy B ∧
      contC hy B + twoC hy B + 1 ≤ cAll hy B := by
  have h1 := contC_pos hy B
  have h2 := exitC_pos hy B
  have h3 := recC_pos hy B
  have h4 := twoC_pos hy B
  have h5 := chainC_pos hy B
  have e : cAll hy B = ((exitC hy B + 1) * (chainC hy B + 1)) * ((contC hy B + 1) * (twoC hy B + 1)) *
      (recC hy B + 1) := by
    unfold cAll
    ring
  have a1 : (1 : ℝ) ≤ (contC hy B + 1) * (twoC hy B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have a2 : (1 : ℝ) ≤ (exitC hy B + 1) * (chainC hy B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have a3 : (1 : ℝ) ≤ recC hy B + 1 := by linarith
  have p0 : 0 ≤ (exitC hy B + 1) * (chainC hy B + 1) := by positivity
  have p1 : (exitC hy B + 1) * (chainC hy B + 1) ≤ cAll hy B := by
    rw [e]
    exact le_mul_of_one_le_right (by positivity) a3 |>.trans' (le_mul_of_one_le_right p0 a1)
  have p2 : (contC hy B + 1) * (twoC hy B + 1) ≤ cAll hy B := by
    rw [e]
    have : (contC hy B + 1) * (twoC hy B + 1) ≤ ((exitC hy B + 1) * (chainC hy B + 1)) *
        ((contC hy B + 1) * (twoC hy B + 1)) := le_mul_of_one_le_left (by positivity) a2
    exact this.trans (le_mul_of_one_le_right (by positivity) a3)
  have q1 : exitC hy B * (chainC hy B + 1) ≤ (exitC hy B + 1) * (chainC hy B + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have q2 : chainC hy B + 1 ≤ (exitC hy B + 1) * (chainC hy B + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
  have q3 : contC hy B + twoC hy B + 1 ≤ (contC hy B + 1) * (twoC hy B + 1) := by nlinarith
  exact ⟨q1.trans p1, q2.trans p1, q3.trans p2⟩

/-- `2 C_all 2^{0.2}/(1 - 2^{-0.2}) ≤ C`. -/
lemma two_cAll_geomK_le (hy : Hyps) (B : Base) {qStar : ℕ} {Cd ν₀ C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C) :
    2 * cAll hy B * geomK ≤ C := by
  have hK := geomK_pos
  have hA := one_le_cAll hy B
  have hb : 1 ≤ 1 + (bulkC B)⁻¹ := by have : 0 < (bulkC B)⁻¹ := inv_pos.2 (bulkC_pos B); linarith
  have e2 : 2 * cAll hy B * geomK ≤ 4 * cAll hy B * (geomK + 1) := by nlinarith
  have e3 : 4 * cAll hy B * (geomK + 1) ≤ 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) :=
    le_mul_of_one_le_right (by positivity) hb
  have e4 : cBig hy B qStar Cd ν₀ = 7 + 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) := rfl
  linarith

lemma omEps_pos (hy : Hyps) (B : Base) {ε : ℝ} (hε : 0 < ε) : 0 < omEps hy B ε := by
  have := momC200_pos hy B
  exact lt_min (mcEps2_pos hy B (epsGrid ε / 2)) (lt_min (momentEps_pos hy B) (by positivity))

lemma omEps_le_mcEps2 (hy : Hyps) (B : Base) (ε : ℝ) : omEps hy B ε ≤ mcEps2 hy B (epsGrid ε / 2) :=
  min_le_left _ _

lemma omEps_le_pow (hy : Hyps) (B : Base) (ε : ℝ) : omEps hy B ε ≤ (ε / (20 * momC200 hy B)) ^ (200 : ℝ) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The `ε₂` part of `ε₃'` of Lemma 7.12: `C₂₀₀' ε₂^{1/200} ≤ ε/20` for `0 ≤ ε₂ ≤ omEps ε`. -/
lemma momC200_mul_rpow_le (hy : Hyps) (B : Base) {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x) (hx : x ≤ omEps hy B ε) :
    momC200 hy B * x ^ (1 / 200 : ℝ) ≤ ε / 20 := by
  have hC := momC200_pos hy B
  have ha : 0 ≤ ε / (20 * momC200 hy B) := by positivity
  have h1 : x ^ ((200 : ℝ)⁻¹) ≤ ((ε / (20 * momC200 hy B)) ^ (200 : ℝ)) ^ ((200 : ℝ)⁻¹) :=
    Real.rpow_le_rpow hx0 (hx.trans (omEps_le_pow hy B ε)) (by norm_num)
  rw [Real.rpow_rpow_inv ha (by norm_num)] at h1
  rw [one_div]
  calc momC200 hy B * x ^ ((200 : ℝ)⁻¹) ≤ momC200 hy B * (ε / (20 * momC200 hy B)) :=
        mul_le_mul_of_nonneg_left h1 hC.le
    _ = ε / 20 := by field_simp

lemma deltaFn_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ∀ ε, 0 < ε → 0 < deltaFn hy B qStar Cd ε := by
  intro ε hε
  have := omEps_pos hy B hε
  have := cDist_pos hy B
  have := cBig_pos hy B qStar Cd 0
  unfold deltaFn
  positivity

/-- `J^{-0.1} ≤ omEps ε / (4C)` for `J ≥ M₁ ε` (`C = C_dist + C + 1`). -/
lemma rpow_le_of_mOneFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {ε J : ℝ} (hε : 0 < ε)
    (hJ : mOneFn hy B qStar Cd ε ≤ J) :
    J ^ (-0.1 : ℝ) ≤ omEps hy B ε / (4 * (cDist hy B + cBig hy B qStar Cd 0 + 1)) := by
  have he := omEps_pos hy B hε
  have := cDist_pos hy B
  have := cBig_pos hy B qStar Cd 0
  set A := 4 * (cDist hy B + cBig hy B qStar Cd 0 + 1) with hA
  have hA0 : 0 < A := by positivity
  have hJ' : (A / omEps hy B ε) ^ (10 : ℕ) ≤ J :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans hJ
  have e1 := Real.rpow_le_rpow_of_nonpos (by positivity) hJ' (show (-0.1 : ℝ) ≤ 0 by norm_num)
  have e2 : ((A / omEps hy B ε) ^ (10 : ℕ)) ^ (-0.1 : ℝ) = omEps hy B ε / A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one, inv_div]
  linarith only [e1, e2]

lemma mcH0_le_mOneFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ε : ℝ) :
    2 * mcH0 hy B (epsGrid ε / 2) ≤ mOneFn hy B qStar Cd ε := le_max_left _ _

lemma mcDelta_le_mOneFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ε : ℝ) :
    2 * (mcDelta hy B (epsGrid ε / 2))⁻¹ ^ (5 : ℕ) ≤ mOneFn hy B qStar Cd ε :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma three_div_le_mOneFn (hy : Hyps) (B : Base) (qStar : ℕ) (Cd ε : ℝ) : 3 / ε ≤ mOneFn hy B qStar Cd ε :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Step 1's `ε₂ = (C_dist + C + 1)(μ + J^{-0.1})` is at most `omEps ε / 2` for `μ ≤ δ ε` and `J ≥ M₁ ε`. -/
lemma eps2_le_omEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {ε μ J : ℝ} (hε : 0 < ε)
    (hμ : μ ≤ deltaFn hy B qStar Cd ε) (hJ : mOneFn hy B qStar Cd ε ≤ J) :
    (cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ)) ≤ omEps hy B ε / 2 := by
  have h1 := rpow_le_of_mOneFn hy B qStar Cd hε hJ
  have := cDist_pos hy B
  have := cBig_pos hy B qStar Cd 0
  have hA0 : 0 < cDist hy B + cBig hy B qStar Cd 0 + 1 := by positivity
  have h2 : μ + J ^ (-0.1 : ℝ) ≤ 2 * (omEps hy B ε / (4 * (cDist hy B + cBig hy B qStar Cd 0 + 1))) := by
    unfold deltaFn at hμ
    linarith only [hμ, h1]
  calc (cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ))
      ≤ (cDist hy B + cBig hy B qStar Cd 0 + 1) * (2 * (omEps hy B ε / (4 * (cDist hy B + cBig hy B qStar Cd 0 + 1)))) :=
        mul_le_mul_of_nonneg_left h2 hA0.le
    _ = omEps hy B ε / 2 := by field_simp; ring

/-! ### The inputs at the constants: unfolding -/

variable {hy : Hyps} {B : Base}

/-- The hypothesis `C_d⁰ ≤ C_d` of Lemma 11.2, read at its own `C_d⁰`. -/
lemma ciCd0_le {qStar : ℕ} {Cd : ℝ} (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar)
    (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd) :
    ((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose ≤ Cd := by
  have := h'.1
  rwa [ciCd0, dite_eq_left h] at this

/-- `μ₀` of Lemma 11.2 (at `qMin q_*`) is the chosen one. -/
lemma ciMu0_of {qStar : ℕ} {Cd : ℝ} (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar)
    (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd) :
    ciMu0 hy B qStar Cd = (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose := by
  rw [ciMu0, dite_eq_left h, dite_eq_left h']

/-- `C_fam⁰` of Lemma 11.2 (at `qMin q_*`) is the chosen one. -/
lemma ciCfam_of {qStar : ℕ} {Cd : ℝ} (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar)
    (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd) :
    ciCfam hy B qStar Cd = (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose := by
  rw [ciCfam, dite_eq_left h, dite_eq_left h']

/-! ### `J₀` -/

/-- `J₀` of Proposition 11.5 at `ε₂` (no further families, `ν₀' = 10^{-16}`). -/
noncomputable def fcJ0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  if h : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd then
    ((hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar h.1 Cd h.2 []
      (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose_spec.2 (εStop hy B qStar Cd)
      (εStop_pos hy B qStar Cd) (εStop_le_fc hy B h)).choose
  else 0

lemma fcJ0_of {qStar : ℕ} {Cd : ℝ} (h : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd) :
    fcJ0 hy B qStar Cd = ((hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar h.1 Cd h.2 []
      (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose_spec.2 (εStop hy B qStar Cd)
      (εStop_pos hy B qStar Cd) (εStop_le_fc hy B h)).choose := by
  rw [fcJ0, dite_eq_left h]

/-- `L₀` of Proposition 8.11 (`C_w` of Lemma 11.2, `q_pol = 10⁹`, `C_cor = 1`). -/
noncomputable def persistL0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) : ℝ :=
  if h : persistQ hy B ≤ qStar then
    ((((hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.2 (ciCw hy B)
      (one_le_ciCw hy B)).choose_spec.2 (10 ^ 9)).choose_spec.2 1 le_rfl qStar h Cd further).choose
  else 0

lemma persistL0_of {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (h : persistQ hy B ≤ qStar) :
    persistL0 hy B qStar Cd further = ((((hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.2 (ciCw hy B)
      (one_le_ciCw hy B)).choose_spec.2 (10 ^ 9)).choose_spec.2 1 le_rfl qStar h Cd further).choose := by
  rw [persistL0, dite_eq_left h]

/-- The hypotheses of Lemma 11.2 on the further families and on `ν₀`, read at its own `C_fam⁰`. -/
lemma ci_fam {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd)
    (hf : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ ciCfam hy B qStar Cd F.1 ≤ F.2) :
    ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose F.1 ≤ F.2 := by
  rwa [ciCfam_of h h'] at hf

/-- `J₀` of Lemma 11.2 at `θ = 1/8` (at `qMin q_*`), and the threshold `(|log 4C| + 5)/c` of the path norms. -/
noncomputable def ciJ0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) : ℝ :=
  if h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar then
    if h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd then
      if hf : (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ ciCfam hy B qStar Cd F.1 ≤ F.2) ∧ 0 < ν₀ ∧
          ν₀ ≤ 10 ^ (-16 : ℝ) then
        max (((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
          hf.2.2).choose_spec.choose_spec.2.2 (1 / 8) (by norm_num)).choose
          ((|Real.log (4 * ((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
            hf.2.2).choose)| + 5) / ((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
            hf.2.2).choose_spec.choose)
      else 0
    else 0
  else 0

lemma ciJ0_of {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {ν₀ : ℝ}
    (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd)
    (hf : (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ ciCfam hy B qStar Cd F.1 ≤ F.2) ∧ 0 < ν₀ ∧ ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ciJ0 hy B qStar Cd further ν₀ =
      max (((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
          hf.2.2).choose_spec.choose_spec.2.2 (1 / 8) (by norm_num)).choose
          ((|Real.log (4 * ((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
            hf.2.2).choose)| + 5) / ((((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
      (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hf.1) ν₀ hf.2.1
            hf.2.2).choose_spec.choose) := by
  unfold ciJ0
  exact (dite_eq_left h).trans ((dite_eq_left h').trans (dite_eq_left hf))

/-- `J₀`. -/
noncomputable def jZero (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (_q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) : ℝ :=
  max ((8 : ℝ) ^ (100000 : ℕ)) (max (4 / bulkC B) (max (2 * (2 / contR0 hy B) ^ (5 : ℕ))
    (max (fcJ0 hy B qStar Cd) (max (persistL0 hy B qStar Cd further)
      (max (ciJ0 hy B qStar Cd further ν₀) (max (4 * mcC200 hy B)
        ((2 * cBig hy B qStar Cd ν₀ / εDist hy B qStar Cd) ^ (10 : ℕ))))))))

variable {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ} {further : List (ℕ × ℝ)} {ν₀ : ℝ} {J : ℝ}

/-- `J₀ ≥ 8^{100000}`. -/
lemma big_of_jZero (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) {J : ℝ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) : (8 : ℝ) ^ (100000 : ℕ) ≤ J :=
  (le_max_left _ _).trans hJ

lemma fcJ0_le_jZero : fcJ0 hy B qStar Cd ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma persistL0_le_jZero : persistL0 hy B qStar Cd further ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))))

lemma ciJ0_le_jZero : ciJ0 hy B qStar Cd further ν₀ ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))))

/-- `J₀ ≥ 4C₂₀₀` (Step 2, `ε₃ ≤ 1`). -/
lemma mc200_le_jZero : 4 * mcC200 hy B ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

/-- `J₀ ≥ (2C/ε_d)^{10}` (the contact step: `C J^{-0.1} ≤ ε_d/2`). -/
lemma cBigDist_le_jZero :
    (2 * cBig hy B qStar Cd ν₀ / εDist hy B qStar Cd) ^ (10 : ℕ) ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

/-- **`C J^{-0.1} ≤ ε_d/2` for `J ≥ J₀`** (any `ν` in `C`, which does not depend on it): the bounds
`≤ C_dist μ + C J^{-0.1}` of `clause_dist`, `clause_real` become `< ε_d` for `μ ≤ μ₀`. -/
lemma cBig_mul_rpow_le_of_jZero (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ))
    (ν₀ ν : ℝ) {J : ℝ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) :
    cBig hy B qStar Cd ν * J ^ (-0.1 : ℝ) ≤ εDist hy B qStar Cd / 2 := by
  have hC := cBig_pos hy B qStar Cd ν
  have hd := εDist_pos hy B qStar Cd
  have e0 : cBig hy B qStar Cd ν₀ = cBig hy B qStar Cd ν := rfl
  set A := 2 * cBig hy B qStar Cd ν / εDist hy B qStar Cd with hA
  have hA0 : 0 < A := by positivity
  have hJ' : A ^ (10 : ℕ) ≤ J := by
    have := cBigDist_le_jZero (hy := hy) (B := B) (qStar := qStar) (Cd := Cd) (q₀ := q₀) (further := further)
      (ν₀ := ν₀)
    rw [e0] at this
    exact this.trans hJ
  have e1 := Real.rpow_le_rpow_of_nonpos (by positivity) hJ' (show (-0.1 : ℝ) ≤ 0 by norm_num)
  have e2 : (A ^ (10 : ℕ)) ^ (-0.1 : ℝ) = εDist hy B qStar Cd / (2 * cBig hy B qStar Cd ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num [Real.rpow_neg_one, inv_div, hA]
  have e3 : J ^ (-0.1 : ℝ) ≤ εDist hy B qStar Cd / (2 * cBig hy B qStar Cd ν) := e1.trans_eq e2
  calc cBig hy B qStar Cd ν * J ^ (-0.1 : ℝ)
      ≤ cBig hy B qStar Cd ν * (εDist hy B qStar Cd / (2 * cBig hy B qStar Cd ν)) :=
        mul_le_mul_of_nonneg_left e3 hC.le
    _ = εDist hy B qStar Cd / 2 := by field_simp

lemma bulk_le_jZero : 4 / bulkC B ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma contR0_le_jZero : 2 * (2 / contR0 hy B) ^ (5 : ℕ) ≤ jZero hy B qStar Cd q₀ further ν₀ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- (11.9): `τ‖K⁺⁺‖ + ε₂ ≤ J^{-2}(4 - A²)⁻¹·64 + ε₂ ≤ 1/2` for `J ≥ J₀`. -/
lemma jac_small (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) {J : ℝ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + εStop hy B qStar Cd ≤ 1 / 2 := by
  have hb := bulkC_pos B
  have hJ8 := big_of_jZero hy B qStar Cd q₀ further ν₀ hJ
  have hJ1 : (1 : ℝ) ≤ J := le_trans (one_le_pow₀ (by norm_num)) hJ8
  have h4 : 4 / bulkC B ≤ J := bulk_le_jZero.trans hJ
  have h1 : J ^ (-2 : ℝ) ≤ J ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : J⁻¹ ≤ bulkC B / 4 := by
    have := inv_anti₀ (by positivity) h4
    rwa [inv_div] at this
  have h3 : J ^ (-2 : ℝ) * (bulkC B)⁻¹ ≤ bulkC B / 4 * (bulkC B)⁻¹ :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.2 hb.le)
  have e : bulkC B / 4 * (bulkC B)⁻¹ = 1 / 4 := by field_simp
  have := εStop_le_quarter hy B qStar Cd
  linarith

/-- The steps and the distances stay in the neighbourhood of Proposition 5.9: `(2^k h_J)^{-0.2} + ε_d ≤ R₀`. -/
lemma cont_small (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) {J : ℝ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {η : ℝ} {U : List ℂ}
    {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (k : ℕ) :
    ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εDist hy B qStar Cd ≤ contR0 hy B := by
  have hR := contR0_pos hy B
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hst.two_le
  have hη : η ≤ J ^ (-2 : ℝ) := hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have hh : J / 2 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_timeOf hJ1 hst.eta_nonneg hη
    rwa [← hst.timeJ] at this
  have hk : J / 2 ≤ (2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η := by
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hA : (2 / contR0 hy B) ^ (5 : ℕ) ≤ J / 2 := by
    have := contR0_le_jZero (hy := hy) (B := B) (qStar := qStar) (Cd := Cd) (q₀ := q₀) (further := further)
      (ν₀ := ν₀)
    linarith
  have hApos : 0 < (2 / contR0 hy B) ^ (5 : ℕ) := by positivity
  have e1 := Real.rpow_le_rpow_of_nonpos (by linarith) hk (show -(0.2 : ℝ) ≤ 0 by norm_num)
  have e2 := Real.rpow_le_rpow_of_nonpos hApos hA (show -(0.2 : ℝ) ≤ 0 by norm_num)
  have e3 : ((2 / contR0 hy B) ^ (5 : ℕ)) ^ (-(0.2 : ℝ)) = contR0 hy B / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one, inv_div]
  have := εDist_le_half_contR0 hy B qStar Cd
  linarith

end QD.Propagation
