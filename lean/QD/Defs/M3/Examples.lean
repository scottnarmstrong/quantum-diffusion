module

public import QD.Defs.M3.Columns
public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Families
public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Examples for the definitions of §7 (`QD/Defs/M3`)

The model example, as in `QD/Defs/Setting/Examples.lean`: on a cube `Λ` with one orbital, the walk `S = 1` (zero
conductances), time `s = 0` (`τ = 1`), `E = 0`, `η = 0` (so `h = 1`), input `H' = 0`: the trace field `g = i = msc(0 + i0)` is the
positive branch, `G = i·1`, `X⁺ = 1 = K⁺`, `X⁺⁺ = -1 = K⁺⁺`. It satisfies (7.2) with `n = 1`, `L = 2`, `R = 1`, `ε₂ = 0`,
the fourth-power hypothesis with `υ = h = 1` (one site), and the displacement hypotheses at order zero.

Increments (`QD/Defs/M3/Increments.lean`), weak: the zero process is the increment of the zero resolvent over any group (its
noise and drift vanish), and `Δᵢ = 0` for the zero solution; nondegenerate examples need a Brownian motion, whose existence is the
background statement `QD.Background.BrownianFamilyExists.Stmt`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M3

/-! ### Matrix facts -/

section Facts

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem smul_one_inv' (a : ℂ) : (a • (1 : Matrix σ σ ℂ))⁻¹ = a⁻¹ • 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ ha, one_smul])

omit [Fintype σ] in
private theorem cplx_one' : cplx (1 : Matrix σ σ ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype σ] in
private theorem twoRes_smul_one' (a b : ℂ) :
    twoRes (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) (b • 1) = (a * b) • 1 := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp [twoRes]
  · simp [twoRes, h, h.symm]

omit [Fintype σ] in
private theorem block_smul_one' (a : ℂ) (x y : σ) :
    block (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) x y = if x = y then a • 1 else 0 := by
  ext i j
  split_ifs with h <;> simp [block, h, Subsingleton.elim i j]

private theorem matOpNorm_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] (a : ℂ) :
    matOpNorm (a • (1 : Matrix n n ℂ)) ≤ ‖a‖ := by
  simp only [matOpNorm, map_smul, map_one, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le

private theorem walkKernel_one_zero' (m₁ m₂ : ℂ) : walkKernel (1 : Matrix σ σ ℝ) 0 m₁ m₂ = (m₁ * m₂) • 1 := by
  simp [walkKernel, walkLambda, smul_one_inv']

end Facts

private theorem heightLength_one_zero : heightLength 1 0 = 1 := by simp [heightLength]

/-! ### Columns -/

/-- The first coordinate vector of `ℂ¹` is a unit vector. -/
example : IsUnitVec (fun _ : Fin 1 => (1 : ℂ)) := by simp [IsUnitVec, euclidNormSq]

private theorem columnWeight_smul_one {Λ : Finset (Fin 3 → ℤ)} (a : ℂ) (x₀ x : Λ) (ψ : Fin 1 → ℂ) :
    columnWeight (a • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) x₀ ψ x = if x = x₀ then ‖a‖ ^ 2 * euclidNormSq ψ else 0 := by
  rw [columnWeight, block_smul_one']
  split_ifs
  · simp [euclidNormSq, Matrix.smul_mulVec, mul_pow]
  · simp [euclidNormSq]

/-- For `G = i·1`, the column through a unit vector at `x₀` has the weight `1` at `x₀` and `0` elsewhere. -/
example {Λ : Finset (Fin 3 → ℤ)} (x₀ : Λ) :
    columnWeight (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) x₀ (fun _ => 1) x₀ = 1 := by
  rw [columnWeight_smul_one]; simp [euclidNormSq]

/-- On one site, `G = i·1` satisfies (7.1) with `υ = h = 1`: `‖p‖₂ = 1`. -/
example : FourthPowerHyp 1 1 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) := by
  intro G' hG' x₀ ψ hψ
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ G' = a • 1 := by
    rcases hG' with rfl | hG'
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨star Complex.I, by simp, by
        rw [Set.mem_singleton_iff.1 hG', Matrix.conjTranspose_smul, Matrix.conjTranspose_one]⟩
  have hψ' : euclidNormSq ψ = 1 := hψ
  have hx : ∀ x : ({0} : Finset (Fin 3 → ℤ)), x = x₀ := fun x => Subsingleton.elim _ _
  simp [columnWeight_smul_one, hx, ha, hψ']

example (L : ℝ) : lengthR L 1 = L := by simp [lengthR]

/-- Weak example (the zero matrix): `‖0‖_{2,1} = 0`. -/
example : normSchattenM 1 2 (0 : Matrix Unit Unit ℂ) = 0 := by
  have h : (Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix Unit Unit ℂ)).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).2 (by simp)
  simp only [normSchattenM]
  rw [h]
  simp

/-! ### Data -/

/-- The model example satisfies (7.2) with `n = 1`, `L = 2`, `R = 1`, `ε₂ = 0`, at `s = 0`, `η = 0`, `m = i`. -/
example {Λ : Finset (Fin 3 → ℤ)} :
    DataBounds (1 : Matrix Λ Λ ℝ) 0 0 Complex.I 1 2 1 0 (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ))
      (fun _ => Complex.I) := by
  have hlog : Real.log ((1 : ℕ) + (1 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
  refine ⟨hlog, by simp [heightLength], fun x y => ?_, fun x => by simp, ?_, ?_⟩
  · rw [block_smul_one']
    split_ifs
    · simpa using matOpNorm_smul_one_le (n := Fin 1) Complex.I
    · simp [matOpNorm]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one']
    refine (matOpNorm_smul_one_le _).trans ?_
    simp [heightLength]
  · rw [twoRes_smul_one', walkKernel_one_zero']
    simp [matOpNorm]

example (C R w υ : ℝ) : incrementBound C R w υ = C * R ^ 2000 * (√(w * υ) + υ) := rfl

/-- Order zero: the split coefficients of `k = 0` sum to `1`. -/
private theorem splitSum_zero : SplitSumBound (fun _ => 1) 2 0 := by
  intro k hk
  have hk0 : k = 0 := by
    funext i
    have : k i ≤ multiIndexAbs k := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    simpa using this.trans hk
  subst hk0
  have hI : Finset.Iic (0 : Fin 3 → ℕ) = {0} := Finset.Iic_bot
  have hs : (0 : Fin 3 → ℕ) - 0 = 0 := funext fun _ => rfl
  rw [hI, Finset.sum_singleton, hs, hI, Finset.sum_singleton, hs]
  simp [splitCoeff, multiIndexFact]

example : SplitSumBound (fun _ => 1) 2 0 := splitSum_zero

/-- The model example satisfies the displacement hypotheses at order zero (`q_max = 0`, `𝖿 = 1`), with `C_q = 2`, `R = h = 1`,
`υ = 1`. -/
example {Λ : Finset (Fin 3 → ℤ)} :
    DisplacedHyp 2 1 1 1 1 (fun _ => 1) 0 (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) := by
  refine ⟨⟨fun _ => one_pos, rfl⟩, fun h => absurd h (by norm_num), splitSum_zero, le_rfl, by norm_num, ?_⟩
  intro G' hG' k hk
  have hk0 : k = 0 := by
    funext i
    have : k i ≤ multiIndexAbs k := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    simpa using this.trans hk
  subst hk0
  have hD : ∀ Z : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ, orbDisplaceNorm (fun _ => 1) 0 Z = Z := by
    intro Z; ext p q; simp [orbDisplaceNorm, orbDisplace, displacementMonomial]
  have hnorm : matOpNorm G' ≤ 1 := by
    rcases hG' with rfl | hG'
    · simpa using matOpNorm_smul_one_le (n := Λ × Fin 1) Complex.I
    · rw [Set.mem_singleton_iff.1 hG', Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simpa using matOpNorm_smul_one_le (n := Λ × Fin 1) (star Complex.I)
  have hP : ∀ x : Λ, matOpNorm (siteProj 1 x) ≤ 1 := by
    intro x
    have hidem : siteProj 1 x * siteProj 1 x = siteProj 1 x := by
      rw [siteProj, Matrix.diagonal_mul_diagonal]; congr 1; funext p; split_ifs <;> simp
    have hherm : star (siteProj 1 x) = siteProj 1 x := by
      rw [Matrix.star_eq_conjTranspose, siteProj, Matrix.diagonal_conjTranspose]; congr 1; funext p
      split_ifs <;> simp_all
    simp only [matOpNorm]
    refine IsStarProjection.norm_le _ ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, hidem]
    · rw [IsSelfAdjoint, ← map_star, hherm]
  rw [hD]
  refine ⟨by norm_num; linarith, fun x => ?_⟩
  have h1 : matOpNorm (siteProj 1 x * G') ≤ 1 := by
    simp only [matOpNorm, map_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hP x) hnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h2 : matOpNorm (G' * siteProj 1 x) ≤ 1 := by
    simp only [matOpNorm, map_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul hnorm (hP x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  norm_num; linarith

/-! ### Drifts over a set of roots -/

section Drift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (s : ℝ) (G G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
  (b : Root Λ)

/-- Over one root, `Υ⁰` is `Υ⁰_b`. -/
example : upsilonZeroOn S s G {b} = upsilonZero S s G b := by simp [upsilonZeroOn]

/-- Over one root, `g_d` is `f^dr_b`. -/
example : traceDriftOn S s G {b} = rootTraceDrift S s G b := by simp [traceDriftOn, upsilonZeroOn, rootTraceDrift]

/-- Over one root, `Υ` is `Υ_b`. -/
example : upsilonOn S s G {b} = upsilon S s G b := by
  simp [upsilonOn, upsilonZeroOn, traceDriftOn, upsilon, rootTraceDrift]

/-- Over one root, `𝒲` is `𝒲_b`. -/
example : resolventDriftOn S s G {b} = rootDrift S s G b := by
  simp [resolventDriftOn, upsilonOn, upsilonZeroOn, traceDriftOn, rootDrift, upsilon, rootTraceDrift]

private theorem twoRes_neg_neg (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes (-A) (-B) = twoRes A B := by
  ext x y; simp [twoRes]

/-- Over one root, the residual drift is `Ψ_b` plus the omitted product of the unmodified directions, minus `X S_b X`
(§7.3: these two cancel by the covariance, a claim). -/
example : residualDrift S s G₁ G₂ {b} = pairRootDrift S s G₁ G₂ b +
    (∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b), twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂)) -
      twoRes G₁ G₂ * cplx (rootMatrix S b) * twoRes G₁ G₂ := by
  simp only [residualDrift, pairDriftOn, resolventNoise, pairRootDrift, Finset.sum_singleton, twoRes_neg_neg]
  rw [resolventDriftOn, resolventDriftOn, upsilonOn, upsilonOn, upsilonZeroOn, upsilonZeroOn, traceDriftOn, traceDriftOn,
    upsilonZeroOn, upsilonZeroOn]
  simp only [Finset.sum_singleton, rootDrift, upsilon, rootTraceDrift, Finset.sum_sub_distrib]
  abel

/-- `Φ(f)` with identity resolvents is `diag(f)`. -/
example (f : Λ → ℂ) : productPhi (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 1 f = orbDiag f := by simp [productPhi]

/-- With `X⁺ = 1` at one upper parameter, `u_f = 2|f|`. -/
example (f : Λ → ℂ) (x : Λ) : uWeight {0} (fun _ => (1 : Matrix Λ Λ ℂ)) f x = 2 * ‖f x‖ := by
  simp [uWeight]; ring

/-- With `X⁺ = 1`, `b_f = fᵗf` and `𝖰_f = 2 h⁻² ‖f‖²`: for `f = 𝟙` on one site, `b_f = 1` and `𝖰_f = 2` at `h = 1`. -/
example : boxMass (1 : Matrix (({0} : Finset (Fin 3 → ℤ))) _ ℂ) (fun _ => 1) = 1 := by
  simp [boxMass, dotProduct]

example : boxQ 1 (1 : Matrix (({0} : Finset (Fin 3 → ℤ))) _ ℂ) (fun _ => 1) = 2 := by
  simp [boxQ, euclidNormSq]; norm_num

end Drift

/-! ### Families -/

/-- At `h = h(s_J) = J = 1`, `h_d = max(C, 1)`. -/
example (a : ℝ) : familyLength 2 a 1 1 1 = 2 := by simp [familyLength]

example : familyDenominators 2 3 = 8 := by norm_num [familyDenominators]

/-- At `L = h̃ = 1` and `q_* = 0`, `γ₂ = (2!)² = 4`. -/
example : jumpDenominators 1 1 0 2 = 4 := by norm_num [jumpDenominators]

example : baseLengthExp = 1 / 10 ^ 8 := rfl
example : furtherLengthExp = 8 := rfl

/-! ### Band approximations, cells, cutoff, damping time -/

section Band

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The identity has range `0`, hence a band approximation of width `0` to accuracy `0`. -/
example : HasSiteBandApprox 0 0 (1 : Matrix Λ Λ ℂ) := by
  refine ⟨1, fun x y hxy => ?_, by simp [matOpNorm]⟩
  have : x ≠ y := by rintro rfl; simp [supDist] at hxy
  simp [this]

example : HasOrbBandApprox 0 0 (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  refine ⟨1, fun x y hxy => ?_, by simp [matOpNorm]⟩
  have : x ≠ y := by rintro rfl; simp [supDist] at hxy
  ext a b; simp [block, this]

example : HasBlockSumBandApprox 0 0 (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  have h0 : ∀ x y : Λ, block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := fun x y => by ext; simp [block]
  refine ⟨1, fun x y hxy => ?_, fun x => by simp [h0, matOpNorm], fun y => by simp [h0, matOpNorm]⟩
  have : x ≠ y := by rintro rfl; simp [supDist] at hxy
  ext a b; simp [block, this]

/-- The cell `{0, e₀}` has `ℓ^∞` diameter `1`. -/
example : gridDiameter (Finpartition.indiscrete (by simp : ({0, coordVec 0} : Finset (Fin 3 → ℤ)) ≠ ⊥)) = 1 := by
  decide

/-- A smooth cutoff of the unit cube: the product of three one-dimensional bumps. -/
example : ∃ χ : (Fin 3 → ℝ) → ℝ, IsCubeCutoff χ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun v => ∏ i, φ (v i), ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact contDiff_prod fun i _ => φ.contDiff.comp (contDiff_apply ℝ ℝ i)
  · refine Finset.prod_eq_one fun i _ => φ.one_of_mem_closedBall ?_
    simpa [Real.dist_eq] using (norm_le_pi_norm v i).trans hv
  · obtain ⟨i, hi⟩ : ∃ i, 2 < ‖v i‖ := by
      by_contra h
      push Not at h
      exact absurd ((pi_norm_le_iff_of_nonneg (by norm_num)).2 h) (not_le.2 hv)
    refine Finset.prod_eq_zero (Finset.mem_univ i) (φ.zero_of_le_dist ?_)
    simpa [Real.dist_eq] using hi.le

example (n' : ℝ) (Y : Matrix Λ Λ ℂ) : siteCutoff (fun _ => 1) n' Y = Y := by
  ext x y; simp [siteCutoff]

example : dampingTime (fun _ => 1) 0 1 = 1 := by simp [dampingTime]

end Band

/-! ### Increments (weak: zero processes) -/

section Increments

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem isItoIntegral_zero' {m n : Type*} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) :
    IsItoIntegral P ℱ W (fun _ _ _ => (0 : Matrix m n ℂ)) (fun _ _ => 0) := by
  intro ℓ
  have h0 : IsContLocalMartingale P ℱ (fun _ _ => (0 : ℝ)) :=
    ⟨ae_of_all _ fun _ => continuous_const, _, ae_of_all _ fun _ _ => rfl, Locally.of_prop (martingale_zero ℝ ℱ P)⟩
  refine ⟨fun _ => by simpa using isStronglyProgressive_const ℱ (0 : ℝ), ae_of_all _ fun _ _ _ => by simp,
    by simpa using stronglyAdapted_const ℱ (0 : ℝ), ae_of_all _ fun _ => by simp, by simpa using h0, ?_, fun _ => ?_⟩ <;>
    simpa [timeIntegral] using h0

/-- Weak: the zero process is the increment of the zero resolvent over any group of roots, up to any time `σ`. -/
example (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ)
    (𝒮 : Finset (Root Λ)) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) :
    IsResolventIncrement P ℱ W S 𝒮 sIn σ (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, ?_, fun t ω _ => ?_⟩
  · simpa [resolventNoise] using isItoIntegral_zero' (m := Λ × Fin M) (n := Λ × Fin M) P ℱ W
  · ext a b
    simp [matTimeIntegral, timeIntegral, resolventDriftOn]

private theorem twoRes_zero_left' (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes 0 Z = 0 := by
  ext; simp [twoRes]

/-- Weak: the zero process is the increment of `X = 𝒳(0, 0)` over any group of roots, up to any time `σ`. -/
example (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ)
    (𝒮 : Finset (Root Λ)) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) :
    IsPairIncrement P ℱ W S 𝒮 sIn σ (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, ?_, fun t ω _ => ?_⟩
  · simpa [pairNoise, resolventNoise, twoRes_zero_left'] using isItoIntegral_zero' (m := Λ) (n := Λ) P ℱ W
  · ext a b
    simp [matTimeIntegral, timeIntegral, pairDriftOn, resolventDriftOn, resolventNoise, twoRes_zero_left']

/-- Weak: `Y = 0` solves the damped equation for `X = 𝒳(0, 0)`, on the stopped interval of any `σ`. -/
example (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ) (η : ℝ)
    (i : Fin 3) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) :
    IsDampedMoment P ℱ W S η i sIn σ (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, ?_, fun t ω _ => ?_⟩
  · have hD : siteDisplace (Pi.single i 200) (0 : Matrix Λ Λ ℂ) = 0 := by ext; simp [siteDisplace]
    simpa [pairNoise, resolventNoise, twoRes_zero_left', hD] using isItoIntegral_zero' (m := Λ) (n := Λ) P ℱ W
  · have hD : siteDisplace (Pi.single i 200) (0 : Matrix Λ Λ ℂ) = 0 := by ext; simp [siteDisplace]
    ext a b
    simp [matTimeIntegral, timeIntegral, residualDrift, pairDriftOn, resolventDriftOn, resolventNoise, twoRes_zero_left', hD]

/-- Weak: `Δᵢ = 0` for the zero solution. -/
example (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (ω : Ω) : dampedSup (Λ := Λ) (fun _ _ => 0) sIn σ ω = 0 := by
  simp [dampedSup, matOpNorm]

end Increments

end QD.M3
