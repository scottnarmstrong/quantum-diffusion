module

public import QD.Defs.Setting.Numbers
public import QD.Defs.Setting.Lengths
public import QD.Defs.Setting.Inputs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Diffusion

/-!
# Examples for the definitions of §3 (`QD/Defs/Setting`)

Each definition of `QD/Defs/Setting` is exhibited on a small object.

* The numbers of Table 1 by their values; the lengths at `M = 0` (where `J₀ = exp 0 = 1`) and at `J = 1`.
* A grid of level `j` with `ℓ_J = 1` on the one-site cube `cube 0 1 = {(1,1,1)}`, and a datum on it.
* **The regular and good input.** On any cube `Λ` with one orbital, the walk with zero conductances (`S = 1`), `J = 1` (so `τ = 1`,
  `s_J = 0`), `E = 0`, `H' = 0`: the trace field `g = i = msc(0+i0)` is the positive branch, with `G = i`, `X⁺ = 1 = K⁺`,
  `X⁺⁺ = -1 = K⁺⁺`, `T⁰ = 1`, `𝒞⁰ = 0 = 𝒰⁰`. Then `H' = 0` is regular with error bounds `(1, 1)` (any `C_G`, `ν₀`, `γ₃`;
  `C_pr = q₀ = C_emp = 1`) and good for the empty list of parameters. `J = 1` is not a length `J_j(M)` for `M ≥ 1`.
* **At level `0`** (`M = 1`, `J = e`, `τ = e^{-2}`), on the one-site cube with the one-cell grid and any field: `g = iJ` is the
  positive branch, `T⁰ = J`, `𝒞⁰ = 𝒰⁰ = 0`, and `H' = 0` satisfies `RegularAtLevel`/`GoodAtLevel` (`Z = []`) with `ν₀ = 2`,
  `C_pr = q₀ = 1`, `C_emp = 3`, `(𝖺, 𝖾) = (2, 1)`: outside the paper's ranges, where no small example exists.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD

/-! ### Numbers -/

example : Numbers.lengthExp = 0.9 := rfl
example : Numbers.minSideExp = 90 := rfl
example : Numbers.cellExp = 0.6 := rfl
example : Numbers.paramExp = 10 := rfl
example : Numbers.excessExp = 1000 := rfl
example : Numbers.displacementPower = 200 := rfl
example : Numbers.displacementBound = 1 / 5 := rfl
example : Numbers.sameSignExp = 0.43 := rfl
example : Numbers.initialErrorExp = 0.46 := rfl
example : Numbers.densityBoundExp = 0.45 := rfl
example : Numbers.formBoundExp = 0.41 := rfl
example : Numbers.flowIncrementExp = 0.1 := rfl
example : Numbers.removalIncrementExp = 0.0001 := rfl
example : Numbers.gluingIncrementExp = 0.47 := rfl
example : Numbers.mixedFormExp = 4 := rfl

/-! ### Lengths -/

private theorem lengthJ_zero_zero (B : ℝ) : lengthJ 0 B 0 = 1 := by
  simp [lengthJ, Numbers.lengthExp, Real.zero_rpow (show (0.9 : ℝ) ≠ 0 by norm_num)]

private theorem tauOf_one : tauOf 1 = 1 := by simp [tauOf]

private theorem timeOf_one : timeOf 1 = 0 := by simp [timeOf]

private theorem ellOf_one : ellOf 1 = 1 := by simp [ellOf]

/-- `J₀ = exp(M^{0.9}) = 1` at `M = 0`, and `J_{j+1} = J_j^B`. -/
example (B : ℝ) : lengthJ 0 B 0 = 1 := lengthJ_zero_zero B
example (M : ℕ) (B : ℝ) (j : ℕ) : lengthJ M B (j + 1) = lengthJ M B j ^ B := rfl
example : tauOf 1 = 1 := tauOf_one
example : timeOf 1 = 0 := timeOf_one
example : ellOf 1 = 1 := ellOf_one

/-- The one-site cube `cube 0 1 = {(1,1,1)}`. -/
private theorem cube_zero_one : cube 0 1 = {fun _ => 1} := by
  rw [cube, box, Pi.Icc_eq]
  simp

private theorem cube_zero_one_ne : cube 0 1 ≠ ⊥ := by
  rw [cube_zero_one]; exact Finset.singleton_ne_empty _

/-- The grid with one cell on the one-site cube. -/
private noncomputable def exampleGrid : Finpartition (cube 0 1) :=
  Finpartition.indiscrete cube_zero_one_ne

/-- The one-cell grid on the one-site cube is a grid of level `j` when `ℓ_J = 1`. -/
example : IsGridOfLevel 1 (cube 0 1) exampleGrid := by
  refine ⟨0, 1, rfl, fun i => Finpartition.indiscrete (by simp), ?_, ?_⟩
  · intro i I hI
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hI
    subst hI
    exact ⟨⟨_, _, rfl⟩, by simp, by simp⟩
  · simp only [exampleGrid, Finpartition.indiscrete_parts, Fintype.piFinset_singleton, Finset.image_singleton]
    rw [cube, box, Pi.Icc_eq]

example : bBulk ∅ = 1 := by simp [bBulk]
example : intervalSym ∅ = Set.Icc (-1) 1 := by simp [intervalSym, bBulk]
example (M : ℕ) (B : ℝ) (j : ℕ) : bulkEnlargement M B 0 j = 0 := by simp [bulkEnlargement]
example (M : ℕ) (B : ℝ) (j : ℕ) : intervalJ ∅ M B 0 j = Set.Icc (-1) 1 := by
  simp [intervalJ, bBulk, bulkEnlargement]
example (M : ℕ) (B Ca : ℝ) : errorBoundA M B Ca 0 = 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) := by
  simp [errorBoundA]
example (M : ℕ) (B Ce γ₃ : ℝ) : errorBoundE M B Ce γ₃ 0 = 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) := by
  simp [errorBoundE]

/-! ### Data -/

/-- A datum at the length `J = 1`: the one-site cube, `E = 0`, the one-cell grid, the parameter `i` (height `η = 1`). -/
example (B : ℝ) : IsDatum B 1 (Set.Icc (-1) 1) (cube 0 1) 1 0 exampleGrid [Complex.I] := by
  refine ⟨⟨0, rfl⟩, by simp, by simp, by simp, ?_, by simp, 1, by simp, by simp, ?_⟩
  · rw [ellOf_one]
    refine ⟨0, 1, rfl, fun i => Finpartition.indiscrete (by simp), ?_, ?_⟩
    · intro i I hI
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hI
      subst hI
      exact ⟨⟨_, _, rfl⟩, by simp, by simp⟩
    · simp only [exampleGrid, Finpartition.indiscrete_parts, Fintype.piFinset_singleton, Finset.image_singleton]
      rw [cube, box, Pi.Icc_eq]
  · intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    simp

/-- A datum at level `0` for `M = 0` (`J₀ = 1`), `I = ∅`, `C_bulk = 0` (so `I₀ = [-1, 1]`). -/
example (B : ℝ) : IsDatumAtLevel ∅ 0 B 0 0 (cube 0 1) 1 0 exampleGrid [] := by
  rw [IsDatumAtLevel, lengthJ_zero_zero]
  refine ⟨⟨0, rfl⟩, by simp, by simp, by simp [intervalJ, bBulk, bulkEnlargement], ?_, by simp, 1, by simp, by simp,
    by simp⟩
  rw [ellOf_one]
  refine ⟨0, 1, rfl, fun i => Finpartition.indiscrete (by simp), ?_, ?_⟩
  · intro i I hI
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hI
    subst hI
    exact ⟨⟨_, _, rfl⟩, by simp, by simp⟩
  · simp only [exampleGrid, Finpartition.indiscrete_parts, Fintype.piFinset_singleton, Finset.image_singleton]
    rw [cube, box, Pi.Icc_eq]

/-! ### Matrix facts for the examples -/

section Facts

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem smul_one_inv (a : ℂ) : (a • (1 : Matrix σ σ ℂ))⁻¹ = a⁻¹ • 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ ha, one_smul])

private theorem isUnit_smul_one (a : ℂ) (ha : a ≠ 0) : IsUnit (a • (1 : Matrix σ σ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (Ne.isUnit ha).pow _

omit [Fintype σ] in
private theorem cplx_one : cplx (1 : Matrix σ σ ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

private theorem arg_const (s : ℝ) (z c : ℂ) :
    shiftedArg (0 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ) 1 s z (fun _ => c) = (-z - ((1 - s : ℝ) : ℂ) * c) • 1 := by
  ext p q
  simp [shiftedArg, orbDiag, cplx_one, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> ring

private theorem resolvent_const (s : ℝ) (z c : ℂ) :
    shiftedResolvent (0 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ) 1 s z (fun _ => c) =
      (-z - ((1 - s : ℝ) : ℂ) * c)⁻¹ • 1 := by
  rw [shiftedResolvent, arg_const, smul_one_inv]

omit [Fintype σ] in
private theorem twoRes_smul_one (a b : ℂ) :
    twoRes (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) (b • 1) = (a * b) • 1 := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp [twoRes]
  · simp [twoRes, h, h.symm]

omit [Fintype σ] in
private theorem block_smul_one (a : ℂ) (x y : σ) :
    block (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) x y = if x = y then a • 1 else 0 := by
  ext i j
  split_ifs with h <;> simp [block, h, Subsingleton.elim i j]

private theorem matOpNorm_smul_one (a : ℂ) : matOpNorm (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ‖a‖ := by
  change ‖a • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = ‖a‖
  rw [norm_smul, CStarRing.norm_one, mul_one]

private theorem matImPart_I : matImPart (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp [matImPart]
  field_simp
  rw [Complex.I_sq]
  ring

omit [DecidableEq σ] in
private theorem relNorm_zero_right (Φ : Matrix σ σ ℂ) : relNorm Φ 0 = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le (by simp))

private theorem walkKernel_one_zero (m₁ m₂ : ℂ) : walkKernel (1 : Matrix σ σ ℝ) 0 m₁ m₂ = (m₁ * m₂) • 1 := by
  simp [walkKernel, walkLambda, smul_one_inv]

private theorem mscBoundary_zero : mscBoundary 0 = Complex.I := by
  have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [mscBoundary, this]

end Facts

/-! ### Profile, excesses, crude bounds, errors, forms -/

section Inputs

variable {Λ : Finset (Fin 3 → ℤ)}

private theorem profile_self (Cpr q J : ℝ) (x : Fin 3 → ℤ) : profile Cpr q J x x = 1 := by
  have h : supDist x x = 0 := by
    unfold supDist
    exact le_antisymm (Finset.sup_le fun i _ => by simp) (Nat.zero_le _)
  simp [profile, h]

private theorem profile_nonneg (x y : Fin 3 → ℤ) : 0 ≤ profile 1 1 1 x y := by
  unfold profile
  positivity

example (Cpr q J : ℝ) (x : Fin 3 → ℤ) : profile Cpr q J x x = 1 := profile_self Cpr q J x

example (Q : Finset (Fin 3 → ℤ)) : excessNorm (Λ := Λ) Q 1 (fun _ => 1) = 0 := by
  simp [excessNorm, boxMean, Numbers.excessExp]

private theorem excesses_I (Q : Finset (Fin 3 → ℤ)) (b : ℝ) (hb : 0 ≤ b) :
    ExcessesAtMost 1 b Q (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) (fun _ => Complex.I) := by
  simp [ExcessesAtMost, excessNorm, boxMean, block_smul_one, matOpNorm_smul_one, Numbers.excessExp, hb]

example (Q : Finset (Fin 3 → ℤ)) :
    ExcessesAtMost 1 0 Q (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) (fun _ => Complex.I) :=
  excesses_I Q 0 le_rfl

example (Q : Finset (Fin 3 → ℤ)) (m : ℂ) : rmsDeviation (Λ := Λ) Q (fun _ => m) m = 0 := by
  simp [rmsDeviation, boxMean]

/-- `H' = 0` with the resolvent `G = i` satisfies the crude bounds with constant `1` (for `C_pr = q = J = 1`). -/
private theorem crude_I :
    CrudeBoundsCore 1 1 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) (Complex.I • 1) := by
  refine ⟨by simp [matOpNorm], fun x => ?_, fun x y => ?_⟩
  · rw [block_smul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), matImPart_I]
    simpa using Matrix.PosSemidef.zero
  · rw [block_smul_one]
    split_ifs with h
    · subst h; rw [matOpNorm_smul_one, profile_self]; simp
    · simpa [matOpNorm] using profile_nonneg x.1 y.1

example : CrudeBoundsCore 1 1 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) (Complex.I • 1) := crude_I

/-- The positive branch `g = i` at `E = 0`, `s = 0`, for `H' = 0` and `S = 1`. -/
private theorem positiveBranch_I :
    IsPositiveBranch (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 0 0 (fun _ => Complex.I) := by
  have hG : shiftedResolvent (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 0 ((0 : ℝ) : ℂ) (fun _ => Complex.I) =
      Complex.I • 1 := by
    rw [resolvent_const]; simp
  refine ⟨by norm_num, ⟨?_, fun x => ?_⟩, fun x => by simp, ?_⟩
  · rw [arg_const]; exact isUnit_smul_one _ (by simp)
  · rw [hG]; simp [siteTrace]
  · rw [hG, twoRes_smul_one, cplx_one, mul_one,
      show (1 : Matrix Λ Λ ℂ) - ((1 - 0 : ℝ) : ℂ) • ((Complex.I * Complex.I) • 1) = (2 : ℂ) • 1 by
        rw [Complex.I_mul_I, smul_smul]; norm_num [two_smul]]
    exact isUnit_smul_one _ two_ne_zero

example : IsPositiveBranch (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 0 0 (fun _ => Complex.I) := positiveBranch_I

example : CrudeBoundsReal (M := 1) (1 : Matrix Λ Λ ℝ) 0 1 1 1 1 0 0 :=
  ⟨_, positiveBranch_I, by rw [resolvent_const]; simpa using crude_I⟩

/-- At `s = 1/2` (`τ = 1/2`) and `z = i/2`, `g = i` is the upper solution, with `G = i`. -/
example : CrudeBoundsUpper (M := 1) (1 : Matrix Λ Λ ℝ) (1 / 2) 1 1 1 1 (Complex.I / 2) 0 := by
  have hc : -(Complex.I / 2) - ((1 - 1 / 2 : ℝ) : ℂ) * Complex.I = -Complex.I := by push_cast; ring
  refine ⟨fun _ => Complex.I, ⟨by simp, ⟨?_, fun x => ?_⟩, fun x => by simp⟩, ?_⟩
  · rw [arg_const, hc]; exact isUnit_smul_one _ (by simp)
  · rw [resolvent_const, hc]; simp [siteTrace]
  · rw [resolvent_const, hc]; simpa using crude_I

example (τ η : ℝ) (X : Matrix Λ Λ ℂ) : sameSignError τ η X X = 0 := by simp [sameSignError, matOpNorm]

private theorem displacementError_self (τ η : ℝ) (i : Fin 3) (X : Matrix Λ Λ ℂ) : displacementError τ η i X X = 0 := by
  simp [displacementError, matOpNorm]
  exact Or.inr rfl

example (τ η : ℝ) (i : Fin 3) (X : Matrix Λ Λ ℂ) : displacementError τ η i X X = 0 := displacementError_self τ η i X

/-- At equal parameters `v = 0 = v_*`, and the transform is the identity. -/
example (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z m : ℂ) (g : Λ → ℂ) : pairT 𝒬 s z z m m g g = 1 := by
  simp [pairT, transformT, traceGap, vStarPair]

/-- The reference itself, `(v_* 𝟙, K_s)`, is at distance `0` from the walk. -/
example (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) :
    distFromWalk S 𝒬 s z₁ z₂ m₁ m₂ (fun _ => m₁) (fun _ => m₂) (walkKernel S s m₁ m₂) = 0 := by
  have h : traceGap (σ := Λ) (fun _ => m₁) (fun _ => m₂) = fun _ => vStarPair m₁ m₂ := rfl
  simp [distFromWalk, distOpp, h, matOpNorm, relNorm_zero_right]

/-- At the trace field `g = msc(E+i0)` the real transform is the identity. -/
private theorem realT_const (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) : realT 𝒬 s E (fun _ => mscBoundary E) = 1 := by
  simp [realT, pairT, transformT, traceGap, vStarPair]

example (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) : realT 𝒬 s E (fun _ => mscBoundary E) = 1 := realT_const 𝒬 s E

private theorem realC_I (𝒬 : Matrix Λ Λ ℂ) :
    realC (1 : Matrix Λ Λ ℝ) 𝒬 0 0 (fun _ => Complex.I) (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) = 0 := by
  rw [realC, ← mscBoundary_zero, realT_const, mscBoundary_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    twoRes_smul_one]
  simp [comparisonC, transfer, cplx_one]

example (𝒬 : Matrix Λ Λ ℂ) :
    realC (1 : Matrix Λ Λ ℝ) 𝒬 0 0 (fun _ => Complex.I) (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) = 0 :=
  realC_I 𝒬

private theorem realU_I (𝒬 : Matrix Λ Λ ℂ) : realU (1 : Matrix Λ Λ ℝ) 𝒬 0 0 (fun _ => Complex.I) = 0 := by
  rw [realU, ← mscBoundary_zero, realT_const]
  simp [formU, generalMinForm, formP, cplx_one]

example (𝒬 : Matrix Λ Λ ℂ) : realU (1 : Matrix Λ Λ ℝ) 𝒬 0 0 (fun _ => Complex.I) = 0 := realU_I 𝒬

/-! ### Regular and good inputs -/

private theorem resolvent_I :
    shiftedResolvent (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 (timeOf 1) ((0 : ℝ) : ℂ) (fun _ => Complex.I) =
      Complex.I • 1 := by
  rw [timeOf_one, resolvent_const]; simp

/-- (G1)–(G4) hold at `J = 1`, `E = 0` for `H' = 0`, `S = 1`, `g = i`, with error bounds `(1, 1)`. -/
private theorem regularClauses_I (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    RegularClauses (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 γ₃ CG 1 0 𝒢 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)
      (fun _ => Complex.I) := by
  simp only [RegularClauses, RegularG1, RegularG2, resolvent_I]
  simp only [Real.one_rpow, timeOf_one, tauOf_one]
  refine ⟨⟨crude_I, ?_, fun i => ?_⟩, fun Q _ _ => ⟨?_, excesses_I Q 1 zero_le_one⟩, ?_, ?_, ?_⟩
  · rw [twoRes_smul_one, walkKernel_one_zero, mscBoundary_zero]
    simp [matOpNorm]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one, walkKernel_one_zero, mscBoundary_zero]
    rw [show star Complex.I = (starRingEnd ℂ) Complex.I from rfl, displacementError_self]
    norm_num [Numbers.displacementBound]
  · simp [rmsDeviation, boxMean, mscBoundary_zero]
  · simp [cplx_one]
  · rw [realC_I, realU_I]
    simp [relNorm_zero_right]
  · rw [realC_I]
    simp [relNorm_zero_right]

example (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    RegularClauses (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 γ₃ CG 1 0 𝒢 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)
      (fun _ => Complex.I) :=
  regularClauses_I ν₀ γ₃ CG 𝒢

/-- (G1) alone, at `J = 1`, `E = 0`, `H' = 0`, `S = 1`, `g = i`. -/
example (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    RegularG1 (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 0 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) (fun _ => Complex.I) :=
  (regularClauses_I ν₀ γ₃ CG 𝒢).1

/-- (G2) alone, same object, with `C_emp = 1` and `𝖺 = 1`. -/
example (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    RegularG2 (1 : Matrix Λ Λ ℝ) 1 1 0 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) (fun _ => Complex.I) :=
  (regularClauses_I ν₀ γ₃ CG 𝒢).2.1

private theorem positiveBranch_I' :
    IsPositiveBranch (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 (timeOf 1) 0 (fun _ => Complex.I) := by
  rw [timeOf_one]; exact positiveBranch_I

/-- `H' = 0` on a cube with the walk `S = 1` is regular at `E = 0` with error bounds `(1, 1)`, at `J = 1`. -/
example (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    Regular (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 γ₃ CG 1 0 𝒢 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun _ _ _ _ => by ext; simp [block], _, positiveBranch_I', regularClauses_I ν₀ γ₃ CG 𝒢⟩

/-- With no parameters (`Z = []`) the clauses (G5)–(G6) are empty. -/
example (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ CG J E : ℝ) (𝒢 : Finpartition Λ) (H' : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)
    (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ) : GoodClauses S Cpr ν₀ Cemp q₀ CG J E 𝒢 [] H' g gZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z hz <;> simp at hz

/-- `H' = 0` on a cube with the walk `S = 1` is good for the datum with no parameters, at `J = 1`. -/
example (ν₀ γ₃ CG : ℝ) (𝒢 : Finpartition Λ) :
    Good (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 γ₃ CG 1 0 𝒢 [] 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) := by
  refine ⟨Matrix.isHermitian_zero, fun _ _ _ _ => by ext; simp [block], _, positiveBranch_I',
    regularClauses_I ν₀ γ₃ CG 𝒢, fun _ => fun _ => Complex.I, fun z hz => by simp at hz, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z hz <;> simp at hz

/-- The walk of a cube with zero conductances holds with probability one. -/
private theorem walkMatrix_zero : walkMatrix (constCond 0) Λ = 1 := by
  ext x y
  simp [walkMatrix, Cond.bond, constCond, Matrix.one_apply]

example : walkMatrix (constCond 0) Λ = 1 := walkMatrix_zero

end Inputs

/-! ### At a level -/

section Level

/-! ### At level `0`: one site, one orbital, `J = J₀(1) = e` -/

private theorem mem_cube01 : (fun _ => (1 : ℤ)) ∈ cube 0 1 := by rw [cube_zero_one]; exact Finset.mem_singleton_self _

private theorem eq_of_mem_cube01 (y : Fin 3 → ℤ) (hy : y ∈ cube 0 1) : y = fun _ => 1 := by
  rw [cube_zero_one] at hy; simpa using hy

private theorem cube01_eq (x y : ↥(cube 0 1)) : x = y :=
  Subtype.ext ((eq_of_mem_cube01 _ x.2).trans (eq_of_mem_cube01 _ y.2).symm)

private instance instNonemptyCube01 : Nonempty ↥(cube 0 1) := ⟨⟨_, mem_cube01⟩⟩

private theorem walkMatrix_cube01 (c : Cond) : walkMatrix c (cube 0 1) = 1 := by
  ext x y
  obtain rfl := cube01_eq x y
  have : (cube 0 1).erase x.1 = ∅ := by
    rw [eq_of_mem_cube01 _ x.2, cube_zero_one, Finset.erase_singleton]
  simp [walkMatrix, this]

private theorem cellAverage_grid : cellAverage exampleGrid = 1 := by
  ext x y
  obtain rfl := cube01_eq x y
  have hp : exampleGrid.part x.1 = cube 0 1 := by
    have := exampleGrid.part_mem.2 x.2
    simpa [exampleGrid, Finpartition.indiscrete_parts] using this
  simp [cellAverage, hp, cube_zero_one]

private theorem matOpNorm_smul_one' (a : ℂ) : matOpNorm (a • (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℂ)) = ‖a‖ := by
  change ‖a • (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℂ)‖ = ‖a‖
  rw [norm_smul, CStarRing.norm_one, mul_one]

private theorem walkKernel_one (s : ℝ) (m₁ m₂ : ℂ) :
    walkKernel (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℝ) s m₁ m₂ = ((m₁ * m₂)⁻¹ - s)⁻¹ • 1 := by
  rw [walkKernel, walkLambda, cplx_one, ← sub_smul, smul_one_inv]

/-- The level-`0` length at `M = 1` is `e`, and `τ J² = 1`. -/
private theorem lengthJ_one (B : ℝ) : lengthJ 1 B 0 = Real.exp 1 := by simp [lengthJ]

section OneSite

variable (J : ℝ)

private theorem tau_mul (hJ1 : 1 ≤ J) : tauOf J * J ^ 2 = 1 := by
  have hJ : 0 < J := by linarith
  rw [tauOf, Real.rpow_neg hJ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact inv_mul_cancel₀ (by positivity)

private theorem tau_pos (hJ1 : 1 ≤ J) : 0 < tauOf J := Real.rpow_pos_of_pos (by linarith) _

private theorem one_sub_timeOf : 1 - timeOf J = tauOf J := by simp [timeOf, tauOf]

private theorem resolvent_J (hJ1 : 1 ≤ J) :
    shiftedResolvent (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) 1 (timeOf J) ((0 : ℝ) : ℂ)
      (fun _ => Complex.I * J) = (Complex.I * J) • 1 := by
  rw [resolvent_const, one_sub_timeOf]
  congr 1
  refine inv_eq_of_mul_eq_one_right ?_
  have h := tau_mul J hJ1
  have h' : ((tauOf J : ℝ) : ℂ) * (J : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp only [Complex.ofReal_zero, neg_zero, zero_sub]
  linear_combination h' - ((tauOf J : ℂ) * (J : ℂ) ^ 2) * Complex.I_sq


private theorem tau_mul_c (hJ1 : 1 ≤ J) : ((tauOf J : ℝ) : ℂ) * (J : ℂ) ^ 2 = 1 := by
  exact_mod_cast tau_mul J hJ1

private theorem boxMean_cube01 (f : ↥(cube 0 1) → ℝ) : boxMean (cube 0 1) f = f ⟨_, mem_cube01⟩ := by
  have hu : (Finset.univ : Finset ↥(cube 0 1)) = {⟨_, mem_cube01⟩} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ => cube01_eq _ _⟩
  have hc : ((cube 0 1).card : ℝ) = 1 := by rw [cube_zero_one]; simp
  rw [boxMean, Finset.filter_true_of_mem (fun x _ => x.2), hu, Finset.sum_singleton, hc, div_one]

private theorem matImPart_IJ : matImPart ((Complex.I * J) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (J : ℂ) • 1 := by
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp [matImPart]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem crude_J (hJ1 : 1 ≤ J) :
    CrudeBoundsCore 1 1 J J (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) ((Complex.I * J) • 1) := by
  have hJ : 0 ≤ J := by linarith
  refine ⟨by simpa [matOpNorm] using hJ, fun x => ⟨?_, ?_⟩, fun x y => ?_⟩
  · rw [block_smul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), matImPart_IJ,
      show (J : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - ((J⁻¹ : ℝ) : ℂ) • 1 = ((J - J⁻¹ : ℝ) : ℂ) • 1 by
        rw [← sub_smul]; push_cast; rfl]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith [inv_le_one_of_one_le₀ hJ1]))
  · rw [block_smul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), matImPart_IJ, sub_self]
    exact Matrix.PosSemidef.zero
  · obtain rfl := cube01_eq x y
    rw [block_smul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), matOpNorm_smul_one, profile_self]
    simp [abs_of_nonneg hJ]

private theorem positiveBranch_J (hJ1 : 1 ≤ J) :
    IsPositiveBranch (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) 1 (timeOf J) 0
      (fun _ => Complex.I * J) := by
  have hτ := tau_pos J hJ1
  have hJ : (J : ℂ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by linarith)
  have h' := tau_mul_c J hJ1
  refine ⟨by linarith [one_sub_timeOf J], ⟨?_, fun x => ?_⟩, fun x => by simp; linarith, ?_⟩
  · rw [arg_const, one_sub_timeOf]
    refine isUnit_smul_one _ ?_
    simp only [Complex.ofReal_zero, neg_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (by exact_mod_cast hτ.ne') (mul_ne_zero Complex.I_ne_zero hJ)
  · rw [resolvent_J J hJ1]; simp [siteTrace]
  · have hc : (1 : ℂ) - ((tauOf J : ℝ) : ℂ) * (Complex.I * J * (Complex.I * J)) = 2 := by
      linear_combination h' - ((tauOf J : ℂ) * (J : ℂ) ^ 2) * Complex.I_sq
    rw [resolvent_J J hJ1, twoRes_smul_one, cplx_one, mul_one, one_sub_timeOf, smul_smul,
      show (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℂ) - (((tauOf J : ℝ) : ℂ) * (Complex.I * J * (Complex.I * J))) • 1 =
        ((1 : ℂ) - ((tauOf J : ℝ) : ℂ) * (Complex.I * J * (Complex.I * J))) • 1 by rw [sub_smul, one_smul], hc]
    exact isUnit_smul_one _ two_ne_zero

private theorem realT_J (hJ1 : 1 ≤ J) :
    realT (cellAverage exampleGrid) (timeOf J) 0 (fun _ => Complex.I * J) = (J : ℂ) • 1 := by
  have hτ : ((tauOf J : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (tau_pos J hJ1).ne'
  rw [cellAverage_grid]
  ext x y
  obtain rfl := cube01_eq x y
  simp [realT, pairT, transformT, traceGap, vStarPair, specGap, mscBoundary_zero, one_sub_timeOf]
  field_simp
  ring


private theorem IJ_star : Complex.I * J * star (Complex.I * J) = (J : ℂ) ^ 2 := by
  rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination (-(J : ℂ) ^ 2) * Complex.I_sq

private theorem realC_J (hJ1 : 1 ≤ J) :
    realC (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℝ) (cellAverage exampleGrid) (timeOf J) 0 (fun _ => Complex.I * J)
      ((Complex.I * J) • (1 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ)) = 0 := by
  have h' := tau_mul_c J hJ1
  rw [realC, realT_J J hJ1, one_sub_timeOf, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one,
    IJ_star]
  simp [comparisonC, transfer, cplx_one, smul_smul, h']

private theorem realU_J (hJ1 : 1 ≤ J) :
    realU (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℝ) (cellAverage exampleGrid) (timeOf J) 0 (fun _ => Complex.I * J) = 0 := by
  have h' := tau_mul_c J hJ1
  rw [realU, realT_J J hJ1, one_sub_timeOf]
  have hP : formP ((J : ℂ) • (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℂ)) = ((J : ℂ) ^ 2) • 1 := by
    rw [formP, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one, sq]
  rw [formU, hP, generalMinForm, cplx_one, sub_self, zero_add, smul_smul, h', one_smul, inv_one, mul_one, smul_mul_smul_comm,
    mul_one, smul_smul, ← sub_smul]
  rw [show (J : ℂ) ^ 2 - ((tauOf J : ℝ) : ℂ) * ((J : ℂ) ^ 2 * (J : ℂ) ^ 2) = 0 by linear_combination (-(J : ℂ) ^ 2) * h',
    zero_smul]

/-- (G1)–(G4) on the one-site cube at the length `J ∈ [1, 3]`, with `ν₀ = 2`, `C_pr = q₀ = 1`, `C_emp = 3`, `(𝖺, 𝖾) = (2, 1)`:
`g = iJ`, `G = iJ`, `T⁰ = J`, `𝒞⁰ = 𝒰⁰ = 0`. -/
private theorem regularClauses_J (hJ1 : 1 ≤ J) (hJ3 : J ≤ 3) (γ₃ CG : ℝ) :
    RegularClauses (1 : Matrix ↥(cube 0 1) ↥(cube 0 1) ℝ) 1 2 3 1 γ₃ CG J 0 exampleGrid 2 1
      (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) (fun _ => Complex.I * J) := by
  have hτ := tau_pos J hJ1
  have h := tau_mul J hJ1
  have h' := tau_mul_c J hJ1
  have hs := one_sub_timeOf J
  simp only [RegularClauses, RegularG1, RegularG2, resolvent_J J hJ1]
  refine ⟨⟨?_, ?_, fun i => ?_⟩, fun Q hQ hbox => ?_, ?_, ?_, ?_⟩
  · rw [show J ^ ((2 : ℝ) / 2) = J by norm_num]
    exact crude_J J hJ1
  · -- same-sign error: `τ ‖-J² + (2 - τ)⁻¹‖ ≤ 1`
    rw [twoRes_smul_one, walkKernel_one, mscBoundary_zero, ← sub_smul, matOpNorm_smul_one']
    have hz : Complex.I * J * (Complex.I * J) - ((Complex.I * Complex.I)⁻¹ - (timeOf J : ℂ))⁻¹ =
        ((-(J ^ 2) + (2 - tauOf J)⁻¹ : ℝ) : ℂ) := by
      have ht : timeOf J = 1 - tauOf J := by linarith
      rw [Complex.I_mul_I, ht]
      push_cast
      rw [show (-1 : ℂ)⁻¹ - (1 - (tauOf J : ℂ)) = -(2 - (tauOf J : ℂ)) by norm_num; ring, inv_neg]
      linear_combination ((J : ℂ) ^ 2) * Complex.I_sq
    have hτ1 : tauOf J ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ J ^ 2 by nlinarith) hτ.le]
    have h2 : 0 < 2 - tauOf J := by linarith
    have hi : (2 - tauOf J)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hi0 : 0 < (2 - tauOf J)⁻¹ := inv_pos.2 h2
    rw [hz, Complex.norm_real, Real.norm_eq_abs, show J ^ (-2 : ℝ) = tauOf J from rfl]
    simp only [Nat.cast_one, Real.one_rpow]
    have hab : |-(J ^ 2) + (2 - tauOf J)⁻¹| ≤ J ^ 2 := abs_le.2 ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left hab hτ.le]
  · -- displacement errors: `X⁺ = K⁺ = J²`
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one, IJ_star, walkKernel_one, mscBoundary_zero,
      show ((Complex.I * (starRingEnd ℂ) Complex.I)⁻¹ - (timeOf J : ℂ))⁻¹ = (J : ℂ) ^ 2 by
        rw [Complex.conj_I, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], inv_one,
          show (1 : ℂ) - (timeOf J : ℂ) = ((tauOf J : ℝ) : ℂ) by rw [← hs]; push_cast; ring]
        exact inv_eq_of_mul_eq_one_right h',
      displacementError_self]
    norm_num [Numbers.displacementBound]
  · -- (G2): a box inside the cube is the cube itself (no such box has sides `≥ ℓ_J` when `ℓ_J ≥ 2`)
    obtain ⟨lo, hi, hle, rfl, -⟩ := hbox
    have hQ' : box lo hi = cube 0 1 := by
      rw [cube_zero_one] at hQ ⊢
      rcases Finset.subset_singleton_iff.1 hQ with h0 | h0
      · exact absurd h0 (Finset.nonempty_Icc.2 hle).ne_empty
      · exact h0
    rw [hQ']
    refine ⟨?_, ?_, ?_⟩
    · rw [rmsDeviation, boxMean_cube01, Real.sqrt_sq (norm_nonneg _), mscBoundary_zero,
        show Complex.I * J - Complex.I = ((J - 1 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, mul_one, abs_of_nonneg (by linarith)]
      linarith
    · rw [excessNorm, boxMean_cube01, block_smul_one, ite_eq_left_of_eq_true _ _ (eq_true rfl), matOpNorm_smul_one,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        max_eq_right (by linarith)]
      norm_num [Numbers.excessExp]
    · have hinv : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1
      rw [excessNorm, boxMean_cube01]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
        zero_add]
      rw [max_eq_right (by linarith)]
      norm_num [Numbers.excessExp]
  · simp [cplx_one]
  · rw [realC_J J hJ1, realU_J J hJ1, sub_self, relNorm_zero_right]; exact bot_le
  · rw [realC_J J hJ1, Matrix.transpose_zero, sub_self, relNorm_zero_right]; exact bot_le

end OneSite

/-- Definition 3.1 at level `0` for one orbital (`J = J₀(1) = e`, `τ = e^{-2}`) on the one-site cube with the one-cell grid, for
any conductance field: `H' = 0` is regular at `E = 0` with error bounds `(2, 1)` (`ν₀ = 2`, `C_pr = q₀ = 1`, `C_emp = 3`, any
`B, γ₃, C_G`). (G1), (G3), (G4) are checked on a nonempty cube; (G2) holds vacuously (`ℓ_J = ⌈e^{0.6}⌉ = 2`, and the one-site cube
contains no box with sides at least `2`; it is exercised by the `J = 1` example). The constants are outside the paper's ranges
(`ν₀ ≤ 10^{-16}`, `𝖺 ≤ 1`, side `≥ J^{90}`), where no small example exists. -/
example (B γ₃ CG : ℝ) (c : Cond) :
    RegularAtLevel 1 2 3 1 B γ₃ CG c 0 0 exampleGrid 2 1
      (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) := by
  have hJ1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJ3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_three]
  rw [RegularAtLevel, walkMatrix_cube01, lengthJ_one]
  exact ⟨Matrix.isHermitian_zero, fun x y hxy => absurd (cube01_eq x y) hxy, _, positiveBranch_J _ hJ1,
    regularClauses_J _ hJ1 hJ3 γ₃ CG⟩

/-- `𝖦𝗈𝗈𝖽_J` at level `0` on the one-site cube for the datum with no parameters (same constants). -/
example (B γ₃ CG : ℝ) (c : Cond) :
    GoodAtLevel 1 2 3 1 B γ₃ CG c 0 0 exampleGrid [] 2 1
      (0 : Matrix (↥(cube 0 1) × Fin 1) (↥(cube 0 1) × Fin 1) ℂ) := by
  have hJ1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJ3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_three]
  rw [GoodAtLevel, walkMatrix_cube01, lengthJ_one]
  refine ⟨Matrix.isHermitian_zero, fun x y hxy => absurd (cube01_eq x y) hxy, _, positiveBranch_J _ hJ1,
    regularClauses_J _ hJ1 hJ3 γ₃ CG, fun _ _ => 0, fun z hz => by simp at hz, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z hz <;> simp at hz

end Level

/-! ### Boundary values, `[Im G](E+i0)`, `𝗆_q`, the diffusion matrix

With the zero calculus `Φ = 0` (not a calculus of an operator; the definitions read `Φ` as data) every resolvent block is `0`, so
its boundary value is `0`; the matrix `[Im G]` is computed on given blocks; `𝗆_0 = id`. The predicates of `(a_M, ρ_M)` and `𝒟_M`
are exhibited only for the zero measure (convergence in measure is then trivial): a genuine instance is the content of
Proposition 3.6 for the lattice Hamiltonian. -/

section Lattice

variable {M : ℕ}

private theorem latticeResolventBlock_zero (z : ℂ) (x y : Site) :
    latticeResolventBlock (M := M) (fun _ => 0) z x y = 0 := by
  ext a b
  simp [latticeResolventBlock, siteBlock]

example (z : ℂ) (x y : Site) : latticeResolventBlock (M := M) (fun _ => 0) z x y = 0 := latticeResolventBlock_zero z x y

private theorem isBoundaryBlock_zero (E : ℝ) (x y : Site) : IsBoundaryBlock (M := M) (fun _ => 0) E x y 0 := by
  simp only [IsBoundaryBlock, latticeResolventBlock_zero]
  exact tendsto_const_nhds

example (E : ℝ) (x y : Site) : IsBoundaryBlock (M := M) (fun _ => 0) E x y 0 := isBoundaryBlock_zero E x y

/-- Blocks `i·1` on the diagonal and `0` off it give `[Im G] = 1`. -/
example (S : Finset Site) :
    imBoundaryMatrix (M := M) (S := S) (fun x y => if x = y then Complex.I • 1 else 0) = 1 := by
  ext p q
  rcases eq_or_ne p q with rfl | h
  · simp [imBoundaryMatrix]
    field_simp
    rw [Complex.I_sq]
    ring
  · rcases eq_or_ne p.1 q.1 with h1 | h1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      simp [imBoundaryMatrix, h1, h2, h2.symm, h]
    · simp [imBoundaryMatrix, h1, Ne.symm h1, h]

example (E : ℝ) (S : Finset Site) : IsImBoundaryMatrix (M := M) (fun _ => 0) E S 0 :=
  ⟨fun _ _ => 0, fun x y => isBoundaryBlock_zero E x.1 y.1, by ext p q; simp [imBoundaryMatrix]⟩

/-- `𝗆_0` is the identity. -/
example (r : ℝ) (v : Hil M) : phaseMultiplier M 0 r v = v := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
      ‖(fun u => Complex.exp (Complex.I * (inner ℝ (0 : R3) (r⁻¹ • Site.toE u) : ℂ))) x‖ ≤ C :=
    ⟨1, zero_le_one, fun _ => by simp⟩
  rw [phaseMultiplier, siteMultiplier, dite_eq_left_of_eq_true (eq_true h)]
  ext a
  simp [siteMulLin]

example (z : ℂ) (r : ℝ) (f₁ f₂ : R3 → ℂ) : hsKernelPairing (M := M) (fun _ => 0) z r f₁ f₂ = 0 := by
  simp [hsKernelPairing, latticeResolventBlock_zero, hsNorm]

private theorem areLimitCoefficients_zero (E : ℝ) :
    AreLimitCoefficients (M := M) (0 : MeasureTheory.Measure Unit) (fun _ _ => 0) E 1 1 :=
  ⟨Matrix.PosDef.one, one_pos, fun _ _ _ _ _ _ _ _ => fun _ _ => by simp⟩

example (E : ℝ) : AreLimitCoefficients (M := M) (0 : MeasureTheory.Measure Unit) (fun _ _ => 0) E 1 1 :=
  areLimitCoefficients_zero E

example (E : ℝ) :
    IsDiffusionMatrix (M := M) (0 : MeasureTheory.Measure Unit) (fun _ _ => 0) E ((2 * vStarReal E / 1) • 1) :=
  ⟨1, 1, areLimitCoefficients_zero E, rfl⟩

end Lattice

end QD
