module

public import QD.Defs.M6.Profiles
public import QD.Defs.M6.Stopping
public import QD.Defs.M6.Initial

/-!
# Examples for the definitions of §10 (`QD/Defs/M6`)

The main example: on any cube with one orbital, the walk `S = 1`, the length `J = 1` (so `s_J = 0`, `τ = 1`), the energy `E = 0`
and the input `H' = 0`, the trace field `g = i` is the positive branch with `G = i Id = msc(0 + i0) Id`; the initial estimate at
`E = 0` holds with error `μ = 1`. `M6.StoppingBounds` and `M6.InitialEstimateUpper` are exhibited only in degenerate cases (the
empty cube, resp. no upper parameter): a nondegenerate example would need the level `λ_{xy}` of a `2 × 2` dilation, resp. values
of the Stieltjes transform `msc(z)` at a non-real `z`. `M6.IsInitialSetup` has no cheap example (it needs `J ≥ exp(10^{17})`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6

/-! ### Facts -/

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

end Facts

private theorem mscBoundary_zero : mscBoundary 0 = Complex.I := by
  have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [mscBoundary, this]

private theorem supDist_self (x : Fin 3 → ℤ) : supDist x x = 0 := by
  unfold supDist
  exact le_antisymm (Finset.sup_le fun i _ => by simp) (Nat.zero_le _)

private theorem profile_self (Cpr q J : ℝ) (x : Fin 3 → ℤ) : profile Cpr q J x x = 1 := by
  simp [profile, supDist_self]

private theorem profile_nonneg (x y : Fin 3 → ℤ) : 0 ≤ profile 1 1 1 x y := by
  unfold profile
  positivity

private theorem timeOf_one : timeOf 1 = 0 := by simp [timeOf]

private theorem tauOf_one : tauOf 1 = 1 := by simp [tauOf]

/-! ### Profiles -/

/-- At distance one, `f_1(0, e₀) = (1 + 1)⁻¹ (1 + 1)⁻¹ = 1/4` (for `C_pr = q = 1`). -/
example : sqProfile 1 1 1 0 (coordVec 0) = 1 / 4 := by
  have h : supDist 0 (coordVec 0) = 1 := by decide
  simp [sqProfile, h, Real.rpow_neg_one]
  norm_num

example : sqProfile 1 1 1 0 0 = 1 := by simp [sqProfile, supDist_self]

example : (singletonGrid ({0} : Finset (Fin 3 → ℤ))).parts = {{0}} := by
  simp [singletonGrid, Finpartition.parts_bot]

/-- At `s = 0`, `η = 0` the length is `1`, and the pair `(0, e₀)` at distance one is in the far interval for `C_pr = q = 1`. -/
example : IsFarTime 1 1 0 0 (coordVec 0) 0 := by
  have h : supDist 0 (coordVec 0) = 1 := by decide
  simp [IsFarTime, heightLength, h]

private theorem schattenNorm_I : schattenNorm 16 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hdet := hA.det_eq_prod_eigenvalues
  rw [Matrix.det_unique, Fintype.prod_unique] at hdet
  have he : hA.eigenvalues default = 1 := by
    have : ((hA.eigenvalues default : ℝ) : ℂ) = 1 := by
      calc ((hA.eigenvalues default : ℝ) : ℂ) = ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
            (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) default default := hdet.symm
        _ = 1 := by simp [Matrix.mul_apply]
    exact_mod_cast this
  rw [schattenNorm, Fintype.sum_unique, he]
  simp

variable {Λ : Finset (Fin 3 → ℤ)}

/-- For `G = i Id` with one orbital, `Y_{xx} = M^{-1/8} ‖i‖₁₆² = 1`. -/
example (x : Λ) : blockMoment (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) x x = 1 := by
  simp [blockMoment, block_smul_one, schattenNorm_I]

/-- `𝒦_{xx}` of `G = i Id` is the dilation of `i` (the profile is one on the diagonal). -/
example (x : Λ) :
    scaledDilation 1 1 1 (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) x x = dilation (Complex.I • 1) := by
  simp [scaledDilation, block_smul_one, profile_self]

/-- For `K = 0` and `C_op = 32` the level is `λ = C_op/16 = 2`: `(2M)⁻¹ Tr(2 Id)⁻² = 1/4 = (32/16)⁻²` (one orbital). -/
example : IsPoleLevel (M := 1) 32 0 2 := by
  refine ⟨by simp [matOpNorm], ?_⟩
  rw [sub_zero, show ((2 : ℝ) : ℂ) = 2 by norm_num, smul_one_inv, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one]
  simp
  norm_num

/-! ### The stopping bounds (degenerate: the empty cube) -/

private abbrev E0 : Type := ↥(∅ : Finset (Fin 3 → ℤ))

private theorem E0_elim (x : E0) : False := by
  exact Finset.notMem_empty _ x.2

private theorem eq_zero_E0 {M : ℕ} (A : Matrix (E0 × Fin M) (E0 × Fin M) ℂ) : A = 0 := by
  ext p; exact (E0_elim p.1).elim

private theorem eq_zero_E0' (A : Matrix E0 E0 ℂ) : A = 0 := by
  ext p; exact (E0_elim p).elim

/-- On the empty cube every bound of (10.10) holds (with `C_H = 0`). -/
example (S : Matrix E0 E0 ℝ) (Cpr q Cpos Cmom Cop s η : ℝ) (z m : ℂ) (H' : Matrix (E0 × Fin 1) (E0 × Fin 1) ℂ)
    (g : E0 → ℂ) : StoppingBounds S Cpr q 0 Cpos Cmom Cop s η z m H' g := by
  refine ⟨by rw [eq_zero_E0 H']; simp [matOpNorm], ?_, fun _ => ⟨?_, ?_⟩, fun x => (E0_elim x).elim, fun x => (E0_elim x).elim,
    fun x => (E0_elim x).elim, fun x => (E0_elim x).elim, fun x => (E0_elim x).elim⟩
  · simp [distFromWalk, distOpp, eq_zero_E0' (Matrix.diagonal _ * _), eq_zero_E0' (_ - _), matOpNorm,
      relNorm_zero_right]
  · exact isUnit_of_subsingleton _
  · rw [relError, eq_zero_E0' (comparisonC _ _ - _), relNorm_zero_right]
    simp

/-! ### The initial estimate -/

/-- One upper parameter `i` at height one, for `J = n = 1`. -/
example : IsInitialParams 1 1 [Complex.I] := by
  refine ⟨Or.inl rfl, 1, by simp, by simp, by simp, ?_⟩
  intro z hz z' hz'
  simp only [List.mem_singleton] at hz hz'
  subst hz hz'
  refine ⟨rfl, ?_⟩
  have : (Complex.I - conj Complex.I) / (2 * Complex.I) = 1 := by
    rw [Complex.conj_I, sub_neg_eq_add, ← two_mul, div_self (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  rw [this]
  simp

/-- `z' = 2 + i` is admissible next to `z = i` for `J = 2^{200}` (`|(z - z̄')/(2i)| = |-2 + 2i|/2 = √2 ≤ 2 = J^{0.005}`). -/
example : IsAdmissibleSecondParam ((2 : ℝ) ^ (200 : ℝ)) Complex.I (2 + Complex.I) := by
  refine ⟨by simp, ?_⟩
  have hJ : ((2 : ℝ) ^ (200 : ℝ)) ^ (0.005 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hz : (Complex.I - conj (2 + Complex.I)) / (2 * Complex.I) = 1 + Complex.I := by
    field_simp
    simp [Complex.ext_iff]
    norm_num
  rw [hJ, hz]
  simp only [Complex.I_im, mul_one]
  rw [show (1 : ℂ) + Complex.I = ⟨1, 1⟩ from Complex.ext (by simp) (by simp), Complex.norm_def, Complex.normSq_mk]
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- With no upper parameter (degenerate) the initial estimate reduces to `H'` Hermitian of range one. -/
example (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) :
    InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [] (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun _ _ _ _ => by ext; simp [block], fun _ _ => 0, fun z hz => by simp at hz,
    fun z hz => by simp at hz, fun z hz => by simp at hz, fun z hz => by simp at hz, fun z hz => by simp at hz⟩

private theorem resolvent_I :
    shiftedResolvent (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 (timeOf 1) ((0 : ℝ) : ℂ) (fun _ => Complex.I) =
      Complex.I • 1 := by
  rw [timeOf_one, resolvent_const]; simp

private theorem resolvent_I0 :
    shiftedResolvent (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 0 ((0 : ℝ) : ℂ) (fun _ => Complex.I) = Complex.I • 1 := by
  rw [resolvent_const]; simp

private theorem positiveBranch_I :
    IsPositiveBranch (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) 1 (timeOf 1) 0 (fun _ => Complex.I) := by
  have hG := resolvent_I (Λ := Λ)
  refine ⟨by rw [timeOf_one]; norm_num, ⟨?_, fun x => ?_⟩, fun x => by simp, ?_⟩
  · rw [timeOf_one, arg_const]; exact isUnit_smul_one _ (by simp)
  · rw [hG]; simp [siteTrace]
  · rw [hG, twoRes_smul_one, cplx_one, mul_one, timeOf_one,
      show (1 : Matrix Λ Λ ℂ) - ((1 - 0 : ℝ) : ℂ) • ((Complex.I * Complex.I) • 1) = (2 : ℂ) • 1 by
        rw [Complex.I_mul_I, smul_smul]; norm_num [two_smul]]
    exact isUnit_smul_one _ two_ne_zero

private theorem crude_I :
    CrudeBoundsCore 1 1 1 1 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) (Complex.I • 1) := by
  refine ⟨by simp [matOpNorm], fun x => ?_, fun x y => ?_⟩
  · simp only [block_smul_one, ↓reduceIte, matImPart_I]
    simpa using Matrix.PosSemidef.zero
  · rw [block_smul_one]
    split_ifs with h
    · subst h; rw [matOpNorm_smul_one, profile_self]; simp
    · simpa [matOpNorm] using profile_nonneg x.1 y.1

private theorem excesses_I (Q : Finset (Fin 3 → ℤ)) :
    ExcessesAtMost 1 1 Q (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) (fun _ => Complex.I) := by
  simp [ExcessesAtMost, excessNorm, boxMean, block_smul_one, matOpNorm_smul_one, Numbers.excessExp]

private theorem displacementError_self (τ η : ℝ) (i : Fin 3) (X : Matrix Λ Λ ℂ) : displacementError τ η i X X = 0 := by
  simp [displacementError, matOpNorm]
  exact Or.inr rfl

private theorem realT_I (𝒬 : Matrix Λ Λ ℂ) : realT 𝒬 0 0 (fun _ => Complex.I) = 1 := by
  rw [← mscBoundary_zero]
  simp [realT, pairT, transformT, traceGap, vStarPair]

/-- `H' = 0` on a cube with one orbital and the walk `S = 1` satisfies the initial estimate at `E = 0`, length `J = 1`, with
error `μ = 1` (for `C_pr = C_emp = q₀ = 1`, any `ν₀` and any grid). -/
example (ν₀ : ℝ) (𝒢 : Finpartition Λ) :
    InitialEstimateReal (1 : Matrix Λ Λ ℝ) 1 ν₀ 1 1 1 1 𝒢 0 (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) := by
  refine ⟨Matrix.isHermitian_zero, fun _ _ _ _ => by ext; simp [block], fun _ => Complex.I, positiveBranch_I, ?_⟩
  simp only [Real.one_rpow, timeOf_one, tauOf_one, resolvent_I0]
  refine ⟨crude_I, fun Q _ _ => excesses_I Q, ?_, ?_, ?_, fun Q _ => ?_, fun i => ?_⟩
  · rw [twoRes_smul_one, walkKernel_one_zero, mscBoundary_zero]
    simp [distSame, matOpNorm]
  · simp [cplx_one]
  · rw [realT_I, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one]
    simp [relError, refU, refF, refK, comparisonC, transfer, cplx_one, relNorm_zero_right]
  · simp [rmsDeviation, boxMean, mscBoundary_zero]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one, walkKernel_one_zero, mscBoundary_zero]
    rw [show star Complex.I = (starRingEnd ℂ) Complex.I from rfl, displacementError_self]
    norm_num

end QD.M6
