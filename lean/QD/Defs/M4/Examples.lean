module

public import QD.Defs.M4.Setting
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds

/-!
# Examples for the definitions of §8 (`QD/Defs/M4`)

The model example, as in `QD/Defs/Setting/Examples.lean`: on the one-site cube `{0}` with one orbital, the walk `S = 1`, time
`s = 0` (`τ = 1`), `E = 0`, `η = 0` (so `h = 1`), input `H' = 0`: the trace field `g = i = msc(0 + i0)` is the positive branch
(Proposition 5.1), `G = G_{s₀} = i·1`, `X⁺ = 1 = K⁺`, `X⁺⁺ = -1 = K⁺⁺`; the weight `S Im g_{s₀}` is `1` and `U(ψ) = 1` for unit `ψ`.
It passes the fourth-power, column and block tests with `θ = 1`, and satisfies the basic, empirical and evolution bounds.

Not exhibited on non-degenerate objects:
* `QD.M4.IsOrbitalSetting`: it contains a Brownian family (`QD.IsBrownianFamily`), which Mathlib cannot construct at this pin for
  `M ≥ 1` (separate statement). It is exhibited with `M = 0` (Brownian family with no directions): the constant field
  `c = 1/12 = c_*` (degree `1/2`), the cube of side `1`, `z = i`, and the upper solution `g = 0` (the empty trace; the positive
  branch at `η = 0` would need `S Im g > 0`, which fails for `M = 0`).
* `QD.M4.IsInputPath` with `M = 1` is exhibited for `W = 0` (then `H^Λ = 0`), and with `M = 0` for every `W`.
* The Schatten test (`SchattenTest`, `normSchatten`) is exhibited at `Φ_k = 0` only (eigenvalues of `Z^*Z` for `Z ≠ 0` are not
  cheap); hence `ContinuationTests` only with `n = 0` (no box, so no Schatten test) and `JumpTests`, `OrbitalTestsAt` with no tested
  multi-index.
* `JumpWeightedHyp` with `q_* = 1` (no `0 < |k| < q_*`), `PersistP3` with no corrections, `PersistP2` with `s_in = s_fin`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexOrder ComplexConjugate

namespace QD.M4

open QD.M3

/-! ### Matrix facts -/

section Facts

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem smul_one_inv₄ (a : ℂ) : (a • (1 : Matrix σ σ ℂ))⁻¹ = a⁻¹ • 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ ha, one_smul])

private theorem isUnit_smul_one₄ (a : ℂ) (ha : a ≠ 0) : IsUnit (a • (1 : Matrix σ σ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (Ne.isUnit ha).pow _

omit [Fintype σ] in
private theorem cplx_one₄ : cplx (1 : Matrix σ σ ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

private theorem arg_const₄ (s : ℝ) (z c : ℂ) :
    shiftedArg (0 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ) 1 s z (fun _ => c) = (-z - ((1 - s : ℝ) : ℂ) * c) • 1 := by
  ext p q
  simp [shiftedArg, orbDiag, cplx_one₄, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> ring

private theorem resolvent_const₄ (s : ℝ) (z c : ℂ) :
    shiftedResolvent (0 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ) 1 s z (fun _ => c) =
      (-z - ((1 - s : ℝ) : ℂ) * c)⁻¹ • 1 := by
  rw [shiftedResolvent, arg_const₄, smul_one_inv₄]

omit [Fintype σ] in
private theorem twoRes_smul_one₄ (a b : ℂ) :
    twoRes (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) (b • 1) = (a * b) • 1 := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp [twoRes]
  · simp [twoRes, h, h.symm]

omit [Fintype σ] in
private theorem block_smul_one₄ (a : ℂ) (x y : σ) :
    block (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) x y = if x = y then a • 1 else 0 := by
  ext i j
  split_ifs with h <;> simp [block, h, Subsingleton.elim i j]

omit [Fintype σ] in
private theorem block_smul_one_self₄ (a : ℂ) (x : σ) :
    block (a • (1 : Matrix (σ × Fin 1) (σ × Fin 1) ℂ)) x x = a • 1 := by
  rw [block_smul_one₄]; simp

private theorem matOpNorm_smul_one_le₄ {n : Type*} [Fintype n] [DecidableEq n] (a : ℂ) :
    matOpNorm (a • (1 : Matrix n n ℂ)) ≤ ‖a‖ := by
  simp only [matOpNorm, map_smul, map_one, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le

private theorem matImPart_I₄ : matImPart (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp [matImPart]
  field_simp
  rw [Complex.I_sq]
  ring

private theorem walkKernel_one_zero₄ (m₁ m₂ : ℂ) : walkKernel (1 : Matrix σ σ ℝ) 0 m₁ m₂ = (m₁ * m₂) • 1 := by
  simp [walkKernel, walkLambda, smul_one_inv₄]

end Facts

private theorem heightLength_one_zero₄ : heightLength 1 0 = 1 := by simp [heightLength]

private theorem log_two_le_one : Real.log ((1 : ℕ) + (1 : ℕ) : ℝ) ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢; linarith

/-- The model resolvent on one site, `G = i·1`. -/
private theorem columnWeight_I (x₀ x : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    columnWeight (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x₀ ψ x = 1 := by
  have hψ' : euclidNormSq ψ = 1 := hψ
  have hx : x = x₀ := Subsingleton.elim _ _
  subst hx
  rw [columnWeight, block_smul_one_self₄, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [euclidNormSq] using hψ'

private theorem columnWeight_I_adj (x₀ x : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    columnWeight (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ))ᴴ x₀ ψ x = 1 := by
  have hψ' : euclidNormSq ψ = 1 := hψ
  have hx : x = x₀ := Subsingleton.elim _ _
  subst hx
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, columnWeight, block_smul_one_self₄, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simpa [euclidNormSq] using hψ'

private theorem weightField_I {Λ : Finset (Fin 3 → ℤ)} : weightField (1 : Matrix Λ Λ ℝ) (fun _ => Complex.I) = 1 := by
  funext x; simp [weightField]

private theorem testU_I (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    testU (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x₀ ψ = 1 := by
  have hψ' : euclidNormSq ψ = 1 := hψ
  rw [testU, block_smul_one_self₄, matImPart_I₄, Matrix.one_mulVec]
  simp only [euclidNormSq, Fin.sum_univ_one] at hψ'
  simp [dotProduct, ← hψ', Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

/-! ### Setting -/

/-- The positive branch `g = i` at `z = 0`, `s = 0`, for `H' = 0` and `S = 1`, is on the branch of Proposition 5.1.
-/
example : IsStabilityBranch (0 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) 1 0 0 (fun _ => Complex.I) := by
  have hG : shiftedResolvent (0 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) 1 0 ((0 : ℝ) : ℂ)
      (fun _ => Complex.I) = Complex.I • 1 := by
    rw [resolvent_const₄]; simp
  refine Or.inr ⟨rfl, by norm_num, ⟨?_, fun x => ?_⟩, fun x => by simp, ?_⟩
  · rw [Complex.zero_re, arg_const₄]; exact isUnit_smul_one₄ _ (by simp)
  · rw [Complex.zero_re, hG]; simp [siteTrace]
  · rw [Complex.zero_re, hG, twoRes_smul_one₄, cplx_one₄, mul_one,
      show (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℂ) - ((1 - 0 : ℝ) : ℂ) • ((Complex.I * Complex.I) • 1) =
        (2 : ℂ) • 1 by rw [Complex.I_mul_I, smul_smul]; norm_num [two_smul]]
    exact isUnit_smul_one₄ _ two_ne_zero

example : SettingParams (Set.Icc (-1) 1) (1 / 10 ^ 16) 2 0 (1 / 2) (1 / 2) (3 / 4) := by
  norm_num [SettingParams]

/-- With no orbitals, a constant input with no inserted corrections is an input path. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ)
    (W : LatticeDirection 0 → ℝ≥0 → Ω → ℝ) :
    IsInputPath ℱ S W (fun _ _ => 0) 0 1 ∅ :=
  ⟨by simp, fun _ _ _ => ⟨measurable_const, fun _ => Matrix.isHermitian_zero⟩, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- With one orbital and `W = 0` (so `H^Λ = 0`), a constant input with no inserted corrections is an input path. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) :
    IsInputPath ℱ S (fun (_ : LatticeDirection 1) _ _ => 0) (fun _ _ => 0) 0 1 ∅ := by
  refine ⟨by simp, fun _ _ _ => ⟨measurable_const, fun _ => Matrix.isHermitian_zero⟩, fun _ _ _ _ _ _ ω => ?_⟩
  simp [hermitianBM]

/-- The setting of the orbital tests with no orbitals (`M = 0`): the constant field `c = c_* = 1/12` (degree `1/2`), the cube
`cube 0 1` of side `1`, Brownian family with no directions, `z = i`, `s₀ = s_in = 1/2`, `s_fin = 1`, `H₀ = 0` with the
upper solution `g₀ = 0` (the empty trace), the input path `H' = 0` without corrections. -/
example : IsOrbitalSetting (Λ := cube 0 1) (M := 0) (Measure.dirac ())
    (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)) (constCond (1 / 12)) (1 / 12) 1
    (fun _ _ _ => (0 : ℝ)) (Set.Icc (-1) 1) (1 / 10 ^ 16) 2 Complex.I (1 / 2) (1 / 2) 1 (fun _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) ∅ := by
  have hB : IsBrownianFamily (Measure.dirac ()) (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
      (fun (_ : LatticeDirection 0) (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) := by
    refine ⟨inferInstance, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i, fun t => indep_bot_right _⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    simp [Finset.eq_empty_of_isEmpty S]
  refine ⟨⟨by norm_num, by norm_num, fun _ _ => le_rfl, fun x => ?_⟩, ⟨0, rfl⟩, hB, ?_, measurable_const,
    fun _ => ⟨Matrix.isHermitian_zero, Or.inl ⟨by simp, ⟨isUnit_of_subsingleton _, fun x => ?_⟩, fun _ => le_rfl⟩⟩,
    ⟨by simp, fun _ _ _ => ⟨measurable_const, fun _ => Matrix.isHermitian_zero⟩, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩⟩
  · simp [Cond.degree, constCond]; norm_num
  · norm_num [SettingParams]
  · simp [siteTrace]

/-- The continuation system at `J = L = 1`, `s_in = s_J = 0`, `M = R = 1`, input `0`, base family `q_* = 1`, `C_d = 1`. -/
example : ContinuationSystem 1 1 1 0 ∅ (0 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) 1 1 [] := by
  refine ⟨rfl, by simp [timeOf], by simp, rfl, fun _ _ _ _ => ?_, le_rfl, le_rfl, by simp⟩
  ext i j; simp [block]

/-- The system with jumps at `L = 1`, `s_fin = 1/2`, `q_pol = q_* = q_max = 1`, one site and one orbital, no corrections. -/
example : JumpSystem (Λ := ({0} : Finset (Fin 3 → ℤ))) (M := 1) (1 / 10 ^ 16) (1 / 2) 1 1 1 ∅ (fun _ => 1) 1 := by
  refine ⟨rfl, by norm_num, le_rfl, by simp, le_rfl, fun t => by simp, by simp⟩

/-! ### Displaced matrices, weights, `U(ψ)`, thresholds -/

example {Λ : Finset (Fin 3 → ℤ)} : weightField (1 : Matrix Λ Λ ℝ) (fun _ => Complex.I) = 1 := weightField_I

/-- With the weight `1`, `γ = 1` and `k = 0`, `Φ_0 = G`. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    weightedDisplaced (1 : Matrix Λ Λ ℝ) (fun _ => Complex.I) (fun _ => 1) 0 G = G := by
  have hD : orbDisplaceNorm (fun _ => 1) 0 G = G := by
    ext p q; simp [orbDisplaceNorm, orbDisplace, displacementMonomial]
  have h1 : orbDiag (fun x : Λ => ((√(weightField (1 : Matrix Λ Λ ℝ) (fun _ => Complex.I) x) : ℝ) : ℂ)) =
      (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    rw [weightField_I]; ext p q; simp [orbDiag, Matrix.diagonal_apply, Matrix.one_apply]
  rw [weightedDisplaced, hD, h1, one_mul, mul_one]

example (x₀ : ({0} : Finset (Fin 3 → ℤ))) :
    testU (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x₀ (fun _ => 1) = 1 :=
  testU_I x₀ _ (by simp [IsUnitVec, euclidNormSq])

example : wCont 2 3 = 18 := by norm_num [wCont]
example : bCont 1 1 = 1 := by simp [bCont]
example : fCont 1 = 1 := by simp [fCont]
example : upsilonCont 1 1 1 = 1 := by simp [upsilonCont]
example (h : ℝ) : wJump 1 h = h ^ 2 := by simp [wJump]
example : bJump 1 = 1 := by simp [bJump]
example : fJump 1 = 1 := by simp [fJump]
example : upsilonJump 1 = 1 := by simp [upsilonJump]

private theorem logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num

/-- `h(s_in) = 1`, `h(s_fin) = 4`: the doubling intervals are `h ∈ [1, 2)` and the closed last one `h ∈ [2, 4]`; `h = 4` lies in
the last one (index `1`, start `h₀ = 2`), not in a third. -/
example : doublingIndex 1 4 4 = 1 := by
  simp [doublingIndex, logb_two_four]

example : doublingStart 1 4 4 = 2 := by
  simp [doublingStart, doublingIndex, logb_two_four]

example : doublingIndex 1 4 1 = 0 := by simp [doublingIndex]

/-- The one-site cube is the box of `𝒦(1)` for `n = 1`. -/
example : IsContinuationBox {0} 1 1 {0} := by
  refine ⟨subset_rfl, 0, 0, le_rfl, ?_, fun i => by simp [boxSide]⟩
  rw [box, Finset.Icc_self]

/-! ### The tests -/

/-- The fourth-power test of the model example with threshold `1` and `θ = 1`, at any unit `ψ`. -/
example (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    FourthPowerTest 1 1 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x₀ ψ := by
  simp [FourthPowerTest, columnWeight_I x₀ _ ψ hψ]

/-- The column test of the model example (`k = 0`, `h = 1`, `θ = 1`): `∑ₓ (S Im g_{s₀})ₓ pₓ = 1 = h² U(ψ)`. -/
example (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    ColumnTest 1 1 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I)
      (Complex.I • 1) (Complex.I • 1) x₀ ψ := by
  simp [ColumnTest, columnWeight_I x₀ _ ψ hψ, testU_I x₀ ψ hψ, weightField_I]

example : BlockTest 1 1 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) := by
  intro x y
  rw [block_smul_one₄]
  split_ifs
  · simpa using matOpNorm_smul_one_le₄ (n := Fin 1) Complex.I
  · simp [matOpNorm]

private theorem schattenNorm_zero₄ {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) (hp : p ≠ 0) :
    schattenNorm (p : ℝ) (0 : Matrix n n ℂ) = 0 := by
  have h : (Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix n n ℂ)).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).2 (by simp)
  simp only [schattenNorm]
  rw [h]
  simp [hp]

/-- Weak example: the Schatten test at `Φ_k = 0`. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (Λ' : Finset (Fin 3 → ℤ)) :
    SchattenTest 1 1 1 1 (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) Λ' := by
  simp only [SchattenTest, mul_zero, zero_mul, Nat.cast_one, mul_one]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, schattenNorm_zero₄ 2 two_ne_zero]
  norm_num

private theorem fourthOnly (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) (G' : Matrix _ _ ℂ)
    (hG' : G' ∈ ({Complex.I • 1, (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ))ᴴ} : Set _)) :
    ∑ x, columnWeight G' x₀ ψ x ^ 2 = 1 := by
  rw [Fintype.sum_subsingleton _ x₀]
  rcases hG' with rfl | hG'
  · rw [columnWeight_I x₀ x₀ ψ hψ]; norm_num
  · rw [Set.mem_singleton_iff.1 hG', columnWeight_I_adj x₀ x₀ ψ hψ]; norm_num

/-- The tests at one time of the model example with no tested multi-index: the fourth-power test with threshold `1`. -/
example : OrbitalTestsAt (M := 1) 1 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) (Complex.I • 1)
    (Complex.I • 1) 1 1 1 (fun _ => 1) 1 ∅ ∅ := by
  intro G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, by simp⟩, by simp⟩
  rw [FourthPowerTest, fourthOnly x₀ ψ hψ G' hG']; norm_num

/-- The base family of order `q_* = 1` tests `k = e₀` with `γ_j = h_d^j`. -/
example (J h hJ Cd : ℝ) :
    (familyDenominators (familyLength Cd baseLengthExp J h hJ), Pi.single 0 1) ∈ continuationTested J h hJ 1 Cd [] := by
  left; exact ⟨rfl, by simp [multiIndexAbs]⟩

private theorem not_isContinuationBox (Λ Λ' : Finset (Fin 3 → ℤ)) (h₀ : ℝ) : ¬ IsContinuationBox Λ 0 h₀ Λ' := by
  rintro ⟨-, lo, hi, hle, -, hside⟩
  have h1 : hi 0 - lo 0 + 1 = ((min 0 ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ) := hside 0
  have h2 : lo 0 ≤ hi 0 := hle 0
  rw [Nat.zero_min, Nat.cast_zero] at h1
  omega

/-- Weak example: the tests for the continuation of the model example, with `n = 0` (no box of `𝒦`) and the base family of
order `q_* = 0` (`k = 0`, `G^{(0)} = G`); `J = 1`, `C_d = 1`, `η = 0`, `s = 0`, so `h = h_d = 1`. -/
example : ContinuationTests (M := 1) 1 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) (Complex.I • 1)
    (Complex.I • 1) 0 1 0 0 0 (1 / 2) 0 1 [] := by
  have hJ : timeOf 1 = 0 := by simp [timeOf]
  have hh : heightLength (1 - 0) 0 = 1 := by simp [heightLength]
  have hd : familyLength 1 baseLengthExp 1 1 1 = 1 := by simp [familyLength]
  have hk : ∀ k : Fin 3 → ℕ, multiIndexAbs k = 0 → k = 0 := fun k hk => by
    funext i
    have : k i ≤ multiIndexAbs k := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    simpa [hk] using this
  have hD : ∀ (c : ℝ) (Z : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ),
      orbDisplaceNorm (familyDenominators c) 0 Z = Z := by
    intro c Z; ext p q; simp [orbDisplaceNorm, orbDisplace, displacementMonomial, familyDenominators, multiIndexAbs]
  intro G' hG'
  simp only [hJ, hh, hd] at hG' ⊢
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨?_, fun Λ' hΛ' => absurd hΛ' (not_isContinuationBox _ _ _)⟩⟩
  · rw [FourthPowerTest, fourthOnly x₀ ψ hψ G' hG']; simp [wCont, testU_I x₀ ψ hψ]
  · rcases hp with ⟨h1, h2⟩ | ⟨F, hF, -⟩
    · rw [h1, hk _ h2, hD]
      simp only [ColumnTest, weightField_I, testU_I x₀ ψ hψ, Pi.one_apply, one_mul, mul_one]
      rw [Fintype.sum_subsingleton _ x₀]
      rcases hG' with rfl | hG'
      · rw [columnWeight_I x₀ x₀ ψ hψ]; norm_num
      · rw [Set.mem_singleton_iff.1 hG', columnWeight_I_adj x₀ x₀ ψ hψ]; norm_num
    · simp at hF
  · rcases hp with ⟨h1, h2⟩ | ⟨F, hF, -⟩
    · rw [h1, hk _ h2, hD]
      intro x y
      have hG'' : G' = Complex.I • 1 ∨ G' = star Complex.I • 1 := by
        rcases hG' with rfl | hG'
        · exact Or.inl rfl
        · right; rw [Set.mem_singleton_iff.1 hG', Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      have hb : bCont 1 1 = 1 := by simp [bCont]
      rw [hb]
      rcases hG'' with rfl | rfl <;> rw [block_smul_one₄] <;> split_ifs
      · simpa using matOpNorm_smul_one_le₄ (n := Fin 1) Complex.I
      · simp [matOpNorm]
      · simpa using matOpNorm_smul_one_le₄ (n := Fin 1) (star Complex.I)
      · simp [matOpNorm]
    · simp at hF

/-- Weak example: the tests with jumps of the model example with `q_max < q_*` (no tested multi-index), `L = 1`, `s = η = 0`. -/
example : JumpTests (M := 1) 1 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) (Complex.I • 1)
    (Complex.I • 1) 1 0 0 1 1 0 := by
  intro G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => absurd (hp.2.1.trans hp.2.2) (by norm_num)⟩,
    fun p hp => absurd (hp.2.1.trans hp.2.2) (by norm_num)⟩
  rw [FourthPowerTest, fourthOnly x₀ ψ hψ G' hG']; simp [wJump, heightLength]

example (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    normFourth 2 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x₀ ψ = 1 / 2 := by
  simp [normFourth, columnWeight_I x₀ _ ψ hψ]

example (x₀ : ({0} : Finset (Fin 3 → ℤ))) (ψ : Fin 1 → ℂ) (hψ : IsUnitVec ψ) :
    normColumn 1 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) (Complex.I • 1) (Complex.I • 1) x₀ ψ = 1 := by
  simp [normColumn, columnWeight_I x₀ _ ψ hψ, testU_I x₀ ψ hψ, weightField_I]

example (x : ({0} : Finset (Fin 3 → ℤ))) :
    normBlock 2 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) x x = (Complex.I / 2) • 1 := by
  rw [normBlock, block_smul_one_self₄, smul_smul]
  congr 1
  push_cast
  ring

/-- Weak example: the normalized Schatten test at `Φ_k = 0`. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (Λ' : Finset (Fin 3 → ℤ)) :
    normSchatten 1 1 1 (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) Λ' = 0 := by
  simp only [normSchatten, mul_zero, zero_mul, Nat.cast_one, mul_one]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, schattenNorm_zero₄ 2 two_ne_zero]
  norm_num

/-! ### Bounds -/

/-- The model example satisfies the basic bounds with `n = 1`, `L = 2`, `R = 1`, `h = 1`, `G = G_{s₀} = i·1`. -/
example : BasicBounds 1 2 1 1 (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) (Complex.I • 1) := by
  refine ⟨log_two_le_one, by norm_num, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [block_smul_one_self₄, matImPart_I₄]; simpa using Matrix.PosSemidef.zero
  · rw [block_smul_one_self₄, matImPart_I₄]; simpa using Matrix.PosSemidef.zero
  · simp [matOpNorm]

/-- On one site every input is block diagonal. -/
example (H' : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) : OffDiagonalBound 0 H' := by
  have hP : siteProj 1 (⟨0, by simp⟩ : ({0} : Finset (Fin 3 → ℤ))) = 1 := by
    ext p q
    have hp : p.1 = ⟨0, by simp⟩ := Subsingleton.elim _ _
    simp [siteProj, Matrix.diagonal_apply, Matrix.one_apply, hp]
  have hs : ∑ x : ({0} : Finset (Fin 3 → ℤ)), siteProj 1 x * H' * siteProj 1 x = H' := by
    rw [Fintype.sum_subsingleton _ ⟨0, by simp⟩, hP, one_mul, mul_one]
  rw [OffDiagonalBound, hs, sub_self]; simp [matOpNorm]

/-- The model weight `S Im g_{s₀} = 1` satisfies the empirical bounds with `C_w = c_w = 1`, on every box. -/
private theorem empirical_I (J : ℝ) (n : ℕ) :
    EmpiricalBounds 1 1 n J (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) := by
  refine ⟨le_rfl, one_pos, le_rfl, fun Q _ _ => ⟨?_, ?_⟩⟩
  · simp only [weightField_I, Pi.one_apply, inv_one, one_pow, boxMean]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos Q.card with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (by rw [Finset.card_univ, Fintype.card_coe, Finset.card_singleton]; exact h)
  · simp [weightField_I, boxMean]

example (J : ℝ) (n : ℕ) : EmpiricalBounds 1 1 n J (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) :=
  empirical_I J n

/-- The model example satisfies the conditions of the evolution with `n = 1`, `R = 1`, `ε₂ = 0` at `s = 0`, `η = 0`, `m = i`. -/
example {Λ : Finset (Fin 3 → ℤ)} :
    EvolutionCore (1 : Matrix Λ Λ ℝ) 0 0 Complex.I 1 1 0 (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ))
      (fun _ => Complex.I) := by
  have hX : twoRes (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) (Complex.I • 1)ᴴ = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one₄]; simp
  have hK : walkKernel (1 : Matrix Λ Λ ℝ) 0 Complex.I (conj Complex.I) = 1 := by
    rw [walkKernel_one_zero₄]; simp
  refine ⟨fun x y => ?_, fun x => by simp, ?_, ?_, by simp [heightLength], ?_⟩
  · rw [block_smul_one₄]
    split_ifs
    · simpa using matOpNorm_smul_one_le₄ (n := Fin 1) Complex.I
    · simp [matOpNorm]
  · have h1 := matOpNorm_smul_one_le₄ (n := Λ) (1 : ℂ)
    rw [one_smul, norm_one] at h1
    rw [hX]; refine h1.trans ?_; simp [heightLength]
  · rw [twoRes_smul_one₄, walkKernel_one_zero₄]; simp [matOpNorm]
  · rw [hX, hK]; simp [matOpNorm]

/-- In the model example `X⁺ = K⁺`, so the moment condition holds. -/
example {Λ : Finset (Fin 3 → ℤ)} :
    MomentHyp (1 : Matrix Λ Λ ℝ) 0 0 Complex.I (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) := by
  intro i
  have hX : twoRes (Complex.I • (1 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ)) (Complex.I • 1)ᴴ -
      walkKernel (1 : Matrix Λ Λ ℝ) 0 Complex.I (conj Complex.I) = 0 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoRes_smul_one₄, walkKernel_one_zero₄]; simp
  have hD : siteDisplace (Pi.single i 200) (0 : Matrix Λ Λ ℂ) = 0 := by ext; simp [siteDisplace]
  rw [hX, hD]
  simp [matOpNorm, heightLength]

/-- Weak example: with `q_* = 1` there is no `0 < |k| < q_*`. -/
example {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (L s η : ℝ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) :
    JumpWeightedHyp S L s η 1 g₀ G := fun _ _ h₁ h₂ => absurd h₂ (by omega)

/-- Exit time: if the bounds hold exactly before `1/2`, the exit time on `[0, 1]` is `1/2`. -/
example : exitTime 0 1 (fun t => t < 1 / 2) = 1 / 2 := by
  have h : ({t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ¬ t < 1 / 2} ∪ {1}) = Set.Icc (1 / 2) 1 := by
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Icc, not_lt]
    constructor
    · rintro (⟨-, h1, h2⟩ | rfl) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, h2, h1⟩
  rw [exitTime, h, csInf_Icc (by norm_num)]

/-- If the bounds always hold, the exit time is `s_fin`. -/
example : exitTime 0 1 (fun _ => True) = 1 := by simp [exitTime]

/-- Case (b) of the sharp bound: `τ = 1 ≥ η = 0`, `C_w = 0`. -/
example (J Cd : ℝ) (n : ℕ) (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (g₀ : ({0} : Finset (Fin 3 → ℤ)) → ℂ) :
    SharpCaseCont 0 0 J Cd 0 n S g₀ := Or.inl ⟨by norm_num, rfl⟩

/-- `(P1)` for the model weight with `J = C_d = C_w = 1`, `η = 0`. -/
example (n : ℕ) : PersistP1 0 1 1 1 n (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) :=
  ⟨by simp, 1, by simp, empirical_I 1 n⟩

/-- Weak example: `(P2)` with no corrections, `q_max = q_*` and `s_in = s_fin` (`C_cor = 1`, `L = e`). -/
example (η : ℝ) : PersistP2 1 (Real.exp 1) η 0 0 ∅ 1 1 := by
  simp [PersistP2, dampingTime]

/-- Weak example: `(P3)` with no corrections. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η : ℝ)
    (qpol qstar : ℕ) (qmax : ℝ≥0 → ℕ) (Gpre Gpost : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    PersistP3 S g₀ G₀ L η qpol qstar qmax ∅ Gpre Gpost := by
  intro adj x₀ ψ _ k
  simp

example : thetaIndex 2 (Pi.single 0 1) = 1 / 2 := by
  simp [thetaIndex, multiIndexAbs]; norm_num

/-- With `h̃ = h = 1` and `C_w = 0`, `w_j = 24`. -/
example (q : ℕ) (j : Fin 3 → ℕ) : weightBound 0 1 1 q j = 24 := by simp [weightBound]

/-- In the model example with `γ = 1`, `Ψ(0, 0, 0) = (S Im g_{s₀})_{x₀} (X⁺)_{x₀x₀} S_{x₀x₀} p_{x₀} = 1`. -/
example (x₀ : ({0} : Finset (Fin 3 → ℤ))) :
    psiTerm (M := 1) (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (fun _ => Complex.I) (Complex.I • 1) x₀ (fun _ => 1)
      (fun _ => 1) 0 0 0 = 1 := by
  have hX : twoRes (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ)) (-(Complex.I • 1)) = 1 := by
    rw [← neg_smul, twoRes_smul_one₄]; simp
  have hx : ∀ x : ({0} : Finset (Fin 3 → ℤ)), x = x₀ := fun x => Subsingleton.elim _ _
  simp [psiTerm, hX, weightField_I, hx, columnWeight_I x₀ x₀ (fun _ => 1) (by simp [IsUnitVec, euclidNormSq]),
    displacementMonomial]

end QD.M4
