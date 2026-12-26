module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle
public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Transforms

/-!
# Examples for the definitions of §5 (`QD/Defs/M1`)

Each definition of `QD/Defs/M1` is exhibited on a small object: a predicate by an object satisfying it, a construction by a
value. Most examples use one site (`σ = Unit` or the cube `cube 0 1 = {(1,1,1)}`), one orbital (`M = 1`) and the walk `S = 1`.
The main one: on one site at `s = 0`, `E = 0`, `H' = 0`, the trace field `g = i` is the positive branch (`G = i = mscBoundary 0`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD

/-! ### Lattice -/

example : supDist 0 (coordVec 1) = 1 := by decide

example : IsNNBond 0 (coordVec 2) := by decide

example : ¬ IsNNBond 0 (coordVec 0 + coordVec 1) := by decide

example : IsBox (box 0 0) := ⟨0, 0, le_rfl, rfl⟩

example (i : Fin 3) : boxSide 0 0 i = 1 := by simp [boxSide]

example : IsBoxWithSidesAtLeast 1 (box 0 0) := ⟨0, 0, le_rfl, rfl, fun i => by simp [boxSide]⟩

example : IsBoxWithSidesAtMost 1 (box 0 0) := ⟨0, 0, le_rfl, rfl, fun i => by simp [boxSide]⟩

example : IsCubeOfSide (cube 0 1) 1 := ⟨0, rfl⟩

example : (fun _ => (1 : ℤ)) ∈ cube 0 1 := by simp [cube, box]

/-- Two indices carrying the same box: the overlap is `2` (indices are counted), and not `1`. -/
example : HasOverlapAtMost 2 (fun _ : Fin 2 => box 0 0) := fun _ =>
  (Finset.card_filter_le _ _).trans (by simp)

example : ¬ HasOverlapAtMost 1 (fun _ : Fin 2 => box 0 0) := fun h => by
  have h0 := h 0
  simp [box] at h0

/-- The folding of `ℤ` onto `{1, 2}`: `3 ↦ 2` and `0 ↦ 1`. -/
example : foldCoord 0 2 3 = 2 ∧ foldCoord 0 2 0 = 1 ∧ foldCoord 0 2 5 = 1 := by decide

example : fold 0 1 (coordVec 0) = fun _ => 1 := by decide

/-- On the cube `{(1,1,1)}`, the bond `{0, e₀}` is folded onto the site and receives the conductance of the bond leaving the cube
across its lower face. -/
example : foldedConductance (constCond 1) 0 1 0 (coordVec 0) = 1 := by
  have h1 : IsNNBond 0 (coordVec 0) := by decide
  have h2 : ¬ fold 0 1 0 ≠ fold 0 1 (coordVec 0) := by decide
  have h3 : (constCond 1).bond (fold 0 1 0) (fold 0 1 0 - coordVec 0) = 1 := by
    have : fold 0 1 0 = fun _ => 1 := by decide
    simp [this, Cond.bond, constCond, Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ, coordVec, Pi.single_apply]
  have h5 : ¬ (0 : Fin 3 → ℤ) 1 ≠ coordVec 0 1 := by decide
  have h6 : ¬ (0 : Fin 3 → ℤ) 2 ≠ coordVec 0 2 := by decide
  have h7 : (min ((0 : Fin 3 → ℤ) 0) (coordVec 0 0) - (0 : Fin 3 → ℤ) 0) / ((1 : ℕ) : ℤ) % 2 = 0 := by decide
  rw [foldedConductance, Fin.sum_univ_three]
  simp only [h1, h2, h3, h5, h6, h7, ite_true, ite_false, add_zero]
  exact ite_eq_left_of_eq_true _ _ (eq_true (by decide))

/-! ### Matrices -/

example : cplx (1 : Matrix Unit Unit ℝ) = 1 := by simp [cplx]


example : relNorm (0 : Matrix Unit Unit ℂ) 0 = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le (by simp))

example : orbDiag (M := 1) (fun _ : Unit => (2 : ℂ)) = 2 • 1 := by
  ext p q; simp [orbDiag, Matrix.diagonal_apply, Matrix.one_apply]

example : siteProj 1 () = 1 := by ext p q; simp [siteProj, Matrix.diagonal_apply, Matrix.one_apply]

example : block (1 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) () () = 1 := by
  ext a b; simp [block, Matrix.one_apply]

example : siteTrace (1 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) () = 1 := by simp [siteTrace]

example : twoRes (1 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 = 1 := by
  ext x y; simp [twoRes, Matrix.one_apply]


example : normInfInf (1 : Matrix Unit Unit ℂ) = 1 := by simp [normInfInf]

example : normOneOne (1 : Matrix Unit Unit ℂ) = 1 := by simp [normOneOne]

example : normOneTwo (1 : Matrix Unit Unit ℂ) = 1 := by simp [normOneTwo]

example : normTwoInf (1 : Matrix Unit Unit ℂ) = 1 := by simp [normTwoInf]

example : hsNorm (1 : Matrix Unit Unit ℂ) = 1 := by simp [hsNorm]

example : schattenNorm 1 (0 : Matrix Unit Unit ℂ) = 0 := by
  have h : (Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix Unit Unit ℂ)).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).2 (by simp)
  simp only [schattenNorm]
  rw [h]
  simp

example : HasZeroSums (0 : Matrix Unit Unit ℂ) := by simp [HasZeroSums]

example : osc {()} (Finset.singleton_nonempty _) (fun _ => (3 : ℝ)) = 0 := by simp [osc]

/-! ### The walk on a cube, grids, ranges -/

/-- The walk on a single site holds with probability one. -/
example (c : Cond) :
    walkMatrix c {0} ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by simp [walkMatrix]

/-- On two sites joined by a bond of conductance `1/4`, the walk keeps the bond and holds with probability `3/4`. -/
example : walkMatrix (constCond (1 / 4)) {0, coordVec 0} ⟨0, by simp⟩ ⟨0, by simp⟩ = 3 / 4 := by
  have h : (constCond 4⁻¹).bond 0 (coordVec 0) = 4⁻¹ := by
    simp [Cond.bond, constCond, Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ, coordVec, Pi.single_apply]
  simp [walkMatrix, show (0 : Fin 3 → ℤ) ≠ coordVec 0 by decide]
  rw [h]
  norm_num

example : IsRangeOne (0 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) := fun _ _ _ _ => by
  ext; simp [block]

example : OrbHasRange 0 (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) := by
  intro x y h
  have : x = y := Subsingleton.elim _ _
  subst this
  simp [supDist] at h

example : SiteHasRange 0 (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℂ) := by
  intro x y h
  have : x = y := Subsingleton.elim _ _
  subst this
  simp [supDist] at h

/-- On one site, the averaging matrix of the only grid is `1`. -/
example : cellAverage (Finpartition.indiscrete (by simp : ({0} : Finset (Fin 3 → ℤ)) ≠ ⊥)) = 1 := by
  ext x y
  have : x = y := Subsingleton.elim _ _
  subst this
  have hx : x.1 = 0 := Finset.mem_singleton.1 x.2
  have hp : (Finpartition.indiscrete (by simp : ({0} : Finset (Fin 3 → ℤ)) ≠ ⊥)).part (0 : Fin 3 → ℤ) = {0} := by
    have := (Finpartition.indiscrete (by simp : ({0} : Finset (Fin 3 → ℤ)) ≠ ⊥)).part_mem.2
      (Finset.mem_singleton_self (0 : Fin 3 → ℤ))
    simpa [Finpartition.indiscrete_parts] using this
  simp [cellAverage, hx, hp]

example : boxMean (Λ := {0}) {0} (fun _ => (5 : ℝ)) = 5 := by
  simp [boxMean, Finset.filter_true_of_mem]

example : indicator (Λ := {0}) {0} = fun _ => 1 := by
  ext x; simp [indicator, Finset.mem_singleton.1 x.2]

example : orbProjSet (Λ := {0}) 1 {0} = 1 := by
  ext p q; simp [orbProjSet, Matrix.diagonal_apply, Matrix.one_apply]

/-! ### The semicircle density of states -/

example : vStarReal 0 = 1 := by
  have : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [vStarReal, mscBoundary, this]

/-! ### The shifted resolvent -/

/-- The one-site, one-orbital system with `H' = 0`, `S = 1`, `s = 0`: `H' - z - τ diag(S g) = -(z + g)`. -/
example (z : ℂ) (g : Unit → ℂ) :
    shiftedArg (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 z g = (-(z + g ())) • 1 := by
  ext p q
  simp [shiftedArg, orbDiag, cplx, Matrix.diagonal_apply, Matrix.one_apply, Matrix.mulVec]
  split_ifs <;> ring

/-- At `E = 0`, `s = 0`, one site and one orbital, `g = i` (the value `msc(0+i0) = i`) is the positive branch. -/
example : IsPositiveBranch (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 0 (fun _ => Complex.I) := by
  have harg : shiftedArg (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 ((0 : ℝ) : ℂ) (fun _ => Complex.I) =
      (-Complex.I) • 1 := by
    ext p q
    simp [shiftedArg, orbDiag, cplx, Matrix.diagonal_apply, Matrix.one_apply, Matrix.mulVec]
    split_ifs <;> simp
  have hres : shiftedResolvent (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 ((0 : ℝ) : ℂ) (fun _ => Complex.I) =
      Complex.I • 1 := by
    rw [shiftedResolvent, harg]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, one_mul, show Complex.I * -Complex.I = 1 by ring_nf; simp, one_smul]
  refine ⟨by norm_num, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [harg]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_neg])
  · intro x; rw [hres]; simp [siteTrace]
  · intro x; simp [Matrix.mulVec, dotProduct]
  · rw [hres]
    have : twoRes (Complex.I • (1 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ)) (Complex.I • 1) = -1 := by
      ext x y; simp [twoRes]
    rw [this]
    have h2 : (1 : Matrix Unit Unit ℂ) - ((1 - 0 : ℝ) : ℂ) • (-1 * cplx 1) = (2 : ℂ) • 1 := by
      ext x y; simp [cplx]; norm_num
    rw [h2]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp)

/-- At `z = 3i/2`, `s = 0`, one site and one orbital, `g = i/2` is the upper solution (`g² + z g + 1 = 0`). -/
example : IsUpperSolution (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 (3 / 2 * Complex.I)
    (fun _ => Complex.I / 2) := by
  have harg : shiftedArg (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 (3 / 2 * Complex.I) (fun _ => Complex.I / 2) =
      (-(2 * Complex.I)) • 1 := by
    ext p q
    simp [shiftedArg, orbDiag, cplx, Matrix.diagonal_apply, Matrix.one_apply, Matrix.mulVec]
    split_ifs <;> ring
  have hres : shiftedResolvent (0 : Matrix (Unit × Fin 1) (Unit × Fin 1) ℂ) 1 0 (3 / 2 * Complex.I)
      (fun _ => Complex.I / 2) = (Complex.I / 2) • 1 := by
    rw [shiftedResolvent, harg]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, one_mul, show Complex.I / 2 * -(2 * Complex.I) = 1 by ring_nf; simp, one_smul]
  refine ⟨by simp, ⟨?_, ?_⟩, ?_⟩
  · rw [harg]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_neg])
  · intro x; rw [hres]; simp [siteTrace]
  · intro x; simp

example : walkLambda Complex.I Complex.I = -1 := by simp [walkLambda]

/-- At a real energy `E = 0` and `s = 0` on one site, `K⁺⁺ = (1/msc(0+i0)² - 0)⁻¹ = -1`. -/
example : walkKernel (1 : Matrix Unit Unit ℝ) 0 Complex.I Complex.I = -1 := by
  rw [walkKernel]
  refine Matrix.inv_eq_left_inv ?_
  ext x y; simp [walkLambda, cplx]

example : heightLength 1 0 = 1 := by simp [heightLength]

example : specGap Complex.I (-Complex.I) = 1 := by
  simp [specGap]; field_simp; norm_num

example : vStarPair Complex.I (-Complex.I) = 1 := by
  simp [vStarPair]; field_simp; norm_num

example : traceGap (fun _ : Unit => Complex.I) (fun _ => -Complex.I) = fun _ => 1 := by
  ext; simp [traceGap]; field_simp; norm_num

/-- The reference pair `(v_* 𝟙, K)` on one site at `τ = 1`, `Δ = 0`, `v_* = 1`, `K = 1` satisfies the Ward identities. -/
example : WardPair (1 : Matrix Unit Unit ℝ) 1 0 (fun _ => 1) 1 := by
  constructor <;> ext <;> simp [cplx, Matrix.mulVec, dotProduct]

example (X : Matrix Unit Unit ℂ) : continuation 1 0 X = X := by simp [continuation]

example (X : Matrix Unit Unit ℂ) : contFactorLeft 1 0 X = 1 := by simp [contFactorLeft]

example (X : Matrix Unit Unit ℂ) : contFactorRight 1 0 X = 1 := by simp [contFactorRight]

/-! ### Transforms, transfer, forms, distances -/

example : alphaTau 1 0 1 = 0 := by simp [alphaTau]

/-- When `v = v_* 𝟙` the transform is the identity. -/
example (𝒬 : Matrix Unit Unit ℂ) (τ : ℝ) (Δ vStar : ℂ) : transformT 𝒬 τ Δ vStar (fun _ => vStar) = 1 := by
  simp [transformT]

example : transformS (1 : Matrix Unit Unit ℝ) 1 = 1 := by simp [transformS]

example (X : Matrix Unit Unit ℂ) : centredC 1 1 X 1 = 1 - X := by simp [centredC, transformS, cplx]

example (X : Matrix Unit Unit ℂ) : centredCirc 1 1 0 1 X 1 = 1 - X := by
  simp [centredCirc, centredC, transformS, cplx, alphaTau]

/-- On one site `1 - S = 0`, so the energy form vanishes at `a = 0`. -/
example : energyForm (1 : Matrix Unit Unit ℝ) 1 0 = 0 := by simp [energyForm, cplx]

example : mixedEnergy (1 : Matrix Unit Unit ℝ) 1 0 1 = 0 := by simp [mixedEnergy, cplx]

example (X : Matrix Unit Unit ℂ) : transfer 1 1 X = 1 - X := by simp [transfer, cplx]

example (F : Matrix Unit Unit ℂ) : comparisonC 1 F = F := by simp [comparisonC]

example : refK (1 : Matrix Unit Unit ℝ) 1 = 0 := by simp [refK, cplx]

example : refF 1 (0 : Matrix Unit Unit ℂ) = 0 := by simp [refF]

example : refU (1 : Matrix Unit Unit ℝ) 1 1 = 0 := by simp [refU, refF, refK, cplx]

/-- On one site at `τ = 1`, `X = 1`: `𝒞 = 0 = 𝒰`, so the relative error is `0`. -/
example : relError (1 : Matrix Unit Unit ℝ) 1 1 1 = 0 := by
  simp [relError, refU, refF, refK, comparisonC, transfer, cplx]
  exact nonpos_iff_eq_zero.1 (sInf_le (by simp))

example : generalMinForm (1 : Matrix Unit Unit ℝ) 1 1 = 0 := by simp [generalMinForm, cplx]

/-- On one site (`1 - S = 0`) with `Ψ = 1` the objective is `(f - w)²`, minimized at `w = f`, which is the formula's value. -/
example (f w : Unit → ℝ) : generalMinObjective (1 : Matrix Unit Unit ℝ) 1 1 f w = (f () - w ()) ^ 2 := by
  simp [generalMinObjective, dotProduct, sq]

example (f : Unit → ℝ) : IsGeneralMinimizer (1 : Matrix Unit Unit ℝ) 1 1 f f := fun w' => by
  simp only [generalMinObjective, sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add, Matrix.one_mulVec]
  simp [dotProduct, mul_self_nonneg]

example (f : Unit → ℝ) : generalMinimizer (1 : Matrix Unit Unit ℝ) 1 1 f = f := by
  simp [generalMinimizer]

example : formP (1 : Matrix Unit Unit ℂ) = 1 := by simp [formP]

example : formU (1 : Matrix Unit Unit ℝ) 1 1 = 0 := by simp [formU, formP, generalMinForm, cplx]

/-- The distance of a datum from itself is `0`. -/
example (S : Matrix Unit Unit ℝ) (𝒬 : Matrix Unit Unit ℂ) (τ : ℝ) (Δ vStar : ℂ) (v : Unit → ℂ) (X : Matrix Unit Unit ℂ) :
    distOpp S 𝒬 τ Δ vStar v X v X = 0 := by
  simp only [distOpp, sub_self, matOpNorm, map_zero, norm_zero, mul_zero, ENNReal.ofReal_zero]
  have : (Matrix.diagonal fun _ : Unit => (0 : ℂ)) = 0 := by ext; simp
  simp only [this, zero_mul, map_zero, norm_zero, ENNReal.ofReal_zero, zero_add]
  exact nonpos_iff_eq_zero.1 (sInf_le (by simp))

example (τ η : ℝ) (X : Matrix Unit Unit ℂ) : distSame τ η X X = 0 := by simp [distSame, matOpNorm]

example (ℰ : Matrix Unit Unit ℂ) : interpUpsilon 1 ℰ = 1 := by simp [interpUpsilon]

example (Φ Ψ : Matrix Unit Unit ℂ) : interpW 0 Φ Ψ = Φ := by simp [interpW]

end QD
