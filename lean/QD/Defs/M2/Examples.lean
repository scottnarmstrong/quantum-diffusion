module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.Ito
public import QD.Defs.M2.Displacement
public import QD.Defs.M2.Localization

/-!
# Examples for the definitions of §6 (`QD/Defs/M2`)

Brownian families: Mathlib has no construction of Brownian motion at this pin, so the example of `QD.IsBrownianFamily` is the
family of the lattice with `M = 0` orbitals (no directions), with the trivial filtration. A family with `M ≥ 1` exists once the
existence of Brownian motion is available (a separate statement). The deterministic coefficients of the Itô formula are evaluated
at
`s = 1` (no shift), where the modified directions are the directions themselves.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexOrder

namespace QD

/-! ### Roots and directions -/

/-- The bond `{0, e₀}` of the set `{0, e₀}`. -/
private def exampleBond : BondIndex ({0, coordVec 0} : Finset (Fin 3 → ℤ)) :=
  ⟨(⟨0, by simp⟩, 0), by simp⟩

example : exampleBond.upper = ⟨coordVec 0, by simp⟩ := by
  apply Subtype.ext; simp [exampleBond, BondIndex.upper]

example : Root.site (.inr exampleBond) = ⟨0, by simp⟩ := rfl

example (S : Matrix ({0, coordVec 0} : Finset (Fin 3 → ℤ)) _ ℝ) :
    rootMatrix S (.inr exampleBond) ⟨0, by simp⟩ ⟨coordVec 0, by simp⟩ = S ⟨0, by simp⟩ ⟨coordVec 0, by simp⟩ := by
  simp [rootMatrix, exampleBond, BondIndex.upper]

example (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (x : ({0} : Finset (Fin 3 → ℤ))) :
    rootMatrix S (.inl x) x x = S x x := by simp [rootMatrix]

example (x : ({0} : Finset (Fin 3 → ℤ))) (a : Fin 1) :
    CubeDirection.root (.inl (x, a) : CubeDirection {0} 1) = .inl x := rfl

example (x : ({0} : Finset (Fin 3 → ℤ))) (a : Fin 1) :
    CubeDirection.toLattice (.inl (x, a) : CubeDirection {0} 1) = .inl (x.1, a) := rfl

example : hermPair (0 : Fin 2) 1 Complex.I 1 0 = -Complex.I := by simp [hermPair]

/-- On one site with `S = 1` and one orbital, the diagonal direction is the identity. -/
example (x : ({0} : Finset (Fin 3 → ℤ))) :
    direction (M := 1) (1 : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (.inl (x, 0)) = 1 := by
  ext p q
  have hp : p = (x, 0) := Subsingleton.elim _ _
  have hq : q = (x, 0) := Subsingleton.elim _ _
  subst hp hq
  simp [direction]

/-- With no orbitals the Brownian motion on a cube is the empty matrix. -/
example {Ω : Type*} (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ) (W : LatticeDirection 0 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (ω : Ω) : hermitianBM S W s ω = 0 :=
  Subsingleton.elim _ _

/-- The lattice family with no orbitals (no directions) is Brownian for the trivial filtration. -/
example : IsBrownianFamily (Measure.dirac ()) (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
    (fun (_ : LatticeDirection 0) (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) := by
  refine ⟨inferInstance, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i, fun t => indep_bot_right _⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  simp [Finset.eq_empty_of_isEmpty S]

/-- With no orbitals every constant input defines a Brownian interval. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix ({0} : Finset (Fin 3 → ℤ)) _ ℝ)
    (W : LatticeDirection 0 → ℝ≥0 → Ω → ℝ) :
    IsBrownianInterval ℱ S W (fun _ _ => 0) 0 1 :=
  ⟨measurable_const, fun _ => Matrix.isHermitian_zero, fun _ _ _ _ => Subsingleton.elim _ _⟩

/-! ### Coefficients of the Itô formula, at `s = 1` -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

example (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : siteTraces Z x = siteTrace Z x := rfl

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : traceSolve S 1 G = 1 := by
  simp [traceSolve]

example (S : Matrix Λ Λ ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    traceCoeff S 1 G V = -siteTraces (G * V * G) := by simp [traceCoeff, traceSolve]

example (S : Matrix Λ Λ ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : modDirection S 1 G V = V := by
  simp [modDirection]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : upsilonZero S 1 G b = 0 := by
  simp [upsilonZero, modDirection]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : rootTraceDrift S 1 G b = 0 := by
  have h : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by ext; simp [siteTraces, siteTrace]
  simp [rootTraceDrift, upsilonZero, modDirection, h]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : upsilon S 1 G b = 0 := by
  simp [upsilon, upsilonZero, modDirection]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : rootDrift S 1 G b = 0 := by
  simp [rootDrift, upsilon, upsilonZero, modDirection]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : resolventDrift S 1 G = 0 := by
  simp [resolventDrift, upsilon, upsilonZero, modDirection]

example (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : inputTraceDrift S 1 G 0 = 0 := by
  have h : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by ext; simp [siteTraces, siteTrace]
  simp [inputTraceDrift, h]

example (S : Matrix Λ Λ ℝ) (G Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : inputDrift S 1 G Hdr = -(G * Hdr * G) := by
  simp [inputDrift]

example (S : Matrix Λ Λ ℝ) (s : ℝ) (ι : CubeDirection Λ M) : resolventNoise S s 0 ι = 0 := by
  simp [resolventNoise]

example (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) : pairNoise S 1 0 0 ι = 0 := by
  ext x y; simp [pairNoise, resolventNoise, twoRes]

example (S : Matrix Λ Λ ℝ) (b : Root Λ) : pairRootDrift (M := M) S 1 0 0 b = 0 := by
  ext x y; simp [pairRootDrift, twoRes, rootDrift]

/-! ### Displacements -/

example : multiIndexAbs ![1, 2, 0] = 3 := by decide

example : multiIndexFact ![1, 2, 3] = 12 := by decide

example : displacementMonomial ![1, 2, 0] ![2, 3, 5] = 18 := by decide

example : IsDenominatorSeq fun _ => 1 := ⟨fun _ => one_pos, rfl⟩

example (Z : Matrix Λ Λ ℂ) : siteDisplace 0 Z = Z := by
  ext x y; simp [siteDisplace, displacementMonomial]

example (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : orbDisplace 0 Z = Z := by
  ext p q; simp [orbDisplace, displacementMonomial]

example (Z : Matrix Λ Λ ℂ) : siteDisplaceNorm (fun _ => 1) 0 Z = Z := by
  ext x y; simp [siteDisplaceNorm, siteDisplace, displacementMonomial]

example (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : orbDisplaceNorm (fun _ => 1) 0 Z = Z := by
  ext p q; simp [orbDisplaceNorm, orbDisplace, displacementMonomial]

example : splitCoeff (fun _ => 1) 0 0 0 = 1 := by simp [splitCoeff, multiIndexFact]

example (k : Fin 3 → ℕ) : IsPureSplit k 0 0 := Or.inl (by simp)

example : familyVariance (fun _ : Unit => (0 : Matrix Unit Unit ℂ)) = 0 := by
  simp [familyVariance, matOpNorm]

example : dilation (0 : Matrix Unit Unit ℂ) = 0 := by simp [dilation]

/-! ### Localization -/

/-- On one site `1 - S = 0`, and `ℰ = 1` is a spectral function of `1 - S` above the floor `min(1, r²(1 - S)) = 0`. -/
example (r : ℝ) : IsEnergyFloor (1 : Matrix Unit Unit ℝ) 1 r 1 := by
  have h0 : (1 : Matrix Unit Unit ℂ) - cplx 1 = 0 := by simp [cplx]
  refine ⟨Matrix.isSymm_one, ⟨fun _ => 1, by rw [h0, cfc_apply_zero]; simp⟩, ?_⟩
  rw [h0, cfc_apply_zero]
  simpa using Matrix.PosSemidef.one

example (Z : Matrix Unit Unit ℂ) : anchoredPart Z () {((), ())} = 0 := by simp [anchoredPart]

example : IsHorizonMesh 1 0 1 {1} := by
  refine ⟨by simp, by simp, fun s h0 h1 => ⟨1, by simp, by linarith, by linarith⟩⟩

example : nextHorizon {1} 0 = 1 := by
  have : {t : ℝ | t ∈ ({1} : Finset ℝ) ∧ 0 ≤ t} = {1} := by
    ext t
    change t ∈ ({1} : Finset ℝ) ∧ 0 ≤ t ↔ t = 1
    rw [Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ zero_le_one⟩⟩
  rw [nextHorizon, this, csInf_singleton]

/-- One orbital: the single unit vector `e₀` is a `2`-net of the unit sphere of `ℂ¹`. -/
example : IsSphereNet 1 2 {EuclideanSpace.single 0 1} := by
  refine ⟨by simp, fun u hu => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  calc ‖u - EuclideanSpace.single 0 1‖ ≤ ‖u‖ + ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [hu]; norm_num

/-- There is no unit vector in `ℂ⁰`, so the empty set is an `ε`-net. -/
example (ε : ℝ) : IsSphereNet 0 ε ∅ := by
  refine ⟨by simp, fun u hu => ?_⟩
  have : u = 0 := Subsingleton.elim _ _
  simp [this] at hu

example (G : Matrix ((∅ : Finset (Fin 3 → ℤ)) × Fin 1) _ ℂ) :
    extendByZero (Λ₁ := {0}) G = 0 := by
  ext p q; simp [extendByZero]

example (g : ℂ) : agreementWeight g g = 0 := by simp [agreementWeight]

/-- For the unitary `Z_b = 1` and `β₀ = 1`, the polynomial inverse is `1 = Z_b⁻¹` for every `k ≥ 1`. -/
example (k : ℕ) (hk : 1 ≤ k) : polyInverse (1 : ℂ) k (1 : Matrix Unit Unit ℂ) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [polyInverse, add_comm, Finset.sum_range_succ']
  simp

end QD
