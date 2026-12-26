module

public import QD.Defs.M11.Coefficients
public import QD.Defs.M11.Fields
public import QD.Defs.M11.Response

/-!
# Examples for the definitions of §16 (`QD/Defs/M11`)

Each definition is exhibited on a small object: one-site cubes, zero fields, constant functions. Weak examples: the cube and
stationary forms, the remainders and the coefficient predicates are exhibited at zero fields
or under the zero law, where they vanish; `IsDecayingSolution`, `IsCubeResponse` and `IsTestFunctionWithin` at zero data.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Matrix

namespace QD

/-! ### `Cube.lean` -/

example : siteValue (Λ := {0}) (fun _ => (2 : ℝ)) 0 = 2 := by simp [siteValue]

example : slidingAverage {0} 0 ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
  simp [slidingAverage, supDist]
  decide

example : massRatio (Λ := {0}) (fun _ => Complex.I) 1 ⟨0, by simp⟩ = 1 := by simp [massRatio]

example (𝒬 : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) : slidingTransform 𝒬 (fun _ => 1) = 1 := by
  simp [slidingTransform]

example : transposeSum (1 : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) = fun _ => 1 := by
  funext x
  simp [transposeSum]

example (S : Matrix ({0} : Finset Site) ({0} : Finset Site) ℝ) (𝒬 : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ)
    (g : ({0} : Finset Site) → ℂ) (G : Matrix (({0} : Finset Site) × Fin 1) (({0} : Finset Site) × Fin 1) ℂ) :
    slidingComparison S 𝒬 0 1 g G =
      (slidingTransform 𝒬 (massRatio g 1))ᵀ * transfer S 0 (twoRes G Gᴴ) * slidingTransform 𝒬 (massRatio g 1) := rfl

example (C : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) (hC : Cᵀ = C) : symPart C = C := by
  rw [symPart, hC, ← two_smul ℂ C, smul_smul]
  norm_num

example (S : Matrix ({0} : Finset Site) ({0} : Finset Site) ℝ) (τ : ℝ) :
    formRemainder S τ (energyForm S τ 0) = 0 := by simp [formRemainder]

example : clipTo 0 1 2 = 1 := by norm_num [clipTo]

example : massClipRadius 1 = 1 := by simp [massClipRadius]

example : radialClip 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  have h : matOpNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [matOpNorm, map_one]
    exact ContinuousLinearMap.norm_id
  simp [radialClip, h]

example : radialClip 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  have h : matOpNorm ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 2 := by
    rw [matOpNorm, map_smul, map_one, norm_smul]
    simp
  simp only [radialClip, h]
  norm_num [smul_smul]

example : radialClip 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  simp [radialClip, matOpNorm]

example : blockClipBound 1 0 = 1 := by
  have h0 : Site.toE 0 = 0 := by
    ext i
    simp [Site.toE]
  simp [blockClipBound, Site.norm, h0]

/-! ### `Inputs.lean` -/

example (μ : Measure Cond) [IsProbabilityMeasure μ] : IsProbabilityMeasure (inputLaw (M := 1) μ) := by
  unfold inputLaw
  infer_instance

example (ω : Input 1) : inputShift 0 ω = ω := by
  obtain ⟨c, w⟩ := ω
  simp only [inputShift, Prod.mk.injEq]
  refine ⟨by funext x j; simp [translate], ?_⟩
  funext ι
  rcases ι with ⟨x, a⟩ | ⟨⟨p, h⟩, r⟩ | ⟨⟨x, j⟩, a, b, r⟩ <;> simp [LatticeDirection.shift]

example (a : Fin 1) : LatticeDirection.site (M := 1) (.inl ((coordVec 0), a)) = coordVec 0 := rfl

example (a : Fin 1) : LatticeDirection.IsNear (M := 1) 0 0 (.inl (0, a)) := by
  have h0 : Site.toE 0 = 0 := by
    ext i
    simp [Site.toE]
  simp [LatticeDirection.IsNear, Site.norm, h0]

example (ω : Input 1) : InputsAgreeNear 1 0 ω ω := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

example : HasInputRadius (M := 1) 0 fun ω => ω.1 0 0 := by
  have h0 : Site.toE 0 = 0 := by
    ext i
    simp [Site.toE]
  exact fun ω ω' h => h.1 0 0 (Or.inl (by simp [Site.norm, h0]))

example (c : Cond) (Λ : Finset Site) : cubeInputOf (M := 1) c 0 Λ 1 = 0 := by simp [cubeInputOf]

open Classical in
example (s : ℝ) (z : ℂ) :
    IsUpperSolutionChoice (M := 1) s z fun c Λ H' =>
      if h : ∃ g, IsUpperSolution H' (walkMatrix c Λ) s z g then h.choose else 0 := by
  intro c Λ H' h
  dsimp only
  split_ifs
  exact h.choose_spec

example (E : ℝ) : auxParam E 1 = E + Complex.I := by simp [auxParam]

example : auxCube 1 0 = cube (-1) 1 := by
  simp [auxCube, cubeCenteredAt]
  rfl

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) (x : Site) :
    1 - massClipRadius 1 ≤ auxMass sol E J ω x := by
  simp only [auxMass, clipTo]
  exact le_max_left _ _

example (sol : UpperSolMap 1) (E J : ℝ) : massJ 0 sol E J = 0 := by simp [massJ]

/-! ### `Recon.lean` -/

example (R : Finset Site) : regionGrad R (WithLp.toLp 2 fun _ => (1 : ℝ)) = 0 := by
  ext b
  simp [regionGrad, regionGradFun]

example (R : Finset Site) (x : (LinearMap.ker (regionGrad R))ᗮ) :
    regionGradPerp R x = regionGrad R x := rfl

example (R : Finset Site) : regionPotential R 0 = 0 := by simp [regionPotential]

example (p : EdgeScalarField Site) : edgeValues {0} p = fun b => p b.1.1.1 (some b.1.2) := rfl

example : latticeBox 0 1 0 = {0} := by decide

example : sideInterval 0 0 2 2 1 = {1, 2} ∧ sideInterval 0 0 2 2 0 = ∅ := by decide

example : sideFirstIndex 0 0 2 = 0 ∧ sideLastIndex 0 0 3 2 = 1 := by decide

example : sideLo 0 0 3 2 = 1 ∧ sideHi 0 0 3 2 = 1 := by decide

example : sideInterval 0 0 3 2 1 = {1, 2, 3} := by decide

example : cubeBox 0 1 0 1 1 = {fun _ => 1} := by decide

example : LexLT 0 (coordVec 2) := by decide

example : stepValues 0 2 = [1, 2] ∧ stepValues 2 0 = [1, 0] := by decide

example : boxPath 0 (coordVec 0) = [0, coordVec 0] := by decide

example (J : ℝ) (Q : Finset Site) : reconU J Q 0 = 0 := by
  have he : edgeValues Q (0 : EdgeScalarField Site) = 0 := rfl
  funext x
  simp [reconU, he, regionPotential]

example (Q Q' : Finset Site) : adjacentB Q Q' 0 = 0 := by
  have he : edgeValues (Q ∪ Q') (0 : EdgeScalarField Site) = 0 := rfl
  simp [adjacentB, he, regionPotential, boxMean]

example (boxes : Site → Finset Site) (p : EdgeScalarField Site) : pathB boxes p [0] = 0 := by simp [pathB]

example (boxes : Site → Finset Site) (p : EdgeScalarField Site) (m : Site) : reconB boxes p m m = 0 := by
  simp [reconB]

example (J : ℝ) (boxes : Site → Finset Site) (p : EdgeScalarField Site) (m m' : Site) :
    meansTerm J boxes (fun _ _ => 0) p m m' = 0 := by simp [meansTerm]

/-! ### `Forms.lean` -/

example : unitField 0 none 0 none = 1 := by simp [unitField]

example (q : ℝ → ℝ) (hq : ∀ t, q t = t ^ 2) (a b : ℝ) : polarize q a b = a * b := by
  simp only [polarize, hq]
  ring

example : realOnSites (Λ := {0}) (fun _ _ => Complex.I) 0 0 = 0 := by simp [realOnSites]

example : matOnSites (Λ := {0}) (fun _ _ => (3 : ℝ)) 0 0 = 3 := by simp [matOnSites]

example : partitionTranslates 1 = {0} := by decide

example (S : Matrix ({0} : Finset Site) ({0} : Finset Site) ℝ) (𝒬 : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ)
    (g : ({0} : Finset Site) → ℂ) (G : Matrix (({0} : Finset Site) × Fin 1) (({0} : Finset Site) × Fin 1) ℂ) :
    cubeRemainder S 𝒬 0 1 g G = symPart (slidingComparison S 𝒬 0 1 g G) - energyForm S 0 0 := rfl

example (c : Cond) (Λ : Finset Site) : cubeDiagForm c Λ 0 = 0 := by simp [cubeDiagForm]

example (c : Cond) (a : Site) (n : ℕ) (J : ℝ) : cubeQuadB c a n J (fun _ _ => 0) 0 = 0 := by
  simp [cubeQuadB, cubeDiagForm, meansTerm]

example (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) : cubeFormB c a n J R 0 0 = 0 := by
  simp [cubeFormB, polarize]

example (c : Cond) (a : Site) (n : ℕ) (J E : ℝ) (H' : Matrix (cube a n × Fin 1) (cube a n × Fin 1) ℂ) (g : cube a n → ℂ)
    : cubeB c a n J E H' g 0 0 = 0 := by
  simp [cubeB, cubeFormB, polarize]

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) : auxRemainder sol E J ω ∅ = 0 := Subsingleton.elim _ _

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) (t m m' : Site) :
    statBlockRaw sol E J ω t m m' = matOnSites (radialClip (blockClipBound 1 (m' - m))
      (fun x y : auxCube J (fun i => (t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2) =>
        if x.1 ∈ latticeBox t ⌈J⌉₊ m ∧ y.1 ∈ latticeBox t ⌈J⌉₊ m' then
          auxRemainder sol E J ω _ x y else 0)) := rfl

example (sol : UpperSolMap 1) (E : ℝ) (ω : Input 1) (t : Site) :
    statBlock sol E 1 ω t 0 (2 • coordVec 0) = fun _ _ => 0 := by
  have hd : supDist (2 • coordVec 0) 0 = 2 := by decide
  rw [statBlock, hd, Real.one_rpow]
  norm_num

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) : statQuadB sol E J ω 0 = 0 := by
  have hu : ∀ Q, reconU J Q 0 = 0 := fun Q => by
    have he : edgeValues Q (0 : EdgeScalarField Site) = 0 := rfl
    funext x
    simp [reconU, he, regionPotential]
  have hb : ∀ boxes m m', reconB boxes 0 m m' = 0 := fun boxes m m' => by
    have ha : ∀ Q Q', adjacentB Q Q' 0 = 0 := fun Q Q' => by
      have he : edgeValues (Q ∪ Q') (0 : EdgeScalarField Site) = 0 := rfl
      simp [adjacentB, he, regionPotential, boxMean]
    simp [reconB, pathB, ha]
  simp [statQuadB, meansTerm, hu, hb]

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) : statFormB sol E J ω 0 0 = 0 := by
  simp [statFormB, polarize]

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) (x y : Site) (a b : Option (Fin 3)) :
    statKernel sol E J ω x a y b = statFormB sol E J ω (unitField x a) (unitField y b) := rfl

example (sol : UpperSolMap 1) (E J : ℝ) (ω : Input 1) : statApplyLattice sol E J ω 0 = 0 := by
  funext x a
  simp [statApplyLattice]

/-! ### `Coefficients.lean` -/

example (F G : Input 1 → Fin 2 → ℝ) : stInner 0 F G = 0 := by simp [stInner]

example (F : Input 1 → Fin 2 → ℝ) : stNorm 0 F = 0 := by simp [stNorm, stInner]

example (sol : UpperSolMap 1) (E J : ℝ) : statApply sol E J 0 = 0 := by
  funext ω a
  simp [statApply]

example (sol : UpperSolMap 1) (E J : ℝ) (F : Input 1 → Option (Fin 3) → ℝ) : stEnergy 0 sol E J F = 0 := by
  simp [stEnergy, stInner]

example (P : Measure (Input 1)) : (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) ∈ stGradients P := by
  refine ⟨0, MemLp.zero, ?_⟩
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 P] with ω hω
  rw [hω]
  ext i
  simp

example (P : Measure (Input 1)) : stGradients P ⊆ stGradClosure P :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

example (P : Measure (Input 1)) : gradProj P 0 = 0 := map_zero _

example (u : Input 1 → EuclideanSpace ℝ (Fin 3)) (w : Input 1 → ℝ) (ω : Input 1) :
    edgeScalarOf 0 u w ω none = w ω := rfl

example (sol : UpperSolMap 1) (E J : ℝ) (ξ : Fin 3 → ℝ) : coeffQuadJ 0 sol E J ξ = 0 := by
  simp [coeffQuadJ, stEnergy, stInner]

example (sol : UpperSolMap 1) (E J : ℝ) : IsCoeffMatrixJ 0 sol E J 0 := by
  refine ⟨Matrix.isSymm_zero, fun ξ => ?_⟩
  simp [coeffQuadJ, stEnergy, stInner]

example (sol : UpperSolMap 1) (E J : ℝ) (ξ : Fin 3 → ℝ) : IsCoeffMinimizer 0 sol E J ξ 0 0 := by
  simp [IsCoeffMinimizer, coeffQuadJ, stEnergy, stInner]

/-! ### `Fields.lean` -/

example (x : Site) : latticeShift (coordVec 0) x = x + coordVec 0 := rfl

example (a : ℝ) : fieldGrad latticeShift (fun _ => a) = 0 := by
  funext x i
  simp [fieldGrad]

example : fieldDiv latticeShift 0 = 0 := map_zero _

example (a : ℝ) : fieldLap latticeShift (fun _ => a) = 0 := by
  funext x
  simp [fieldLap, fieldGrad, fieldDiv]

example : edgewise (α := Site) 1 = id := by
  funext v x i
  simp [edgewise]

example : tensorDiv latticeShift 0 = 0 := by
  funext x i
  simp [tensorDiv]

example (R : ℕ) : phiR R 0 = 1 ∧ upsilonR R 0 = ((R : ℝ) ^ 2 - 1) / 18 := by simp [phiR, upsilonR]

example (R : ℕ) : phiRPoly R =
    C ((R : ℝ) ^ 4)⁻¹ * (contract 2 (Chebyshev.U ℝ ((R : ℤ) - 1) ^ 4)).comp (1 - C (1 / 12 : ℝ) * X) := rfl

example (R : ℕ) : upsilonRPoly R * X = 1 - phiRPoly R - C ((1 - phiRPoly R).coeff 0) := by
  rw [upsilonRPoly, eq_sub_iff_add_eq, divX_mul_X_add]

example (R : ℕ) : phiROp latticeShift R = aeval (fieldLap latticeShift) (phiRPoly R) := rfl

example (R : ℕ) : upsilonROp latticeShift R = aeval (fieldLap latticeShift) (upsilonRPoly R) := rfl

example (R : ℕ) (p : EdgeScalarField Site) (x : Site) : projR latticeShift R p x none = p x none := rfl

example : boxRms (κ := Fin 1) {0} (fun _ _ => 2) = 2 := by
  simp [boxRms]

/-! ### `Response.lean` -/

example (r : ℝ) : sampleScaled r (fun _ => (1 : ℂ)) 0 = 1 := rfl

example : scaledInner (ι := Fin 1) 1 (fun _ => 1) (fun _ => 1) = 1 := by simp [scaledInner]

example : scaledNorm (ι := Fin 1) 1 0 = 0 := by simp [scaledNorm]

example : IsTestFunctionWithin 0 0 := by
  refine ⟨contDiff_const, ?_, fun k _ x => ?_⟩
  · simp [tsupport]
  · simp

example (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) : IsDecayingSolution a ρ ζ 0 0 := by
  refine ⟨contDiff_const, fun x => ?_, tendsto_const_nhds⟩
  simp [secondPartial]

example (r τ : ℝ) (Cs : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) :
    cubeResponseMatrix r τ Cs (fun _ => 1) 0 = ((r ^ 2 * τ : ℝ) : ℂ) • Cs := by simp [cubeResponseMatrix]

example (T : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) (r : ℝ) : cubeSource T r 0 = 0 := by
  simp only [cubeSource, sampleScaled, Pi.zero_apply]
  exact Matrix.mulVec_zero _

example (r τ : ℝ) (Cs T : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) (ζ : ℂ) : IsCubeResponse r τ Cs T ζ 0 0 := by
  simp only [IsCubeResponse, cubeSource, sampleScaled, Pi.zero_apply, Matrix.mulVec_zero]
  exact (Matrix.mulVec_zero _).symm

example (ξ : EuclideanSpace ℝ (Fin 3)) : fourierR3 0 ξ = 0 := by simp [fourierR3]

end QD
