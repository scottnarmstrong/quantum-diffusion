module

public import QD.Defs.M9.Parameters
public import QD.Defs.M9.Scalar
public import QD.Defs.M9.Replacement
public import QD.Defs.M9.Smoothing
public import QD.Defs.M9.Tests
public import QD.Defs.M9.Removal
public import QD.Defs.M9.Event
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples for the definitions of §14 (`QD/Defs/M9`)

Each definition is exhibited on a small object. Where no cheap non-degenerate example exists, the example is degenerate and the
docstring says so.
-/

@[expose] public section

open scoped Matrix ContDiff

namespace QD

/-! ### Parameters -/

/-- An admissible choice of the parameters (14.3). -/
private noncomputable def exampleParams : M9.Params where
  ν₀ := 10 ^ (-16 : ℤ)
  b := 10 ^ 20
  b₃ := 10 ^ 21
  qStar := 1
  m := 1
  q₀ := 10 ^ 14
  b₀ := 10 ^ 23
  b₄ := 10 ^ 28
  b₅ := 10 ^ 31
  qMid := 10 ^ 15
  γ₁ := 10 ^ (-23 : ℤ)
  γ₂ := 1
  B := 10 ^ 90
  γ₄ := 10 ^ (-95 : ℤ)

example : exampleParams.Admissible := by
  simp only [M9.Params.Admissible, exampleParams, M9.Params.Bs, M9.Params.B₀, M9.Params.b₁, M9.Params.γ, M9.Params.γ₃]
  norm_num

/-- Count parameters satisfying the literal conditions of §14.1. -/
private def exampleCountParams : M9.CountParams where
  kStar := 1
  νStar := 1
  cRad := 100
  D₁ := 1
  Ccnt := 21
  cBox := 1
  NStar := 1

example : exampleCountParams.Admissible := by
  simp only [M9.CountParams.Admissible, exampleCountParams]
  norm_num

/-- Count parameters for the proof of Theorem 3.3, with `k_* = 3`. -/
private noncomputable def exampleRunCountParams : M9.CountParams where
  kStar := 3
  νStar := 10 ^ (-31 : ℤ)
  cRad := 10 ^ 4 * (10 ^ 100) ^ 3
  D₁ := (10 ^ 100) ^ 3
  Ccnt := 100 * (10 ^ 100) ^ 3
  cBox := 1
  NStar := 4

example : M9.RunConfidences exampleParams exampleRunCountParams 0 0 10 126 ((10 ^ 100) ^ 3) := by
  simp only [M9.RunConfidences, exampleParams, exampleRunCountParams, M9.Params.γ]
  norm_num

example (Ccnt : ℝ) : countTheta Ccnt (Real.exp 1) = Ccnt := by simp [countTheta]

example (Csel : ℝ) : selTheta Csel (Real.exp 1) = Csel := by simp [selTheta]

/-- At `M = 1`, `B = 2`: `J₀ = e ≤ 3 < e² = J₁`, so `J₀` is the largest level below `3`. -/
example : IsLargestLevelBelow 1 2 3 0 := by
  have h0 : lengthJ 1 2 0 = Real.exp 1 := by simp [lengthJ]
  have h1 : lengthJ 1 2 1 = Real.exp 2 := by
    rw [show lengthJ 1 2 1 = lengthJ 1 2 0 ^ (2 : ℝ) from rfl, h0, ← Real.exp_mul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h0]; linarith [Real.exp_one_lt_d9]
  · rw [h1]
    have := Real.add_one_le_exp (2 : ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]

/-! ### The scalar shift -/

example (J E : ℝ) : normalizedShift J E * ((√(timeOf J) : ℝ) : ℂ) = scalarShift J E * ((√(timeOf J) : ℝ) : ℂ) /
    ((√(timeOf J) : ℝ) : ℂ) := by
  simp [normalizedShift, div_mul_eq_mul_div]

/-- `G⁰` is C2's resolvent at the scalar shift. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (J E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    scalarResolvent J E H' = matResolvent H' (scalarShift J E) := rfl

/-- At `J = e`, `M = 1`: `⌊3 · 1 / log e⌋ = 3`. -/
example : countRadius 3 (Real.exp 1) 1 = 3 := by simp [countRadius]

/-- On the empty cube the crude bounds of (14.1) hold with any parameters (degenerate). -/
example (Cpr ν₀ q₀ : ℝ) (G : Matrix ((∅ : Finset (Fin 3 → ℤ)) × Fin 1) ((∅ : Finset (Fin 3 → ℤ)) × Fin 1) ℂ) :
    IsR1Bounds Cpr ν₀ q₀ 1 0 G := by
  refine ⟨?_, fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩
  simp [matOpNorm]

/-! ### Replacement, corrections, tails -/

private theorem matOpNorm_one_unit : matOpNorm (1 : Matrix Unit Unit ℂ) = 1 := by
  simp [matOpNorm]

private theorem matOpNorm_zero_unit : matOpNorm (0 : Matrix Unit Unit ℂ) = 0 := by
  simp [matOpNorm]

/-- At `τ = 0` on one site: `T = Id`, `X = X⁺⁺ = 0` satisfy (14.11) with the constant `1`. -/
example : FactorBounds (1 : Matrix Unit Unit ℝ) 0 1 1 0 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [matOpNorm_one_unit, matOpNorm_zero_unit]

/-- On a one-site cube no pair of sites is at distance `> 0`: both tails beyond `0` vanish. -/
example (G : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) (({0} : Finset (Fin 3 → ℤ)) × Fin 1) ℂ) :
    BlockTailsAtMost 0 0 G := by
  have hxy : ∀ x y : ({0} : Finset (Fin 3 → ℤ)), x = y := fun x y => Subsingleton.elim x y
  refine ⟨?_, ?_⟩ <;>
  · refine Real.iSup_le (fun x => ?_) le_rfl
    refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
    simp only [Finset.mem_filter] at hy
    have := hy.2
    rw [hxy x y] at this
    simp [supDist] at this

/-- The zero correction (degenerate: `𝒜 = ∅`). -/
example {Λ : Finset (Fin 3 → ℤ)} : IsSmallCorrection (M := 1) (Λ := Λ) 1 1 0 := by
  have hb : ∀ x y : Λ, block (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) x y = 0 := fun _ _ => rfl
  have h : blockSupport (0 : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) = ∅ := by
    simp [blockSupport, hb]
  refine ⟨Matrix.isHermitian_zero, fun _ _ _ _ => hb _ _, by simp, ?_, ?_⟩
  · simp [h]
  · simp [matOpNorm]

/-- `QD.hermitianBM` is `QD.coordMatrix` at the values of the lattice paths. -/
example {Ω : Type*} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → NNReal → Ω → ℝ)
    (s : NNReal) (o : Ω) : hermitianBM S W s o = coordMatrix S (fun ι => W ι.toLattice s o) := rfl

/-- Replacing the group of the empty box changes nothing; replacing every group gives the copy. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (w w' : CubeDirection Λ M → ℝ) : replaceCoords ∅ w w' = w := by
  funext ι; simp [replaceCoords]

example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (w w' : CubeDirection Λ M → ℝ) : replaceCoords Λ w w' = w' := by
  funext ι; simp [replaceCoords, (ι.root.site).2]

example : enlargeSites {0} {0} 0 = {0} := by
  ext y
  simp only [enlargeSites, Finset.mem_filter, Finset.mem_singleton, exists_eq_left, and_iff_left_iff_imp]
  rintro rfl
  simp [supDist]

/-- A matrix lies within the whole cube in both indices, exactly. -/
example {Λ : Finset (Fin 3 → ℤ)} (Y : Matrix Λ Λ ℂ) : IsLocalizedWithin Λ 0 Y := by
  have : restrictSites Λ Y = Y := by
    ext x y; simp [restrictSites]
  simp [IsLocalizedWithin, this, matOpNorm]

example {Λ : Finset (Fin 3 → ℤ)} (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) : entryMultiplier (fun _ => 1) a i Y = Y := by
  ext x y; simp [entryMultiplier]

example {Λ : Finset (Fin 3 → ℤ)} (f : Λ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hΛ : Λ = {0}) : IsSupportedInBox r f := by
  refine ⟨0, fun x _ => ?_⟩
  have hx : x.1 = 0 := by simpa [hΛ] using x.2
  have h0 : supDist 0 x.1 = 0 := by
    rw [hx]
    exact (Finset.sup_eq_bot_iff _ _).mpr fun _ _ => by simp
  rw [h0]
  exact_mod_cast hr

/-! ### The antisymmetric part -/

example : smoothingRatio 2 2 = 1 := by norm_num [smoothingRatio]

example {σ : Type*} [Fintype σ] [DecidableEq σ] (P C : Matrix σ σ ℂ) : smoothingW 1 P C = P := by
  simp [smoothingW]

example {σ : Type*} [Fintype σ] [DecidableEq σ] : smoothingPsi 1 (1 : Matrix σ σ ℂ) = 1 := by
  simp [smoothingPsi]

example {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Matrix σ σ ℝ) (w : σ → ℂ) : smoothedPotential 0 S w = w := by
  simp [smoothedPotential]

/-- The local energy of the zero potential vanishes. -/
example {Λ : Finset (Fin 3 → ℤ)} (Jm bp : ℝ) (S : Matrix Λ Λ ℝ) (Q : Finset (Fin 3 → ℤ)) : localEnergy Jm bp S 0 Q = 0 := by
  simp [localEnergy, smoothedPotential, siteNormSqOn, gradNormSqOn]

example : boxAbout {0} 0 0 = {0} := by
  ext y
  simp only [boxAbout, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl
  simp [supDist]

/-- The continued transfer of `X = 0` is the identity. -/
example {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Matrix σ σ ℝ) (Jm Jp : ℝ) : continuedTransfer S Jm Jp 0 = 1 := by
  simp [continuedTransfer, transfer, continuation]

/-! ### Tests with alternating slopes -/

/-- The partition of each side of the one-site cube `cube a₀ 1` into its single site. -/
private noncomputable def exampleSides (a₀ : Fin 3 → ℤ) : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + (1 : ℕ))) :=
  fun i => Finpartition.indiscrete (by simp)

example (a₀ : Fin 3 → ℤ) : IsAuxSidePartitions 1 a₀ 1 (exampleSides a₀) := by
  intro i I hI
  simp only [exampleSides, Finpartition.indiscrete_parts, Finset.mem_singleton] at hI
  subst hI
  refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩ <;> norm_num

example (a₀ : Fin 3 → ℤ) :
    IsBoxOffset (exampleSides a₀) (fun i => Finset.Icc (a₀ i + 1) (a₀ i + (1 : ℕ)))
      (fun i => Finset.Icc (a₀ i + 1) (a₀ i + (1 : ℕ))) 0 := by
  intro i
  simp [exampleSides]

example : productBox (fun _ => ({1} : Finset ℤ)) = {fun _ => 1} := by
  simp [productBox]

example {Λ : Finset (Fin 3 → ℤ)} (Y : Matrix Λ Λ ℝ) : rectRestrict Λ Λ Y = Y := by
  ext x y; simp [rectRestrict]

example {Λ : Finset (Fin 3 → ℤ)} (f : Λ → ℝ) (u : ℝ) : cellResidual ∅ f u = 0 := by
  funext x; simp [cellResidual]

example (c : ℝ) (x : Fin 3 → ℤ) : forwardGrad (fun _ => c) x = 0 := by
  funext j; simp [forwardGrad]

/-- On the one-site cube the Neumann Laplacian vanishes (no internal bonds). -/
example : neumannLaplacian {0} = 0 := by
  ext x y
  have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  simp [neumannLaplacian, IsNNBond, hx]

example {Λ : Finset (Fin 3 → ℤ)} : spectralProj (0 : Matrix Λ Λ ℝ) Set.univ = 1 := by
  simp [spectralProj]

example {Λ : Finset (Fin 3 → ℤ)} (a q : ℝ) : bandLow (Λ := Λ) a q 0 = 0 := by simp [bandLow]

example {Λ : Finset (Fin 3 → ℤ)} (a q : ℝ) : bandMid (Λ := Λ) a q 0 = 0 := by simp [bandMid]

example {Λ : Finset (Fin 3 → ℤ)} (a q : ℝ) : bandHigh (Λ := Λ) a q 0 = 0 := by simp [bandHigh]

example : realSupDist 0 0 = 0 := by simp [realSupDist]

example : realBox 0 0 = {0} := by
  ext x; simp [realBox, le_antisymm_iff, Pi.le_def]

/-- The indicator of one site is a cutoff family on the one-site cube (one cutoff, `a = 1`, `C = 1`). -/
example : IsSquareCutoffFamily (ι := Unit) {0} 1 1 (fun _ x => if x = 0 then 1 else 0) (fun _ => 0) := by
  refine ⟨fun x hx => by simp_all, fun _ x hx => ?_, fun _ x y => ?_, fun x => ?_⟩
  · have : x = 0 := by by_contra h; simp [h] at hx
    simp [this, realSupDist]
  · by_cases hxy : x = y
    · subst hxy; simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h; push Not at h; exact hxy (funext h)
      have h1 : (1 : ℝ) ≤ supDist x y := by
        have : 1 ≤ (x i - y i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)
        exact_mod_cast le_trans this (Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i))
      have h2 : |(if x = 0 then (1 : ℝ) else 0) - (if y = 0 then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      simpa using h2.trans h1
  · simpa using (Finset.card_le_univ (Finset.univ.filter fun _ : Unit => x ∈ realBox 0 (5 * 1)))

example {Λ : Finset (Fin 3 → ℤ)} (a₀ : Fin 3 → ℤ) (n : ℕ) (v : Λ → ℝ) : evenGradMean a₀ n v ∅ = 0 := by
  simp [evenGradMean]

example : triangleWave 4 0 = 0 := by
  have : Int.fract ((0 + 4 / 4) / 4 : ℝ) = 1 / 4 := by
    rw [Int.fract_eq_self.mpr] <;> norm_num
  simp only [triangleWave, this]
  norm_num

/-- The normalized smooth bump of radii `1/2 < 1` about `0` is a mollifier kernel. -/
example : IsMollifierKernel ((⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed MeasureTheory.volume) := by
  set f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f.contDiff_normed, fun t => f.nonneg_normed t, f.integral_normed, fun t ht => ?_⟩
  have : t ∈ Function.support (f.normed MeasureTheory.volume) := ht
  rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact this.le

/-- With the zero kernel the convolution vanishes (degenerate: the zero kernel is not a mollifier). -/
example (a q t : ℝ) : smoothedTriangle 0 a q t = 0 := by
  simp [smoothedTriangle]

example : eucNorm (Pi.single 0 1) = 1 := by
  simp [eucNorm, Fin.sum_univ_three]

example (φ : ℝ → ℝ) (ψ : (Fin 3 → ℤ) → ℝ) (θ : ℝ) (x : Fin 3 → ℤ) : slopeBump φ ψ 0 θ x = 0 := by
  simp [slopeBump]

example (φ : ℝ → ℝ) (ψ : (Fin 3 → ℤ) → ℝ) (θ : ℝ) (x : Fin 3 → ℤ) : slopeMultiplier φ ψ 0 θ x = ψ x := by
  simp [slopeMultiplier]

/-- With `bᵢ = 0` and `tᵢ = 1`: `fᵢ = w₂ + w'` and `w̃ᵢ = w₂`. -/
example {Λ : Finset (Fin 3 → ℤ)} (w₂ w' : Λ → ℝ) : localTest 0 1 w₂ w' = w₂ + w' := by
  funext x; simp [localTest]

example {Λ : Finset (Fin 3 → ℤ)} (w₂ : Λ → ℝ) : localTrial 0 1 w₂ = w₂ := by
  funext x; simp [localTrial]

example {Λ : Finset (Fin 3 → ℤ)} (c : ℝ) (x : Λ) (j : Fin 3) : edgeGrad (fun _ : Λ => c) x j = 0 := by
  by_cases h : x.1 + coordVec j ∈ Λ <;> simp [edgeGrad, M7.extendZero, h]

/-! ### Subcubes and the removal of the correction -/

/-- The subcube of the full side is the cube itself. -/
example (a₀ x : Fin 3 → ℤ) (n : ℕ) : inwardSubcube a₀ n x n = cube a₀ n := by
  simp only [inwardSubcube]
  congr 1
  funext i
  simp

example {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) : supportInverse 0 G = 0 := by
  simp [supportInverse]

example {ι : Type*} [Fintype ι] [DecidableEq ι] (G D : Matrix ι ι ℂ) : neumannPartial G D 1 = G := by
  simp [neumannPartial]

/-- At the fixed point `w = 0` the trial trace map vanishes when `g̃` solves the equation of the shifted resolvent. -/
example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E : ℝ)
    (g : Λ → ℂ) (hg : SolvesShifted H' S s (E : ℂ) g) : trialTraceMap H' S s E g 0 = 0 := by
  funext x
  simp [trialTraceMap, ← hg.2 x]

/-! ### The event and the induction hypothesis -/

section Event

variable {Λ' : Finset (Fin 3 → ℤ)}


/-- The event unfolds to the requirements at `H'` and at its entrywise conjugate. -/
example [Nonempty Λ'] (S : Matrix Λ' Λ' ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ')
    (Z : List ℂ) (a e C ε N : ℝ) (H' : Matrix (Λ' × Fin 1) (Λ' × Fin 1) ℂ) :
    M9Event S p Cpr Cemp J n j E 𝒢 Z a e C ε N H' ↔
      M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N H' ∧
        M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N (entrywiseConj H') := Iff.rfl

/-- A non-Hermitian matrix (`i·Id` on one site) fails the requirements of the event. -/
example (S : Matrix ({0} : Finset (Fin 3 → ℤ)) ({0} : Finset (Fin 3 → ℤ)) ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n j : ℕ)
    (E : ℝ) (𝒢 : Finpartition ({0} : Finset (Fin 3 → ℤ))) (Z : List ℂ) (a e C ε N : ℝ) :
    ¬ M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N
      (Complex.I • (1 : Matrix (({0} : Finset (Fin 3 → ℤ)) × Fin 1) (({0} : Finset (Fin 3 → ℤ)) × Fin 1) ℂ)) := by
  rintro ⟨hH, -⟩
  have h := congrFun (congrFun hH (⟨0, by simp⟩, 0)) (⟨0, by simp⟩, 0)
  simp [Matrix.conjTranspose_apply, Complex.ext_iff] at h
  norm_num at h

/-- The conclusions of Lemma 14.20 and of Lemma 14.21 contain the common clauses (`QD.M9RealClauses`); the event at level `0`
requires those of Lemma 14.21. These examples only unfold the definitions (a non-degenerate instance needs an explicit positive
branch with all the bounds). -/
example (S : Matrix Λ' Λ' ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ') (a e C ε N : ℝ)
    (H' : Matrix (Λ' × Fin 1) (Λ' × Fin 1) ℂ) (g : Λ' → ℂ) (h : M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g) :
    M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H' g := h.1

example (S : Matrix Λ' Λ' ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ') (a e C ε N : ℝ)
    (H' : Matrix (Λ' × Fin 1) (Λ' × Fin 1) ℂ) (g : Λ' → ℂ) (h : M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g) :
    M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H' g := h.1

/-- The extra requirements contain the repeated inverse bound at `E`. -/
example [Nonempty Λ'] (S : Matrix Λ' Λ' ℝ) (p : M9.Params) (Cpr J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ') (Z : List ℂ)
    (C ε N : ℝ) (H' : Matrix (Λ' × Fin 1) (Λ' × Fin 1) ℂ) (g : Λ' → ℂ) (gZ : ℂ → Λ' → ℂ)
    (h : M9ExtraClauses S p Cpr J n E 𝒢 Z C ε N H' g gZ) :
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H' S (timeOf J) (E : ℂ) g) * cplx S)) := h.2.1

/-- `IH(0)` holds (vacuous: no level below `0`). -/
example (I : Set ℝ) (Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ : ℝ) (M : ℕ) (c : Cond) {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (W : LatticeDirection M → NNReal → Ω → ℝ) :
    InductionHypothesis I Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ M c P W 0 :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

example {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H'.IsHermitian) :
    entrywiseConj H' = H'ᵀ := by
  ext a b
  have := congrFun (congrFun hH b) a
  simp only [Matrix.conjTranspose_apply] at this
  simp [entrywiseConj, ← this]

end Event

end QD
