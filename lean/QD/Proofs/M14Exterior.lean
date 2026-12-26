module

public import QD.Proofs.M14Exterior.MinorCount
public import QD.Proofs.M14Exterior.EntryNorm
public import QD.Proofs.M14Exterior.NormBound
public import QD.Proofs.M14Exterior.Cut
public import QD.Proofs.M14Exterior.Glue
public import QD.Proofs.M14Exterior.GammaCount
public import QD.Proofs.M14Exterior.Prescribed
public import QD.Proofs.M14Exterior.ExtPaths
public import QD.Proofs.M14Exterior.Step2
public import QD.Proofs.M14Exterior.Count3
public import QD.Proofs.M14Exterior.Geometry
public import QD.Proofs.M14Exterior.Link
public import QD.Proofs.M14Exterior.CountUnion
public import QD.Proofs.M14Exterior.Law
public import QD.Proofs.M14Exterior.NormStep
public import QD.Proofs.M14Exterior.Final
public import QD.Statements.M9.Levelcount
public import QD.Statements.M14.M14Exterior
public import QD.Lib.M9FullCore.DirProb

/-!
# Lemma 19.6 (exterior count) 

The proof follows the paper's four steps.
* Step 1 (Proposition 14.1 with `k_* = kStarOf l`, `ν_* = nuStarOf l ν_e`, `c_rad = 1`, `D₁ = D'`).
* Steps 2-3 (`count_all`, `count_event`): the union over the candidate regions and the sets `𝒜 ⊆ ∂⁺𝖢`.
* Step 4 (`norm_step`, `entry_event`): the entries of `G^e` on `∂⁺𝖢` instead of the paper's nets and rotations.
* Assembly (`final_bound`): the three failure events, each of probability at most `J^{-D'}`, so `C = 3`.
* Numerics (`numerics`): with `log J ≥ M^{0.9}` every condition holds once `M ≥ M₀`.

Library modules used: `QD.Lib.ImPartSandwich`, `PathRegion`, `RegionPaths`, `ExteriorProb`, `PrincipalMinors`,
`PrescribedAlgebra`, `PrescribedMinor`, `GammaImaginary`, `UnionBound`, `LengthLarge`, `DirectionsCore`, `CubeLaw`, `M6Path`, `M9FullCore.DirProb`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M14Exterior

/-- `log J_j ≥ M^{0.9}`. -/
lemma pow_le_log_lengthJ (M : ℕ) {B : ℝ} (hB : 1 ≤ B) (j : ℕ) : (M : ℝ) ^ (0.9 : ℝ) ≤ Real.log (lengthJ M B j) := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, Real.log_exp]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg M) _) (one_le_pow₀ hB)

/-- The count parameters of Step 1. -/
noncomputable def countParamsOf (l : ℕ) (νe D : ℝ) (N : ℕ) : M9.CountParams where
  kStar := kStarOf l
  νStar := nuStarOf l νe
  cRad := 1
  D₁ := D
  Ccnt := 11 * (1 + D)
  cBox := 1 / (100 * (1 + D))
  NStar := N

lemma countParamsOf_admissible (l : ℕ) {νe D : ℝ} (hνe : 0 < νe) (hD : 0 < D) (N : ℕ) :
    (countParamsOf l νe D N).Admissible := by
  refine ⟨?_, nuStarOf_pos l hνe, one_pos, hD, ?_, ?_, ?_⟩
  · change 1 ≤ kStarOf l
    unfold kStarOf
    omega
  · change 10 * (1 + D) < 11 * (1 + D)
    linarith
  · change 0 < 1 / (100 * (1 + D))
    positivity
  · change 3 * (1 / (100 * (1 + D))) * (11 * (1 + D)) < 1
    have : (0 : ℝ) < 1 + D := by linarith
    field_simp
    linarith

/-- **Lemma 19.6.** -/
theorem proof : QD.M5Polynomial.Stmt → QD.M5Minors.Stmt → QD.Levelcount.Stmt → QD.Paths.Stmt →
    QD.Products.Stmt → QD.M5MatchingClaim.Stmt → QD.GaussBallClaim.Stmt → QD.OutwardRaysClaim.Stmt →
    QD.CauchyBinet.Stmt → QD.CauchyInterlacing.Stmt → QD.ExteriorPowerFormula.Stmt → QD.M14Exterior.Stmt := by
  intro hPoly hMin hLC hPaths hP hMatch hGB hRays hCB hI hE cstar hcs hcs' a'' b'' ha'' hab'' hb''
  obtain ⟨Cpr₀, Cbulk₀, hLC1⟩ := hLC a'' b'' ha'' hab''.le hb'' cstar hcs hcs'
  obtain ⟨ν₀max, γ₂max, hν₀, hγ₂, Cemp₀, qStar₀, m₀, hLC2⟩ := hLC1 Cpr₀ (max Cbulk₀ 0) le_rfl (le_max_left _ _)
  refine ⟨ν₀max, γ₂max, hν₀, hγ₂, Cemp₀, qStar₀, m₀, ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hpν hpγ Cemp hC1 hC2 hC3 hC4 l a' b' ha' hab' hb'
  obtain ⟨NStar, hLC3⟩ := hLC2 p hp hk1 hk2 hk3 hk4 hpν hpγ Cemp hC1 hC2 hC3 hC4
  refine ⟨1, one_pos, fun νe hνe _ D hD => ?_⟩
  obtain ⟨M₁, hLC4⟩ := hLC3 (countParamsOf l νe D (NStar (kStarOf l)))
    (countParamsOf_admissible l hνe hD _) le_rfl
  have hcg : 0 < 1 / 2 * cstar := by positivity
  have hC : 1 / 2 * cstar ≤ 1 := by linarith
  obtain ⟨M₂, hM₂⟩ := numerics (momConst_pos hMin 4 hcg hC 27).le
    (polyConst_pos hPoly hcg hC 27).le l (NStar (kStarOf l)) hνe D
  refine ⟨max (max M₁ M₂) (max (polyStart hPoly hcg hC 27) (momStart hMin 4 hcg hC 27)),
    3, ?_⟩
  intro M hM c hc hdeg Ω mΩ P ℱ W hW j hj E hEI x₀ J Λ' hΛ' H' 𝓑 Ge
  have hB := QD.Lib.M9FullCore.one_le_B hp
  have hJ : 0 < lengthJ M p.B j := by
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact Real.exp_pos _
  have hx := pow_le_log_lengthJ M hB j
  have hRc : ((countRadius 1 (lengthJ M p.B j) M : ℕ) : ℝ) ≤
      Real.log (lengthJ M p.B j) / Real.log (Real.exp 1 * M) := by
    have h0 : 0 ≤ Real.log (lengthJ M p.B j) := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hx
    have hl : 0 ≤ Real.log (Real.exp 1 * M) := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h]
      · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h
        exact Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])
    unfold countRadius
    rw [one_mul]
    exact Nat.floor_le (div_nonneg h0 hl)
  have hnum := hM₂ M (le_of_max_le_right (le_of_max_le_left hM)) _ hx _ hRc
  have hx1 : 1 ≤ Real.log (lengthJ M p.B j) := hnum.2.1
  have hJ1 : 1 ≤ lengthJ M p.B j := by
    have := Real.add_one_le_exp (Real.log (lengthJ M p.B j))
    rw [Real.exp_log hJ] at this
    linarith
  obtain ⟨hn80, -, hn100⟩ := QD.Lib.DirectionsCore.prescribedSide_bounds hJ1
  have hcube : IsCubeOfSide Λ' ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ := by
    obtain ⟨a, h, -⟩ := hΛ'
    exact ⟨a, h⟩
  have h3 : 2 * 0 + 3 ≤ ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ := by
    have h80 : (3 : ℝ) ≤ lengthJ M p.B j ^ (80 : ℝ) := by
      have := hnum.2.2.1
      rw [Real.rpow_def_of_pos hJ, mul_comm]
      linarith [Real.exp_pos (80 * Real.log (lengthJ M p.B j))]
    exact_mod_cast h80.trans hn80
  have hx₀ : x₀ ∈ Λ' := mem_of_near hΛ' h3 fun i => by simp
  have hEJ : E ∈ intervalJ (Set.Icc a'' b'') M p.B (max Cbulk₀ 0) j :=
    QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc ha'' hb'' (le_max_right _ _) M j ⟨by linarith [hEI.1], by linarith [hEI.2]⟩
  have hE3 : |E| ≤ 3 := abs_le.2 ⟨by linarith [hEI.1], by linarith [hEI.2]⟩
  have hLCJ := (hLC4 M (le_of_max_le_left (le_of_max_le_left hM)) j hj c hc hdeg Ω mΩ P ℱ W hW Λ' _ hcube hn80 hn100
    x₀ hx₀ E hEJ).1
  exact final_bound hPoly hMin hPaths hP hMatch hGB hRays hCB hI hE hcs hcs' hcg hC l
    (NStar (kStarOf l)) hνe (le_of_max_le_left (le_of_max_le_right hM))
    (le_of_max_le_right (le_of_max_le_right hM)) c hc hdeg hW hJ hE3 x₀ hΛ' hnum hLCJ

end QD.M14Exterior
