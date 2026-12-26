module

public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Band approximations, the diameter of the averaging cells, the cutoff of the displaced coefficients, the damping time (§7)

Sources: §7.5 ("Say that a matrix has a band approximation of width `b'` to accuracy `ε` if it differs in
operator norm by at most `ε` from a matrix of range `b'`. For the input resolvents we impose this bound on both absolute block sums
of the difference, that is, on the maxima over rows and over columns of the sums of the block norms. Write `b_𝒬` for the largest
diameter of an averaging cell, zero if no averaging occurs."), §7.6 (the smooth cutoff "equal to one on the unit cube in
the maximum norm and zero outside twice that cube", applied "at `(x - y)/n'`"), Lemma 7.12 (`𝗍(s) = ∫_{s_in}^s h(s₁)² ds₁`).

Range is measured in the `ℓ^∞` distance of sites (`QD.OrbHasRange`, `QD.SiteHasRange`, §6.6), and so is the
diameter of a cell.
-/

@[expose] public section

open scoped ContDiff

namespace QD.M3

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A site matrix has a band approximation of width `b'` to accuracy `ε` (§7.5): it differs in operator norm by at most `ε`
from a matrix of range `b'`. -/
def HasSiteBandApprox (b' ε : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  ∃ Z' : Matrix Λ Λ ℂ, SiteHasRange b' Z' ∧ matOpNorm (Z - Z') ≤ ε

/-- An orbital matrix has a band approximation of width `b'` to accuracy `ε` (§7.5): it differs in operator norm by at
most `ε` from a matrix of range `b'`. -/
def HasOrbBandApprox (b' ε : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, OrbHasRange b' Z' ∧ matOpNorm (Z - Z') ≤ ε

/-- The band approximation imposed on the input resolvents (§7.5): an orbital matrix `Z'` of range `b'` such that both
absolute block sums of `Z - Z'`, the maxima over rows and over columns of the sums of the block norms, are at most `ε`. -/
def HasBlockSumBandApprox (b' ε : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, OrbHasRange b' Z' ∧
    (∀ x, ∑ y, matOpNorm (block (Z - Z') x y) ≤ ε) ∧ ∀ y, ∑ x, matOpNorm (block (Z - Z') x y) ≤ ε

/-- `b_𝒬`, the largest `ℓ^∞` diameter of a cell of the grid `𝒢` (§7.5). When no averaging occurs the paper puts
`b_𝒬 = 0`; statements then pass `0`. -/
def gridDiameter (𝒢 : Finpartition Λ) : ℕ :=
  𝒢.parts.sup fun Q => Q.sup fun x => Q.sup fun y => supDist x y

/-- A smooth cutoff equal to one on the unit cube of `ℝ³` in the maximum norm and zero outside twice that cube (§7.6). The
norm of `Fin 3 → ℝ` is the maximum norm. -/
def IsCubeCutoff (χ : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ v, ‖v‖ ≤ 1 → χ v = 1) ∧ ∀ v, 2 < ‖v‖ → χ v = 0

/-- The part of a site matrix cut off at `(x - y)/n'` (§7.6): the entries multiplied by `χ((x - y)/n')`; the complementary
part is `Y - siteCutoff χ n' Y`. -/
noncomputable def siteCutoff (χ : (Fin 3 → ℝ) → ℝ) (n' : ℝ) (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  fun x y => (χ (fun i => ((x.1 i - y.1 i : ℤ) : ℝ) / n') : ℂ) * Y x y

/-- The damping time `𝗍(s) = ∫_{s_in}^s h(s₁)² ds₁` (Lemma 7.12). -/
noncomputable def dampingTime (h : ℝ → ℝ) (sIn s : ℝ) : ℝ :=
  ∫ t in sIn..s, h t ^ 2

end QD.M3
