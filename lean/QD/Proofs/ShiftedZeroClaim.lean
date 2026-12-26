module

public import QD.Statements.M1.ShiftedZeroClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.M8TailShared
public import QD.Lib.OrbProfileTools
public import QD.Lib.Walk
public import QD.Lib.WardRef

/-!
# Proof of the text claim `ShiftedZeroClaim` (the branch at `H' = 0`, `s = 0`)

§5.1. Since `S𝟙 = 𝟙` and `m + 1/m = -z`, the shifted matrix of the constant field `m` is `m⁻¹`, so
`G_0 = m`. At a real bulk energy `|m| = 1` and `Re m = -E/2` give the same equation, and the Jacobian `1 - m² S` is invertible by
the equal-signs clause of `WalkScalarClaim` at `s = 1`, `λ = m⁻²`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.ShiftedZeroClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The constant field `m` with `m + 1/m = -z` solves the shifted equation at `H' = 0`, `s = 0`, with resolvent `m`. -/
private lemma solves_const {S : Matrix Λ Λ ℝ} (hrow : ∀ x, ∑ y, S x y = 1) (hM : 0 < M) {z m : ℂ} (hm : m ≠ 0)
    (heq : m + m⁻¹ = -z) :
    SolvesShifted (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) = m • 1 := by
  have harg : shiftedArg (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) = m⁻¹ • 1 := by
    have e : m⁻¹ = -z - m := by rw [← heq, add_sub_cancel_left]
    rw [shiftedArg, QD.Lib.WardRef.cplx_mulVec_const hrow, QD.Lib.OrbProfileTools.orbDiag_const, sub_zero,
      Complex.ofReal_one, one_smul, zero_sub, e, sub_smul, neg_smul]
  have hinv : (m⁻¹ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * (m • 1) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hm, one_mul, one_smul]
  have hres : shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) = m • 1 := by
    rw [shiftedResolvent, harg]
    exact Matrix.inv_eq_right_inv hinv
  refine ⟨⟨?_, fun x => ?_⟩, hres⟩
  · rw [harg]
    exact IsUnit.of_mul_eq_one _ hinv
  · have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [hres]
    simp [siteTrace, hM']

theorem proof : QD.MscEquationClaim.Stmt → QD.WalkScalarClaim.Stmt → QD.ShiftedZeroClaim.Stmt := by
  intro hMsc hWalk cstar hc0 hc12 Λ hbox c hc hdeg M hM S H0
  have hrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  refine ⟨fun z hz => ?_, fun E hE1 hE2 => ?_⟩
  · obtain ⟨heq, him⟩ := hMsc.1 z hz
    have hm : scStieltjes z ≠ 0 := fun h => by
      rw [h] at him
      simp at him
    obtain ⟨hsol, hres⟩ := solves_const hrow hM hm heq
    exact ⟨⟨hz, hsol, fun _ => him.le⟩, hres⟩
  obtain ⟨-, hnorm, -, hvs⟩ := hMsc.2 E hE1 hE2
  set m := mscBoundary E with hmdef
  have hm : m ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
  have heq : m + m⁻¹ = -(E : ℂ) := by
    have hre : m.re = -(E / 2) := by simp [hmdef, mscBoundary]
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow, inv_one, Complex.ofReal_one, mul_one,
      Complex.add_conj, hre, ← Complex.ofReal_neg]
    congr 1
    ring
  obtain ⟨hsol, hres⟩ := solves_const hrow hM hm heq
  refine ⟨⟨zero_lt_one, hsol, fun x => ?_, ?_⟩, hres⟩
  · have e : (S *ᵥ fun _ => m.im) x = m.im := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_mul, hrow, one_mul]
    rw [e]
    exact hvs
  · obtain ⟨_, _, -, -, -, h2⟩ := hWalk E E hE1 le_rfl hE2
    have h := ((h2 E E 0 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ le_rfl zero_le_one true true 1 zero_le_one le_rfl).2.1
      cstar hc0 hc12 Λ hbox c hc hdeg).2.2.2.2 rfl
    have hunit : IsUnit (1 - (((1 : ℝ) : ℂ) / walkLambda m m) • cplx S) := by
      simpa only [lt_self_iff_false, ite_false, ite_true] using h.1
    rw [walkLambda, Complex.ofReal_one, one_div, inv_inv, ← pow_two] at hunit
    rw [hres, QD.Lib.M8TailShared.twoRes_smul_one hM, sub_zero, Complex.ofReal_one, one_smul, Matrix.smul_mul,
      Matrix.one_mul]
    exact hunit

end QD.ShiftedZeroClaim
