module

public import QD.Lib.FamilyVariance
public import QD.Lib.Displacement
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Lib.CubeCutoff

/-!
# Proposition 11.5, part (c): the displaced coefficients, cut off at `n'`

Source: ("multiply the coefficients in (11.10) by `h^{-2}((xᵢ - yᵢ)/h)^{200}`. With a
smooth cutoff equal to one up to `n'` and zero beyond `2n'`, the operator norm of this multiplication is at most
`C h₀^{-2}(n'/h₀)^{200}`. The Fourier argument of Lemma 11.2 applies to the summed drift and to the row and
column concatenations of `(N_ι)_ι`"). The displacement `h^{-202} Z^{[200eᵢ]}` is `h^{-2}` times the cut-off part
`χ((x - y)/r)((xᵢ - yᵢ)/h)^{200} Z_{xy}` plus the complementary part (`displace_split`); by `M7aFourierCutoffClaim` the cut-off
part
of one matrix, and of a family through its two concatenations, is bounded by `C (r/h)^{200}` (`cut_bounds`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.FamilyVariance

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The rescaled multiplier `χ(d/r)(dᵢ/h)^{200}` of `M7aFourierCutoffClaim`. -/
noncomputable def cutMul (χ : (Fin 3 → ℝ) → ℝ) (r h : ℝ) (i : Fin 3) (d : Fin 3 → ℤ) : ℝ :=
  χ (fun j => (d j : ℝ) / r) * ∏ j, ((d j : ℝ) / h) ^ (Pi.single i 200 : Fin 3 → ℕ) j

/-- The cut-off part of the displaced matrix. -/
noncomputable def cutPart (χ : (Fin 3 → ℝ) → ℝ) (r h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => (cutMul χ r h i (x.1 - y.1) : ℂ) * Z x y

/-- The complementary part of the displaced matrix. -/
noncomputable def compPart (χ : (Fin 3 → ℝ) → ℝ) (r h : ℝ) (i : Fin 3) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y =>
    (((1 - χ (fun j => ((x.1 - y.1) j : ℝ) / r)) * ((((x.1 - y.1) i : ℤ) : ℝ) / h) ^ 200 : ℝ) : ℂ) * Z x y

lemma prod_single_pow (i : Fin 3) (f : Fin 3 → ℝ) : ∏ j, f j ^ (Pi.single i 200 : Fin 3 → ℕ) j = f i ^ 200 := by
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, pow_zero]
  · simp

lemma multiIndexAbs_single (i : Fin 3) : multiIndexAbs (Pi.single i 200) = 200 := by
  simp [multiIndexAbs]

/-- **The split of the displacement.** `h^{-202} Z^{[200eᵢ]} = h^{-2}` (cut-off part + complementary part). -/
lemma displace_split (χ : (Fin 3 → ℝ) → ℝ) {r h : ℝ} (i : Fin 3) (Z : Matrix Λ Λ ℂ) :
    (((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) Z =
      (((h ^ 2)⁻¹ : ℝ) : ℂ) • (cutPart χ r h i Z + compPart χ r h i Z) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, siteDisplace, cutPart, compPart, cutMul, Matrix.of_apply,
    QD.Lib.displacementMonomial_single, prod_single_pow, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The cut-off parts** of one matrix and of a family are bounded by `C (r/h)^{200}` (`M7aFourierCutoffClaim`).
-/
lemma cut_bounds (hF : QD.M7aFourierCutoffClaim.Stmt) {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (r h : ℝ), 0 < r → 0 < h →
      (∀ Z : Matrix Λ Λ ℂ, ‖cutPart χ r h i Z‖ ≤ C * (r / h) ^ 200 * ‖Z‖) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (N : κ → Matrix Λ Λ ℂ),
        √(familyVariance fun ι => cutPart χ r h i (N ι)) ≤ C * (r / h) ^ 200 * √(familyVariance N) := by
  obtain ⟨C, hC, hb⟩ := hF χ hχ (Pi.single i 200)
  refine ⟨C, hC, fun Λ r h hr hh => ⟨fun Z => ?_, fun κ _ _ N => ?_⟩⟩
  · have h1 := (hb r h hr hh).2 Λ Λ (fun x => x.1) (fun x => x.1) Z
    rw [multiIndexAbs_single] at h1
    exact h1
  · have hrow := (hb r h hr hh).2 Λ (κ × Λ) (fun x => x.1) (fun q => q.2.1) (row N)
    have hcol := (hb r h hr hh).2 (κ × Λ) Λ (fun q => q.2.1) (fun y => y.1) (col N)
    rw [multiIndexAbs_single] at hrow hcol
    have er : row (fun ι => cutPart χ r h i (N ι)) =
        Matrix.of fun p q => ((χ (fun j => (((fun x : Λ => x.1) p - (fun q : κ × Λ => q.2.1) q) j : ℝ) / r) *
          ∏ j, ((((fun x : Λ => x.1) p - (fun q : κ × Λ => q.2.1) q) j : ℝ) / h) ^ (Pi.single i 200 : Fin 3 → ℕ) j :
            ℝ) : ℂ) * row N p q := by
      ext p q
      rfl
    have ec : col (fun ι => cutPart χ r h i (N ι)) =
        Matrix.of fun p q => ((χ (fun j => (((fun q : κ × Λ => q.2.1) p - (fun x : Λ => x.1) q) j : ℝ) / r) *
          ∏ j, ((((fun q : κ × Λ => q.2.1) p - (fun x : Λ => x.1) q) j : ℝ) / h) ^ (Pi.single i 200 : Fin 3 → ℕ) j :
            ℝ) : ℂ) * col N p q := by
      ext p q
      rfl
    rw [sqrt_familyVariance, sqrt_familyVariance, er, ec, mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max hrow hcol

/-- `√𝒱` of `a (B + B')` is at most `|a| (√𝒱(B) + √𝒱(B'))`. -/
lemma sqrt_familyVariance_smul_add_le {κ m n : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (a : ℝ) (B B' : κ → Matrix m n ℂ) :
    √(familyVariance fun ι => (a : ℂ) • (B ι + B' ι)) ≤
      |a| * (√(familyVariance B) + √(familyVariance B')) := by
  have er : row (fun ι => (a : ℂ) • (B ι + B' ι)) = (a : ℂ) • (row B + row B') := by
    ext p q
    rfl
  have ec : col (fun ι => (a : ℂ) • (B ι + B' ι)) = (a : ℂ) • (col B + col B') := by
    ext p q
    rfl
  rw [sqrt_familyVariance, sqrt_familyVariance, sqrt_familyVariance, er, ec, norm_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg a)]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (abs_nonneg a)
  · exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- A cube cutoff with `|1 - χ| ≤ 1`, from the cube cutoff with values in `[0, 1]` of `QD.Lib.CubeCutoff`. -/
lemma exists_cubeCutoff : ∃ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ ∧ ∀ v, |1 - χ v| ≤ 1 := by
  obtain ⟨χ, hχ, h01⟩ := QD.Lib.CubeCutoff.exists_cubeCutoff
  exact ⟨χ, hχ, fun v => abs_le.2 ⟨by linarith [(h01 v).2], by linarith [(h01 v).1]⟩⟩

end QD.FContinuation
