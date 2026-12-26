module

public import QD.Proofs.M9Cells.Transfer
public import QD.Lib.M9CellsTools

/-!
# The conclusions of Lemma 9.13 on the auxiliary cube give a good pair on the physical cube

proof of Lemma 14.5: "Lemma 9.13 … applied on the auxiliary cube … gives (14.6) … The inequalities in
(14.6) themselves use only the indicated local entries." The blocks of Lemma 9.13 are submatrices (`QD.rectBlock`) on the
orbitals of `Λa`; those of `QD.M8.IsGoodPair` are projections (`QD.orbProjSet`) on the orbitals of `Λ`. The first are re-indexings
of the nonzero parts of the second, so the Hilbert–Schmidt norms compare one way and the operator norms the other.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.M9Cells

variable {M : ℕ} {Λ Λa : Finset (Fin 3 → ℤ)} (hsub : Λa ⊆ Λ) {Ω : Finset Λ} (hΩa : ∀ x ∈ Ω, x.1 ∈ Λa)
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ha : Matrix (Λa × Fin M) (Λa × Fin M) ℂ}
  (hag : ∀ p q : Λa × Fin M, siteIncl hsub p.1 ∈ M8.regionPlus Ω → siteIncl hsub q.1 ∈ M8.regionPlus Ω →
    Ha p q = H (incl hsub p) (incl hsub q))

/-- The orbitals of `Ωa` at the sites of `B` (`sub` of `QD.GPairs.Stmt`). -/
abbrev subA (Ω : Finset Λ) (B : Finset Λa) : Finset {p // p ∈ orbitalsOf M (toA Λa (M8.sitesOf Ω))} :=
  (orbitalsOf M B).subtype (· ∈ orbitalsOf M (toA Λa (M8.sitesOf Ω)))

include hag in
lemma compress_eq : compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω))) =
    (compress H (orbitalsOf M Ω)).submatrix (eo hsub Ω) (eo hsub Ω) := by
  ext u v
  have hu := (mem_toA_sitesOf hsub).1 (QD.Lib.M9CellsTools.mem_orbitalsOf.1 u.2)
  have hv := (mem_toA_sitesOf hsub).1 (QD.Lib.M9CellsTools.mem_orbitalsOf.1 v.2)
  simp only [compress, rectBlock, submatrix_apply, eo]
  exact hag u.1 v.1 (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv)

include hag hΩa in
lemma resolvent_eq (z : ℂ) : matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z =
    (matResolvent (compress H (orbitalsOf M Ω)) z).submatrix (eo hsub Ω) (eo hsub Ω) := by
  rw [compress_eq hsub hag]
  exact resolvent_submatrix (Equiv.ofBijective _ (eo_bijective hsub hΩa)) _ z

/-- The entries of `P_X G_Ω P_Y` at orbitals of `Ω`. -/
lemma proj_local_apply (X Y : Finset (Fin 3 → ℤ)) (E : ℝ) (k : ℕ) {i j : Λ × Fin M} (hi : i ∈ orbitalsOf M Ω)
    (hj : j ∈ orbitalsOf M Ω) (hiX : i.1.1 ∈ X) (hjY : j.1.1 ∈ Y) :
    (orbProjSet M X * M8.localResolvent H Ω E k * orbProjSet M Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) i j =
      matResolvent (compress H (orbitalsOf M Ω)) ((E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)) ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [orbProjSet, diagonal_mul, mul_diagonal, M8.localResolvent, M8.padZero, hi, hj, hiX, hjY]

lemma proj_local_zero (X Y : Finset (Fin 3 → ℤ)) (E : ℝ) (k : ℕ) {i j : Λ × Fin M}
    (h : ¬ (i ∈ orbitalsOf M Ω ∧ j ∈ orbitalsOf M Ω ∧ i.1.1 ∈ X ∧ j.1.1 ∈ Y)) :
    (orbProjSet M X * M8.localResolvent H Ω E k * orbProjSet M Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) i j = 0 := by
  by_cases hi : i ∈ orbitalsOf M Ω <;> by_cases hj : j ∈ orbitalsOf M Ω <;> by_cases hiX : i.1.1 ∈ X <;>
    by_cases hjY : j.1.1 ∈ Y <;> simp_all [orbProjSet, diagonal_mul, mul_diagonal, M8.localResolvent, M8.padZero]

include hag hΩa in
lemma entry_eq (E : ℝ) (k : ℕ) {z : ℂ} (hz : (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) = z)
    {B₁ B₂ : Finset Λa} {Y₁ Y₂ : Finset (Fin 3 → ℤ)} (h₁ : ∀ y ∈ B₁, y.1 ∈ Y₁) (h₂ : ∀ y ∈ B₂, y.1 ∈ Y₂)
    (u : {u // u ∈ subA (M := M) Ω B₁}) (v : {v // v ∈ subA (M := M) Ω B₂}) :
    (orbProjSet M Y₁ * M8.localResolvent H Ω E k * orbProjSet M Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (incl hsub u.1.1) (incl hsub v.1.1) =
      rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z) (subA Ω B₁) (subA Ω B₂) u v := by
  have hu := (eo hsub Ω u.1).2
  have hv := (eo hsub Ω v.1).2
  have e := proj_local_apply (H := H) Y₁ Y₂ E k hu hv (h₁ _ (QD.Lib.M9CellsTools.mem_orbitalsOf.1 (Finset.mem_subtype.1 u.2)))
    (h₂ _ (QD.Lib.M9CellsTools.mem_orbitalsOf.1 (Finset.mem_subtype.1 v.2)))
  change (orbProjSet M Y₁ * M8.localResolvent H Ω E k * orbProjSet M Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (eo hsub Ω u.1).1 (eo hsub Ω v.1).1 = _
  rw [e, ← hz]
  change _ = matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) _ u.1 v.1
  rw [resolvent_eq hsub hΩa hag]
  rfl

lemma subA_injective (B : Finset Λa) : Function.Injective fun u : {u // u ∈ subA (M := M) Ω B} => incl hsub u.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext (incl_injective hsub h))

include hag hΩa in
/-- Hilbert–Schmidt norms: the block of Lemma 9.13 is at most the projected block of `QD.M8.IsGoodPair`. -/
lemma hs_le (E : ℝ) (k : ℕ) {z : ℂ} (hz : (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) = z)
    (B₁ B₂ : Finset Λa) (Y₁ Y₂ : Finset (Fin 3 → ℤ)) (h₁ : ∀ y ∈ B₁, y.1 ∈ Y₁) (h₂ : ∀ y ∈ B₂, y.1 ∈ Y₂) :
    hsNorm (rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z) (subA Ω B₁) (subA Ω B₂)) ≤
      hsNorm (orbProjSet M Y₁ * M8.localResolvent H Ω E k * orbProjSet M Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
  hsNorm_le_of_entries _ _ (subA_injective hsub B₁) (subA_injective hsub B₂) fun u v =>
    (entry_eq hsub hΩa hag E k hz h₁ h₂ u v).symm

include hag hΩa in
/-- Operator norms: the projected block of `QD.M8.IsGoodPair` is at most the block of Lemma 9.13. -/
lemma op_G_le (E : ℝ) (k : ℕ) {z : ℂ} (hz : (E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) = z)
    (B₁ B₂ : Finset Λa) (Y₁ Y₂ : Finset (Fin 3 → ℤ)) (h₁ : ∀ y : Λa, y ∈ B₁ ↔ y.1 ∈ Y₁)
    (h₂ : ∀ y : Λa, y ∈ B₂ ↔ y.1 ∈ Y₂) :
    matOpNorm (orbProjSet M Y₁ * M8.localResolvent H Ω E k * orbProjSet M Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤
      ‖rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z) (subA Ω B₁) (subA Ω B₂)‖ := by
  have hZ : (orbProjSet M Y₁ * M8.localResolvent H Ω E k * orbProjSet M Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      embedMat (fun u : {u // u ∈ subA (M := M) Ω B₁} => incl hsub u.1.1) *
        rectBlock (matResolvent (compress Ha (orbitalsOf M (toA Λa (M8.sitesOf Ω)))) z) (subA Ω B₁) (subA Ω B₂) *
        (embedMat (fun v : {v // v ∈ subA (M := M) Ω B₂} => incl hsub v.1.1))ᴴ := by
    refine eq_pad _ _ (subA_injective hsub B₁) (subA_injective hsub B₂)
      (entry_eq hsub hΩa hag E k hz (fun y hy => (h₁ y).1 hy) (fun y hy => (h₂ y).1 hy)) fun i j hij => ?_
    refine proj_local_zero Y₁ Y₂ E k fun ⟨hi, hj, hiY, hjY⟩ => ?_
    have hi' := QD.Lib.M9CellsTools.mem_orbitalsOf.1 hi
    have hj' := QD.Lib.M9CellsTools.mem_orbitalsOf.1 hj
    rcases hij with h | h
    · refine h ⟨⟨(⟨i.1.1, hΩa _ hi'⟩, i.2), QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((mem_toA_sitesOf hsub).2 hi')⟩, ?_⟩ rfl
      exact Finset.mem_subtype.2 (QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((h₁ _).2 hiY))
    · refine h ⟨⟨(⟨j.1.1, hΩa _ hj'⟩, j.2), QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((mem_toA_sitesOf hsub).2 hj')⟩, ?_⟩ rfl
      exact Finset.mem_subtype.2 (QD.Lib.M9CellsTools.mem_orbitalsOf.2 ((h₂ _).2 hjY))
  change ‖_‖ ≤ _
  rw [hZ]
  exact norm_pad_le _ (subA_injective hsub B₁) (subA_injective hsub B₂)

end QD.M9Cells
