module

public import QD.Proofs.Shellbounds.Transfer
public import QD.Lib.CubeEntries

/-!
# Proposition 19.4: the cube and the lattice on `𝖢⁺`

§19.1. On the sites of `𝖢⁺`, whose neighbours lie in `Λ`, the entries of `H^Λ₁` are those of
`H` (the site factors of the cube are `1` away from its edge). Proposition 15.1, applied to a basis vector, compares the
resolvent entries.
-/

@[expose] public section

open QD.Lib.GoodHamSet QD.Lib.ResolventLimit QD.Lib.L1Shells UnboundedSpectral
open scoped Matrix NNReal InnerProductSpace

namespace QD.Shellbounds

variable {M : ℕ}

/-- **The cube entries on `P`**, when every neighbour of a site of `P` lies in `Λ`. -/
lemma agreeOn_cube {Ω : Type*} {cf : Cond} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) {Λ P : Finset Site}
    (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (hP : ∀ x ∈ P, ∀ x' ∈ QD.Lib.LatticeSelfAdjoint.near x, x' ∈ Λ) :
    AgreeOn P (hermitianBM (walkMatrix cf Λ) W 1 ω) (latticeBM cf W 1 ω) := by
  intro a b ha hb
  have haΛ : a.1 ∈ Λ := hP a.1 ha a.1 (QD.Lib.LatticeSelfAdjoint.mem_near.2 fun i => ⟨by omega, by omega⟩)
  have hbΛ : b.1 ∈ Λ := hP b.1 hb b.1 (QD.Lib.LatticeSelfAdjoint.mem_near.2 fun i => ⟨by omega, by omega⟩)
  simp only [cubeToMat, haΛ, hbΛ, ↓reduceDIte]
  rw [QD.Lib.CubeEntries.cube_apply W ω hc hdeg]
  have hf : QD.Lib.CubeEntries.factor cf Λ ⟨a.1, haΛ⟩ ⟨b.1, hbΛ⟩ = 1 := by
    unfold QD.Lib.CubeEntries.factor
    split_ifs with hab
    · have hedge : (⟨a.1, haΛ⟩ : Λ) ∉ QD.Lib.CubeEntries.edge Λ := fun hm => by
        obtain ⟨x', hx', hx'Λ⟩ := (Finset.mem_filter.1 hm).2
        exact hx'Λ (hP a.1 ha x' hx')
      rw [QD.Lib.CubeEntries.walkMatrix_diag_eq (cf := cf) _ hedge]
      have hw : walk cf a.1 a.1 ≠ 0 := by
        simp only [walk, ↓reduceIte]
        linarith [hdeg a.1]
      rw [div_self hw, Real.sqrt_one]
    · rfl
  rw [hf]
  simp

/-- **Proposition 15.1 on a basis vector**: the resolvent entries of `H` and `H^Λ₁` are close on
`Λ`. -/
lemma norm_ent_sub_cube_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {Λ : Finset Site} {G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {E η bound : ℝ} (hη : η ≠ 0) (a b : Site × Fin M) (ha : a.1 ∈ Λ) (hb : b.1 ∈ Λ)
    (hcut : ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) (basisVec b.1 b.2) -
      extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec b.1 b.2))‖ ≤ bound) :
    ‖ent a b h (E, η) - cubeToMat G1 a b‖ ≤ bound := by
  rw [ent_eq g hΦ a b (p := (E, η)) hη]
  have hr : restrictToCube Λ (basisVec b.1 b.2) = Pi.single (⟨b.1, hb⟩, b.2) 1 := by
    ext q
    simp only [restrictToCube, basisVec, lp.single_apply, Pi.single_apply]
    by_cases hq : q = (⟨b.1, hb⟩, b.2)
    · subst hq
      simp
    · simp only [hq, ↓reduceIte]
      refine ite_eq_right fun e => absurd ?_ hq
      obtain ⟨⟨x, hx⟩, o⟩ := q
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
  have hw : ⟪basisVec a.1 a.2, extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec b.1 b.2))⟫_ℂ = cubeToMat G1 a b := by
    rw [QD.Lib.ColumnParseval.inner_basisVec_left, QD.Lib.ExtendCube.extendCubeVec_apply]
    simp only [ha, hb, ↓reduceDIte, hr, Matrix.mulVec_single_one, cubeToMat]
    rfl
  rw [← hw, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [basisVec, lp.norm_single (by norm_num), norm_one, one_mul]
  exact hcut

end QD.Shellbounds
