module

public import QD.Proofs.Shellbounds.GoodSet
public import QD.Proofs.Shellbounds.Geometry
public import QD.Defs.M14.Exterior
public import QD.Lib.ExtendCube
public import QD.Lib.ColumnParseval
public import QD.Lib.ImaginaryTools
public import QD.Lib.ShellSets
public import QD.Lib.BallCount

/-!
# Proposition 19.4: from the cube to the lattice at a mesh energy

The quantities of Lemma 19.9 are those of the cube matrix `H^Λ₁`; on `𝖢⁺`, deep inside
`Λ`, its entries are those of `H`. Proposition 15.1 compares the resolvent entries of `H^Λ₁` and `H` on `𝖢⁺`; with (19.9)
and
(19.8) this gives the conditions of the good set at the mesh energy.
-/

@[expose] public section

open QD.Lib.GoodHamSet QD.Lib.ResolventLimit QD.Lib.L1Shells UnboundedSpectral
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace QD.Shellbounds

variable {M : ℕ} {Λ : Finset Site}

lemma shellBall_mono {x₀ : Site} {k k' : ℕ} (h : k ≤ k') : shellBall x₀ k ⊆ shellBall x₀ k' := by
  intro x hx
  have hk : ((k : ℤ)) ≤ k' := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  rw [Finset.mem_Icc] at h1
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩, h2.trans hk⟩
  · have := h1.1 i
    simp only [Pi.sub_apply] at this ⊢
    linarith
  · have := h1.2 i
    simp only [Pi.add_apply] at this ⊢
    linarith

/-- The entries of the cube matrix agree with those of `h` on `P`. -/
def AgreeOn (P : Finset Site) (H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (h : Mat M) : Prop :=
  ∀ a b : Site × Fin M, a.1 ∈ P → b.1 ∈ P → cubeToMat H1 a b = h a b

section Agree

variable {x₀ : Site} {l : ℕ} {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {h : Mat M}

lemma ballMatrix_eq (hA : AgreeOn (shellBall x₀ (l + 1)) H1 h) (z : ℂ) :
    ballMatrix (cubeToMat H1) x₀ l z = ballMatrix h x₀ l z := by
  ext a b
  simp only [ballMatrix, matCompress, Matrix.sub_apply]
  rw [hA _ _ (shellBall_mono (Nat.le_succ l) a.1.2) (shellBall_mono (Nat.le_succ l) b.1.2)]

lemma shellLoad_eq (hA : AgreeOn (shellBall x₀ (l + 1)) H1 h) : shellLoad (cubeToMat H1) x₀ l = shellLoad h x₀ l := by
  ext a b
  simp only [shellLoad]
  rw [hA _ _ a.1.2 (QD.Lib.ShellSets.shellSet_subset_shellBall x₀ (Nat.le_succ l) b.1.2)]

lemma hoppingBlock_eq (hA : AgreeOn (shellBall x₀ (l + 1)) H1 h) {k : ℕ} (hk : k ≤ l) :
    hoppingBlock H1 x₀ k = matCompress h (shellSet x₀ (k + 1)) (shellSet x₀ k) := by
  ext a b
  simp only [hoppingBlock, matCompress]
  exact hA _ _ (QD.Lib.ShellSets.shellSet_subset_shellBall x₀ (by omega) a.1.2)
    (QD.Lib.ShellSets.shellSet_subset_shellBall x₀ (by omega) b.1.2)

end Agree

lemma compress_cube_matImPart (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (P : Finset Site) :
    matCompress (cubeToMat (matImPart Z)) P P = matImPart (matCompress (cubeToMat Z) P P) := by
  ext a b
  simp only [matCompress, cubeToMat, matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  split_ifs <;> simp

lemma vecNorm2_single {n : Type*} [Fintype n] [DecidableEq n] (i : n) : vecNorm2 (Pi.single i (1 : ℂ)) = 1 := by
  unfold vecNorm2
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matOpNorm_nonneg' (A : Matrix n n ℂ) : 0 ≤ matOpNorm A := norm_nonneg A

lemma matOpNorm_sub_le (A B C : Matrix n n ℂ) : matOpNorm (A - C) ≤ matOpNorm (A - B) + matOpNorm (B - C) :=
  norm_sub_le_norm_sub_add_norm_sub A B C

end Norms

/-- **The conditions at a mesh energy** from (19.8), (19.9) and Proposition 15.1. -/
lemma meshCond_of {x₀ : Site} {l : ℕ} {h : Mat M} {r ε₀ e₀ e₂ θ₀ η E R : ℝ} (o : Fin M)
    (hU : IsUnit (ballMatrix h x₀ l (E : ℂ)))
    (hR : ∀ u, vecNorm2 (shellLoad h x₀ l *ᵥ u) ≤ R * vecNorm2 u)
    {Yt Xt : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ} (hYt : Yt.IsHermitian)
    (hsum : matOpNorm (ballMatrix h x₀ l (E : ℂ)) + matOpNorm (ballMatrix h x₀ l (E : ℂ))⁻¹ + R + matOpNorm Yt ≤ r)
    (hpsd : ((shellLoad h x₀ l)ᴴ * Yt * shellLoad h x₀ l - (θ₀ : ℂ) • 1).PosSemidef)
    (hcomp : matOpNorm (matImPart Xt - Yt) ≤ e₀)
    (hcut : ∀ a b, ‖entMat (shellBall x₀ (l + 1)) h (E, η) a b - Xt a b‖ ≤ e₂) (he₂ : 0 ≤ e₂)
    (hε : e₀ + (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) * e₂ ≤ ε₀) (hε1 : ε₀ ≤ 1) :
    MeshCond x₀ l r η (θ₀ - r ^ 2 * ε₀) E h := by
  have hA0 := matOpNorm_nonneg' (ballMatrix h x₀ l (E : ℂ))
  have hA1 := matOpNorm_nonneg' (ballMatrix h x₀ l (E : ℂ))⁻¹
  have hY0 := matOpNorm_nonneg' Yt
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := QD.Lib.ShellSets.shellSet_nonempty x₀ l
    have h1 := hR (Pi.single (⟨x, hx⟩, o) 1)
    rw [vecNorm2_single, mul_one] at h1
    exact (vecNorm2_nonneg _).trans h1
  have hρ : ∀ u, vecNorm2 (shellLoad h x₀ l *ᵥ u) ≤ r * vecNorm2 u := fun u =>
    (hR u).trans (mul_le_mul_of_nonneg_right (by linarith) (vecNorm2_nonneg u))
  have h1 : matOpNorm (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η)) - matImPart Xt) ≤
      (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) * e₂ := by
    rw [← QD.Lib.M9TransportShared.matImPart_sub_eq]
    exact matOpNorm_le_card_mul he₂ (norm_matImPart_apply_le fun a b => hcut a b)
  have hXY : matOpNorm (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η)) - Yt) ≤ ε₀ := by
    have h2 := matOpNorm_sub_le (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η))) (matImPart Xt) Yt
    linarith
  refine ⟨fun u => ?_, hρ, ?_, ?_⟩
  · have hinv : (ballMatrix h x₀ l (E : ℂ))⁻¹ * ballMatrix h x₀ l (E : ℂ) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
    have h3 := vecNorm2_mulVec_le (ballMatrix h x₀ l (E : ℂ))⁻¹ (ballMatrix h x₀ l (E : ℂ) *ᵥ u)
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (vecNorm2_nonneg _))
  · have h2 := QD.Lib.BallCount.matOpNorm_le_sub_add (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η))) Yt
    linarith
  · exact posSemidef_perturb hpsd ((QD.Lib.ImaginaryTools.isHermitian_matImPart _).sub hYt) hXY hρ

end QD.Shellbounds
