module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Transforms

/-!
# Library: scalar site-diagonal matrices, the shifted equation at a site-diagonal input, and `T_τᵗ𝟙`

For a site-diagonal input `diag(u)` the matrix `H' - z - τ diag(Sg)` of the shifted equation is site-diagonal, so the equation reduces
to the scalar equations `g_y (u_y - z - τ(Sg)_y) = 1` (§6.2: "On varying the input in the direction `P_x`
it stays diagonal with scalar blocks"). The two-resolvent matrix of two site-diagonal matrices is diagonal. The column sums of the
transform, `T_τᵗ𝟙 = 𝟙 + τ/(Δ + τv_*) 𝒬(v - v_*𝟙)` for a symmetric `𝒬` (the sums of `C_{τ'}`). Written for
`M2UncenteredClaim`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.OrbDiagSolve

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

lemma orbDiag_mul_orbDiag (f f' : σ → ℂ) :
    (orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ) * orbDiag f' = orbDiag (f * f') := by
  unfold orbDiag
  rw [Matrix.diagonal_mul_diagonal]
  rfl

omit [Fintype σ] in
lemma orbDiag_one : (orbDiag (1 : σ → ℂ) : Matrix (σ × Fin M) (σ × Fin M) ℂ) = 1 := by
  unfold orbDiag
  exact Matrix.diagonal_one

/-- The inverse of a site-diagonal matrix with nonzero entries. -/
lemma orbDiag_inv {d : σ → ℂ} (hd : ∀ y, d y ≠ 0) :
    (orbDiag d : Matrix (σ × Fin M) (σ × Fin M) ℂ)⁻¹ = orbDiag d⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  have e : d⁻¹ * d = 1 := by
    funext y
    simp [hd y]
  rw [orbDiag_mul_orbDiag, e, orbDiag_one]

/-- A site-diagonal matrix with at least one orbital is invertible exactly when its entries are nonzero. -/
lemma isUnit_orbDiag_iff (hM : 0 < M) (d : σ → ℂ) :
    IsUnit (orbDiag d : Matrix (σ × Fin M) (σ × Fin M) ℂ) ↔ ∀ y, d y ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, orbDiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact ⟨fun h y => h (y, ⟨0, hM⟩) (Finset.mem_univ _), fun h p _ => h p.1⟩

omit [Fintype σ] in
lemma siteTrace_orbDiag (hM : 0 < M) (f : σ → ℂ) (x : σ) :
    siteTrace (orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ) x = f x := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [siteTrace, orbDiag, Matrix.diagonal_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

omit [Fintype σ] in
/-- `𝒳(diag f, diag f') = diag(f f')`. -/
lemma twoRes_orbDiag (hM : 0 < M) (f f' : σ → ℂ) :
    twoRes (orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ) (orbDiag f') = Matrix.diagonal (f * f') := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [twoRes, orbDiag, Matrix.diagonal_apply, Prod.mk.injEq, true_and, Pi.mul_apply]
    have e : ∀ a : Fin M, (∑ b : Fin M, (if a = b then f x else 0) * if b = a then f' x else 0) = f x * f' x := by
      intro a
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ a) h)]
      simp
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true]
    field_simp
  · simp [twoRes, orbDiag, Matrix.diagonal_apply, hxy]

omit [Fintype σ] in
/-- The site projection is the site-diagonal matrix of the coordinate vector. -/
lemma siteProj_eq_orbDiag (x : σ) :
    (siteProj M x : Matrix (σ × Fin M) (σ × Fin M) ℂ) = orbDiag (Pi.single x 1) := by
  unfold siteProj orbDiag
  congr 1
  funext p
  by_cases h : p.1 = x
  · simp [h]
  · simp [h]

/-- At a site-diagonal input the matrix of the shifted equation is site-diagonal. -/
lemma shiftedArg_orbDiag (u : σ → ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) :
    shiftedArg (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) S s z g =
      orbDiag fun y => u y - z - ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) y := by
  unfold shiftedArg orbDiag
  ext p q
  by_cases h : p = q
  · subst h
    simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The shifted equation at a site-diagonal input: `g` solves it exactly when `g_y (u_y - z - τ(Sg)_y) = 1` at every site, and
then the resolvent is `diag(g)`. -/
lemma solvesShifted_orbDiag_iff (hM : 0 < M) (u : σ → ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) :
    SolvesShifted (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) S s z g ↔
      ∀ y, g y * (u y - z - ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) y) = 1 := by
  set d : σ → ℂ := fun y => u y - z - ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) y with hd
  unfold SolvesShifted shiftedResolvent
  rw [shiftedArg_orbDiag, isUnit_orbDiag_iff hM]
  constructor
  · rintro ⟨hne, hg⟩ y
    rw [hg y, orbDiag_inv hne, siteTrace_orbDiag hM]
    exact inv_mul_cancel₀ (hne y)
  · intro h
    have hne : ∀ y, d y ≠ 0 := fun y hy => by
      have := h y
      change g y * d y = 1 at this
      rw [hy, mul_zero] at this
      exact zero_ne_one this
    refine ⟨hne, fun y => ?_⟩
    rw [orbDiag_inv hne, siteTrace_orbDiag hM]
    exact eq_inv_of_mul_eq_one_left (h y)

/-- The resolvent of a solution at a site-diagonal input is `diag(g)`. -/
lemma shiftedResolvent_orbDiag (hM : 0 < M) {u : σ → ℂ} {S : Matrix σ σ ℝ} {s : ℝ} {z : ℂ} {g : σ → ℂ}
    (h : SolvesShifted (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) S s z g) :
    shiftedResolvent (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) S s z g = orbDiag g := by
  have h' := (solvesShifted_orbDiag_iff hM u S s z g).1 h
  have hne : ∀ y, u y - z - ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) y ≠ 0 := fun y hy => by
    have := h' y
    rw [hy, mul_zero] at this
    exact zero_ne_one this
  unfold shiftedResolvent
  rw [shiftedArg_orbDiag, orbDiag_inv hne]
  congr 1
  funext y
  exact (eq_inv_of_mul_eq_one_left (h' y)).symm

/-- `T_τᵗ𝟙 = 𝟙 + τ/(Δ + τv_*) 𝒬(v - v_*𝟙)` for a symmetric `𝒬`. -/
lemma transformT_transpose_mulVec_one {𝒬 : Matrix σ σ ℂ} (hQ : 𝒬ᵀ = 𝒬) (τ : ℝ) (Δ vs : ℂ) (v : σ → ℂ) :
    (transformT 𝒬 τ Δ vs v)ᵀ *ᵥ (fun _ => 1) = (fun _ => 1) + ((τ : ℂ) / (Δ + τ * vs)) • (𝒬 *ᵥ (v - fun _ => vs)) := by
  have e : Matrix.diagonal (fun x => v x - vs) *ᵥ (fun _ => (1 : ℂ)) = v - fun _ => vs := by
    funext x
    simp [Matrix.mulVec_diagonal]
  rw [transformT, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hQ,
    Matrix.diagonal_transpose, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, e]

end QD.Lib.OrbDiagSolve
