module

public import QD.Defs.M13.Rows
public import QD.Defs.M13.RowsEvent
public import QD.Lib.ContinuationMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic

/-!
# The row as a polynomial of the two resolvents and the two inputs

`rowMap up₁ up₂ (A₁, A₂, ψ₂, ψ₁) = ⟨ψ₂, A₂^± P_x A₁^± ψ₁⟩` (with the adjoint for a lower sign) and its first and second
derivatives in the directions that move only the two resolvents.
-/

@[expose] public section

open scoped Matrix

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entries of an orbital matrix. -/
abbrev Ent (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type := Λ × Fin M → Λ × Fin M → ℂ

/-- The state `(A₁, A₂, ψ₂, ψ₁)` of the row. -/
abbrev RowState (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type := Ent Λ M × Ent Λ M × (Λ × Fin M → ℂ) × (Λ × Fin M → ℂ)

/-- The row as a function of the state. -/
def rowMap (up₁ up₂ : Bool) (p : RowState Λ M) : Λ → ℂ :=
  rowVector (M13.signedRes up₂ (Matrix.of p.2.1)) (M13.signedRes up₁ (Matrix.of p.1)) p.2.2.1 p.2.2.2

lemma contDiff_signedRes_apply (up : Bool) (i j : Λ × Fin M) :
    ContDiff ℝ 2 (fun A : Ent Λ M => M13.signedRes up (Matrix.of A) i j) := by
  cases up
  · simp only [M13.signedRes, Bool.false_eq_true, ite_false, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact Complex.conjCLE.contDiff.comp (by fun_prop)
  · simp only [M13.signedRes, ite_true, Matrix.of_apply]
    fun_prop

lemma contDiff_rowMap (up₁ up₂ : Bool) : ContDiff ℝ 2 (rowMap (Λ := Λ) (M := M) up₁ up₂) := by
  refine contDiff_pi.2 fun x => ?_
  have h1 := fun i j => (contDiff_signedRes_apply (Λ := Λ) (M := M) up₁ i j).comp (contDiff_fst (𝕜 := ℝ)
    (E := Ent Λ M) (F := Ent Λ M × (Λ × Fin M → ℂ) × (Λ × Fin M → ℂ)))
  have h2 := fun i j => (contDiff_signedRes_apply (Λ := Λ) (M := M) up₂ i j).comp
    ((contDiff_fst (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ) (E := Ent Λ M)
      (F := Ent Λ M × (Λ × Fin M → ℂ) × (Λ × Fin M → ℂ))))
  simp only [rowMap, rowVector, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  have h3 : ContDiff ℝ 2 (fun p : RowState Λ M => p.2.2.1) := by fun_prop
  have h4 : ContDiff ℝ 2 (fun p : RowState Λ M => p.2.2.2) := by fun_prop
  refine ContDiff.sum fun a _ => ContDiff.mul ?_ (ContDiff.sum fun b _ => ContDiff.mul ?_ ?_)
  · exact Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ a).comp h3)
  · exact ContDiff.sum fun c _ => ContDiff.mul (ContDiff.sum fun d _ => ContDiff.mul (h2 a d) contDiff_const) (h1 c b)
  · exact (contDiff_apply ℝ ℂ b).comp h4

/-- The first-order coefficient: one resolvent replaced by its direction. -/
def rowLin (up₁ up₂ : Bool) (p : RowState Λ M) (B₁ B₂ : Ent Λ M) : Λ → ℂ := fun x =>
  star p.2.2.1 ⬝ᵥ ((M13.signedRes up₂ (Matrix.of B₂) * siteProj M x * M13.signedRes up₁ (Matrix.of p.1) +
    M13.signedRes up₂ (Matrix.of p.2.1) * siteProj M x * M13.signedRes up₁ (Matrix.of B₁)) *ᵥ p.2.2.2)

/-- The second-order coefficient: both resolvents replaced by their directions. -/
def rowQuad (up₁ up₂ : Bool) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (B₁ B₂ : Ent Λ M) : Λ → ℂ := fun x =>
  star ψ₂ ⬝ᵥ ((M13.signedRes up₂ (Matrix.of B₂) * siteProj M x * M13.signedRes up₁ (Matrix.of B₁)) *ᵥ ψ₁)

lemma signedRes_add_smul (up : Bool) (A B : Ent Λ M) (t : ℝ) :
    M13.signedRes up (Matrix.of (A + t • B)) = M13.signedRes up (Matrix.of A) + t • M13.signedRes up (Matrix.of B) := by
  cases up
  · simp only [M13.signedRes, Bool.false_eq_true, ite_false]
    ext i j
    simp [Matrix.conjTranspose_apply]
  · simp only [M13.signedRes, ite_true]
    rfl

lemma rowMap_line (up₁ up₂ : Bool) (p : RowState Λ M) (B₁ B₂ : Ent Λ M) (t : ℝ) :
    rowMap up₁ up₂ (p + t • ((B₁, B₂, 0, 0) : RowState Λ M)) =
      rowMap up₁ up₂ p + t • rowLin up₁ up₂ p B₁ B₂ + (t ^ 2) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂ := by
  funext x
  simp only [rowMap, rowVector, rowLin, rowQuad, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, signedRes_add_smul, Pi.add_apply, Pi.smul_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_add, smul_smul]
  rw [pow_two]
  abel

lemma rowLin_line (up₁ up₂ : Bool) (p : RowState Λ M) (B₁ B₂ : Ent Λ M) (t : ℝ) :
    rowLin up₁ up₂ (p + t • ((B₁, B₂, 0, 0) : RowState Λ M)) B₁ B₂ =
      rowLin up₁ up₂ p B₁ B₂ + (2 * t) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂ := by
  funext x
  simp only [rowLin, rowQuad, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, signedRes_add_smul, Pi.add_apply, Pi.smul_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, two_mul, add_smul]
  abel

lemma hasDerivAt_quadratic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c₀ c₁ c₂ : F) (t : ℝ) :
    HasDerivAt (fun r : ℝ => c₀ + r • c₁ + (r ^ 2) • c₂) (c₁ + (2 * t) • c₂) t := by
  have h1 := ((hasDerivAt_id t).smul_const c₁).const_add c₀
  have h2 := ((hasDerivAt_pow 2 t).smul_const c₂)
  have h := h1.add h2
  simp only [id, one_smul, Nat.cast_ofNat] at h
  convert h using 2
  ring_nf

lemma hasDerivAt_line_state (p N : RowState Λ M) (t : ℝ) : HasDerivAt (fun r : ℝ => p + r • N) N t := by
  simpa using ((hasDerivAt_id t).smul_const N).const_add p

lemma fderiv_rowMap (up₁ up₂ : Bool) (p : RowState Λ M) (B₁ B₂ : Ent Λ M) :
    fderiv ℝ (rowMap up₁ up₂) p (B₁, B₂, 0, 0) = rowLin up₁ up₂ p B₁ B₂ := by
  have hd : DifferentiableAt ℝ (rowMap (Λ := Λ) (M := M) up₁ up₂) (p + (0 : ℝ) • ((B₁, B₂, 0, 0) : RowState Λ M)) :=
    (contDiff_rowMap up₁ up₂).differentiable two_ne_zero _
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_state p (B₁, B₂, 0, 0) 0)
  have h2 : HasDerivAt (fun r : ℝ => rowMap up₁ up₂ (p + r • ((B₁, B₂, 0, 0) : RowState Λ M)))
      (rowLin up₁ up₂ p B₁ B₂ + (2 * 0 : ℝ) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂) 0 := by
    simp only [rowMap_line]
    exact hasDerivAt_quadratic _ _ _ 0
  have h4 := h1.unique h2
  rwa [zero_smul, add_zero, mul_zero, zero_smul, add_zero] at h4

lemma fderiv_fderiv_rowMap (up₁ up₂ : Bool) (p : RowState Λ M) (B₁ B₂ : Ent Λ M) :
    fderiv ℝ (fderiv ℝ (rowMap up₁ up₂)) p (B₁, B₂, 0, 0) (B₁, B₂, 0, 0) =
      (2 : ℝ) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂ := by
  set N : RowState Λ M := (B₁, B₂, 0, 0) with hN
  have hd : Differentiable ℝ (fderiv ℝ (rowMap (Λ := Λ) (M := M) up₁ up₂)) :=
    ((contDiff_rowMap up₁ up₂).fderiv_right (m := 1) (le_of_eq (by norm_num))).differentiable one_ne_zero
  set g : RowState Λ M → Λ → ℂ := fun y => fderiv ℝ (rowMap up₁ up₂) y N with hg
  have hflip : fderiv ℝ g p N = fderiv ℝ (fderiv ℝ (rowMap up₁ up₂)) p N N := by
    rw [hg, fderiv_clm_apply (hd p) (differentiableAt_const N)]
    simp
  have hgd : DifferentiableAt ℝ g (p + (0 : ℝ) • N) := (hd _).clm_apply (differentiableAt_const N)
  have h1 := hgd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_state p N 0)
  have h2 : HasDerivAt (fun r : ℝ => g (p + r • N)) ((2 : ℝ) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂) 0 := by
    have e : (fun r : ℝ => g (p + r • N)) = fun r => rowLin up₁ up₂ p B₁ B₂ +
        r • ((2 : ℝ) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂) := by
      funext r
      simp only [hg, hN, fderiv_rowMap, rowLin_line, smul_smul, mul_comm]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • rowQuad up₁ up₂ p.2.2.1 p.2.2.2 B₁ B₂)).const_add
      (rowLin up₁ up₂ p B₁ B₂)
  have h4 := h1.unique h2
  rw [zero_smul, add_zero, hflip] at h4
  exact h4

/-! ### The coefficients of the row -/

lemma signedRes_resolventNoise (S : Matrix Λ Λ ℝ) (up : Bool) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) :
    M13.signedRes up (resolventNoise S s G ι) = resolventNoise S s (M13.signedRes up G) ι := by
  cases up
  · exact (QD.Lib.ContinuationMap.resolventNoise_conjTranspose S s G ι).symm
  · rfl

lemma signedRes_resolventDrift (S : Matrix Λ Λ ℝ) (up : Bool) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M13.signedRes up (resolventDrift S s G) = resolventDrift S s (M13.signedRes up G) := by
  cases up
  · exact (QD.Lib.ContinuationMap.resolventDrift_conjTranspose S s G).symm
  · rfl

/-- The noise coefficient of the row is the first-order coefficient in the noise directions of the two resolvents. -/
lemma rowLin_noise (S : Matrix Λ Λ ℝ) (up₁ up₂ : Bool) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ψ₂ ψ₁ : Λ × Fin M → ℂ) (ι : CubeDirection Λ M) :
    rowLin up₁ up₂ (Matrix.of.symm G₁, Matrix.of.symm G₂, ψ₂, ψ₁) (Matrix.of.symm (resolventNoise S s G₁ ι))
        (Matrix.of.symm (resolventNoise S s G₂ ι)) =
      rowNoise S s (M13.signedRes up₂ G₂) (M13.signedRes up₁ G₁) ψ₂ ψ₁ ι := by
  funext x
  simp only [rowLin, rowNoise, Equiv.apply_symm_apply, signedRes_resolventNoise]

/-- The drift of the row by Itô's product rule is `Y S X + Y^d`. -/
lemma rowLin_drift (S : Matrix Λ Λ ℝ) (up₁ up₂ : Bool) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    rowLin up₁ up₂ (Matrix.of.symm G₁, Matrix.of.symm G₂, ψ₂, ψ₁) (Matrix.of.symm (resolventDrift S s G₁))
        (Matrix.of.symm (resolventDrift S s G₂)) + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M,
        (2 : ℝ) • rowQuad up₁ up₂ ψ₂ ψ₁ (Matrix.of.symm (resolventNoise S s G₁ ι))
          (Matrix.of.symm (resolventNoise S s G₂ ι)) =
      (rowVector (M13.signedRes up₂ G₂) (M13.signedRes up₁ G₁) ψ₂ ψ₁ ᵥ* cplx S ᵥ*
          twoRes (M13.signedRes up₂ G₂) (M13.signedRes up₁ G₁)) +
        rowDrift S s (M13.signedRes up₂ G₂) (M13.signedRes up₁ G₁) ψ₂ ψ₁ := by
  funext x
  simp only [rowLin, rowQuad, rowDrift, Equiv.apply_symm_apply, signedRes_resolventNoise, signedRes_resolventDrift,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, add_sub_cancel]
  rw [← Finset.smul_sum, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]

end QD.RowsEvolution
