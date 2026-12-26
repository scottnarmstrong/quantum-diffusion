module

public import QD.Proofs.Continuation.Basic
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The walk matrix in its eigenbasis

`S = U diag(μ) U^*` with `0 ≤ μ ≤ 1`; the walk kernel `K_s = (λ - sS)⁻¹` and the energy forms `ℰ_{τ,a}` are functions of `S`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenvalues of `S` are at most one when `1 - S ⪰ 0`. -/
lemma le_one_of_fc {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hS : cplx S = fc U fun k => (μ k : ℂ)) (hL : (1 - cplx S).PosSemidef) (k : n) : μ k ≤ 1 := by
  have h1 : 1 - cplx S = fc U fun j => ((1 - μ j : ℝ) : ℂ) := by
    rw [hS, ← fc_one hU2, fc_sub]
    congr 1
    funext j
    simp
  have h2 := hL.dotProduct_mulVec_nonneg (U *ᵥ Pi.single k 1)
  rw [h1] at h2
  have h3 := Complex.nonneg_iff.1 h2
  rw [re_dot_fc_real, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] at h3
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h3
  simp only [Pi.single_eq_same, norm_one, one_pow, mul_one] at h3
  linarith [h3.1]

/-- A real symmetric matrix with `0 ⪯ S ⪯ 1` in an eigenbasis. -/
lemma exists_fc_of_psd {S : Matrix n n ℝ} (hP : (cplx S).PosSemidef) (hL : (1 - cplx S).PosSemidef) :
    ∃ (U : Matrix n n ℂ) (μ : n → ℝ), star U * U = 1 ∧ U * star U = 1 ∧ (∀ k, 0 ≤ μ k ∧ μ k ≤ 1) ∧
      cplx S = fc U fun k => (μ k : ℂ) :=
  ⟨_, _, eigenvectorUnitary_star_mul hP.1, eigenvectorUnitary_mul_star hP.1,
    fun k => ⟨hP.eigenvalues_nonneg k, le_one_of_fc (eigenvectorUnitary_star_mul hP.1)
      (eigenvectorUnitary_mul_star hP.1) (eq_fc_eigenvalues hP.1) hL k⟩, eq_fc_eigenvalues hP.1⟩

/-- The walk kernel `(λ - sS)⁻¹` in the eigenbasis of `S`. -/
lemma walkKernel_fc {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hS : cplx S = fc U fun k => (μ k : ℂ)) {s : ℝ} {m₁ m₂ : ℂ} (hne : ∀ k, walkLambda m₁ m₂ - s * μ k ≠ 0) :
    walkKernel S s m₁ m₂ = fc U fun k => (walkLambda m₁ m₂ - s * μ k)⁻¹ := by
  have h : walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S = fc U fun k => walkLambda m₁ m₂ - s * μ k := by
    rw [hS, fc_smul, ← fc_const hU2, fc_sub]
    rfl
  rw [walkKernel, h, fc_inv hU1 hU2 hne]
  rfl

/-- The energy form `ℰ_{t,a}` in the eigenbasis of `S`. -/
lemma energyForm_fc {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hS : cplx S = fc U fun k => (μ k : ℂ)) (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) {t a : ℝ}
    (hat : 0 < a + t) :
    energyForm S t a = fc U fun k => (((1 - μ k + a) / (1 - μ k + a + t) : ℝ) : ℂ) := by
  have hpos : ∀ k, 0 < 1 - μ k + a + t := fun k => by linarith [(hμ k).2]
  have h1 : 1 - cplx S + (a : ℂ) • (1 : Matrix n n ℂ) = fc U fun k => ((1 - μ k + a : ℝ) : ℂ) := by
    rw [hS, ← fc_const hU2, ← fc_one hU2, fc_sub, fc_add]
    congr 1
    funext k
    simp
  have h2 : 1 - cplx S + ((a + t : ℝ) : ℂ) • (1 : Matrix n n ℂ) = fc U fun k => ((1 - μ k + a + t : ℝ) : ℂ) := by
    rw [hS, ← fc_const hU2, ← fc_one hU2, fc_sub, fc_add]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    push_cast
    ring
  have hne : ∀ k, ((1 - μ k + a + t : ℝ) : ℂ) ≠ 0 := fun k => by exact_mod_cast (hpos k).ne'
  rw [energyForm, h1, h2, fc_inv hU1 hU2 hne, fc_mul hU1]
  congr 1
  funext k
  simp only [Pi.mul_apply, Pi.inv_apply]
  push_cast
  ring

end QD.Continuation
