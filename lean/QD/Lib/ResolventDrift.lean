module

public import QD.Defs.M2.Ito
public import QD.Defs.M3.Columns
public import QD.Defs.M3.Drift
public import QD.Defs.M2.Displacement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Library: fibre vectors, the rank-one bracket, and the drift over all roots

The squared norm of a fibre, the vector supported on one fibre, the rank-one bracket obtained from the positive semidefinite form
of (6.18) (proof of Lemma 8.17, §8.5), and `𝒲 = resolventDriftOn` with all roots.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib

variable {σ ξ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ξ] {M : ℕ}

/-- The squared norm of the fibre of `v` at the site `x`. -/
noncomputable def nsq (x : σ) (v : σ × Fin M → ℂ) : ℝ :=
  ∑ a, ‖v (x, a)‖ ^ 2

/-- The vector which is `ψ` on the fibre at `y` and `0` elsewhere. -/
def embed (y : σ) (ψ : Fin M → ℂ) : σ × Fin M → ℂ :=
  fun j => if j.1 = y then ψ j.2 else 0

omit [Fintype σ] [DecidableEq σ] in
lemma nsq_nonneg (x : σ) (v : σ × Fin M → ℂ) : 0 ≤ nsq x v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq σ] in
lemma sum_nsq (v : σ × Fin M → ℂ) : ∑ x, nsq x v = ∑ j, ‖v j‖ ^ 2 :=
  (Fintype.sum_prod_type (fun j : σ × Fin M => ‖v j‖ ^ 2)).symm

lemma mulVec_embed (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (ψ : Fin M → ℂ) :
    block G x y *ᵥ ψ = fun a => (G *ᵥ embed y ψ) (x, a) := by
  funext a
  change ∑ b, G (x, a) (y, b) * ψ b = ∑ j, G (x, a) j * embed y ψ j
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp [embed]
  · intro z _ hz
    simp [embed, hz]
  · simp

lemma columnWeight_eq_nsq (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ x : σ) (ψ : Fin M → ℂ) :
    M3.columnWeight G x₀ ψ x = nsq x (G *ᵥ embed x₀ ψ) := by
  rw [M3.columnWeight, mulVec_embed]
  rfl

omit [DecidableEq σ] in
/-- The bracket of positive semidefiniteness, evaluated at a vector. -/
lemma sum_dot_le_of_posSemidef (W : ξ → Matrix (σ × Fin M) (σ × Fin M) ℂ) (u₀ : σ × Fin M → ℂ)
    [DecidableEq σ] (d : σ × Fin M → ℝ)
    (h : (Matrix.diagonal (fun j => (d j : ℂ)) -
      ∑ i, W i * Matrix.vecMulVec u₀ (star u₀) * (W i)ᴴ).PosSemidef) (f : σ × Fin M → ℂ) :
    ∑ i, ‖f ⬝ᵥ (W i *ᵥ u₀)‖ ^ 2 ≤ ∑ j, d j * ‖f j‖ ^ 2 := by
  have h1 := h.dotProduct_mulVec_nonneg (star f)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum, star_star] at h1
  have h2 : f ⬝ᵥ (Matrix.diagonal (fun j => (d j : ℂ)) *ᵥ star f) = ((∑ j, d j * ‖f j‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    change f j * ((d j : ℂ) * star (f j)) = (d j : ℂ) * (f j * star (f j))
    ring
  have h3 : ∀ i, f ⬝ᵥ ((W i * Matrix.vecMulVec u₀ (star u₀) * (W i)ᴴ) *ᵥ star f) =
      ((‖f ⬝ᵥ (W i *ᵥ u₀)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h4 : W i * Matrix.vecMulVec u₀ (star u₀) * (W i)ᴴ =
        Matrix.vecMulVec (W i *ᵥ u₀) (star (W i *ᵥ u₀)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
    rw [h4, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    congr 1
    change star (W i *ᵥ u₀) ⬝ᵥ star f = star (f ⬝ᵥ (W i *ᵥ u₀))
    rw [Matrix.star_dotProduct_star]
  simp only [h2, h3, ← Complex.ofReal_sum, ← Complex.ofReal_sub] at h1
  exact sub_nonneg.1 (Complex.zero_le_real.1 h1)

section Lattice

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The rank-one bracket from the positive semidefinite form of (6.18), in either orientation. -/
lemma dot_bracket (S : Matrix Λ Λ ℝ) (V W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (u₀ : Λ × Fin M → ℂ) (CB : ℝ)
    (h8 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, V ι * Z * (V ι)ᴴ).PosSemidef ∧
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, (V ι)ᴴ * Z * V ι).PosSemidef)
    (hW : (∀ ι, W ι = V ι) ∨ ∀ ι, W ι = (V ι)ᴴ) (f : Λ × Fin M → ℂ) :
    ∑ ι, ‖f ⬝ᵥ (W ι *ᵥ u₀)‖ ^ 2 ≤ CB / M * ∑ j, (S *ᵥ fun x => nsq x u₀) j.1 * ‖f j‖ ^ 2 := by
  set p : Λ → ℝ := fun x => nsq x u₀ with hp
  set q : Λ → ℝ := S *ᵥ p with hq
  set d : Λ × Fin M → ℝ := fun j => CB / M * q j.1 with hd'
  have hdiag : ((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces (Matrix.vecMulVec u₀ (star u₀))) =
      Matrix.diagonal (fun j => (d j : ℂ)) := by
    have htr : siteTraces (Matrix.vecMulVec u₀ (star u₀)) = fun y => (((M : ℝ)⁻¹ * p y : ℝ) : ℂ) := by
      funext y
      simp only [siteTraces, siteTrace, Matrix.vecMulVec_apply, Pi.star_apply, hp, nsq]
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    have hmv : ∀ y, (cplx S *ᵥ fun y => (((M : ℝ)⁻¹ * p y : ℝ) : ℂ)) y = (((M : ℝ)⁻¹ * q y : ℝ) : ℂ) := by
      intro y
      simp only [hq, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply]
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [htr, orbDiag, ← Matrix.diagonal_smul]
    congr 1
    funext j
    rw [Pi.smul_apply, hmv, smul_eq_mul, ← Complex.ofReal_mul, hd']
    congr 1
    ring
  have h9 := h8 (Matrix.vecMulVec u₀ (star u₀)) (Matrix.posSemidef_vecMulVec_self_star _)
  rw [hdiag] at h9
  have hpsd : (Matrix.diagonal (fun j => (d j : ℂ)) -
      ∑ ι, W ι * Matrix.vecMulVec u₀ (star u₀) * (W ι)ᴴ).PosSemidef := by
    rcases hW with hW | hW
    · simp only [hW]
      exact h9.1
    · have h11 : ∀ ι, (W ι)ᴴ = V ι := fun ι => by rw [hW, Matrix.conjTranspose_conjTranspose]
      simp only [h11]
      simp only [hW]
      exact h9.2
  refine (sum_dot_le_of_posSemidef W u₀ d hpsd f).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hd']; ring

/-- With all roots, the drift over a set of roots is the drift `𝒲` of (6.5). -/
lemma resolventDrift_eq (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    resolventDrift S s G = M3.resolventDriftOn S s G Finset.univ := by
  have hst : ∀ (β : Type) (t : Finset β) (Z : β → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      siteTraces (∑ i ∈ t, Z i) = ∑ i ∈ t, siteTraces (Z i) := by
    intro β t Z
    funext x
    simp [siteTraces, siteTrace, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hdiag : ∀ (β : Type) (t : Finset β) (f : β → Λ → ℂ),
      (orbDiag (∑ i ∈ t, f i) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ∑ i ∈ t, orbDiag (f i) := by
    intro β t f
    ext p q
    simp only [orbDiag, Matrix.sum_apply, Matrix.diagonal_apply, Finset.sum_apply]
    split_ifs <;> simp
  simp only [resolventDrift, M3.resolventDriftOn, M3.upsilonOn, M3.upsilonZeroOn, M3.traceDriftOn, upsilon,
    rootTraceDrift, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum, hst, hdiag,
    Matrix.mulVec_sum]

end Lattice

end QD.Lib
