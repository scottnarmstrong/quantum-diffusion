module

public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.Walk
public import QD.Lib.Direction
public import QD.Lib.DirectionContraction

/-!
# Proof of `M2CovarianceClaim` ((6.2))

All three contractions follow from one identity: for a root `b`,
`∑_{ι ∈ b} (V_ι)_{rt} (V_ι)_{uv} = M⁻¹ (S_b)_{rt} 1[u = t, v = r]` (`QD.Lib.Direction.sum_direction_mul`).
-/

public section

open scoped Matrix ComplexConjugate
open QD.Lib.Direction

namespace QD.M2CovarianceClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

section contractions

variable (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (b : Root Λ)
  (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

include hS hsymm

private lemma trace_contraction (r t : Λ × Fin M) :
    (∑ ι : CubeDirection Λ M with ι.root = b, (Z * direction S ι).trace * direction S ι r t) =
      (M : ℂ)⁻¹ * (rootMatrix S b r.1 t.1 : ℂ) * Z r t := by
  have h1 : (∑ ι : CubeDirection Λ M with ι.root = b, (Z * direction S ι).trace * direction S ι r t) =
      ∑ u, ∑ v, Z u v * ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι r t * direction S ι v u := by
    simp only [trace_mul_direction, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ι _ => by ring
  rw [h1]
  simp only [sum_direction_mul S hS hsymm, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma contraction_two :
    (∑ ι : CubeDirection Λ M with ι.root = b, ‖(Z * direction S ι).trace‖ ^ 2) =
      (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z y x) ^ 2 := by
  have hstar : ∀ ι : CubeDirection Λ M,
      conj (Z * direction S ι).trace = ∑ u, ∑ v, conj (Z u v) * direction S ι u v := by
    intro ι
    rw [trace_mul_direction]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact congrArg (conj (Z u v) * ·) ((isHermitian_direction S ι).apply u v)
  have key : (∑ ι : CubeDirection Λ M with ι.root = b,
        (Z * direction S ι).trace * conj (Z * direction S ι).trace) =
      ∑ u : Λ × Fin M, ∑ v : Λ × Fin M, (M : ℂ)⁻¹ * (rootMatrix S b u.1 v.1 : ℂ) * (‖Z u v‖ : ℂ) ^ 2 := by
    simp only [hstar, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Complex.mul_conj' (Z u v), ← mul_assoc, ← trace_contraction S hS hsymm b Z u v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ι _ => by ring
  have hR : (∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z y x) ^ 2) =
      ∑ u : Λ × Fin M, ∑ v : Λ × Fin M, rootMatrix S b u.1 v.1 * ‖Z u v‖ ^ 2 := by
    have h2 : ∀ x y : Λ, hsNorm (block Z y x) ^ 2 = ∑ i, ∑ j, ‖Z (y, i) (x, j)‖ ^ 2 := by
      intro x y
      rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rfl
    simp only [h2, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [rootMatrix_symm S hsymm b x y]
  apply Complex.ofReal_injective
  rw [hR]
  push_cast
  simp only [← Complex.mul_conj']
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.mul_conj']
  ring

private lemma contraction_three (x y : Λ) :
    (∑ ι : CubeDirection Λ M with ι.root = b, (Z * direction S ι).trace • block (direction S ι) x y) =
      ((M : ℂ)⁻¹ * (rootMatrix S b x y : ℂ)) • block Z x y := by
  ext i j
  rw [Matrix.sum_apply]
  exact trace_contraction S hS hsymm b Z (x, i) (y, j)

end contractions

theorem proof : QD.M2CovarianceClaim.Stmt := by
  intro cstar hc0 _ n Λ _ c hlow hdeg M _
  have hc : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hlow x j)
  have hS : ∀ x y : Λ, 0 ≤ walkMatrix c Λ x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hsymm : ∀ x y : Λ, walkMatrix c Λ x y = walkMatrix c Λ y x := QD.Lib.Walk.walkMatrix_symm
  have hS1 : ∀ x y : Λ, walkMatrix c Λ x y ≤ 1 := fun x y =>
    (Finset.single_le_sum (fun z _ => hS x z) (Finset.mem_univ y)).trans_eq (QD.Lib.Walk.walkMatrix_row_sum x)
  refine ⟨fun b Z => ⟨QD.Lib.DirectionContraction.sum_direction_mul_mul _ hS hsymm b Z, contraction_two _ hS hsymm b Z,
    contraction_three _ hS hsymm b Z⟩, ?_, ?_, hsNorm_direction_sq _ hS hS1⟩
  · exact sum_rootMatrix c _ fun x y hxy => ite_eq_right hxy
  · intro ι κ h
    rw [(isHermitian_direction _ ι).eq]
    exact trace_direction_mul_direction _ ι κ h

end QD.M2CovarianceClaim
