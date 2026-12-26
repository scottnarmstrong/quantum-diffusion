module

public import QD.Proofs.Column.Psi
public import QD.Proofs.Column.Bounds
public import QD.Proofs.Column.Splits

/-!
# Lemma 8.19: the forcing term

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The forcing** (proof of Lemma 8.19): (6.18) at every site, then (6.13) and Minkowski over the splits. -/
lemma sum_forcing_le (S : Matrix Λ Λ ℝ) (hSnn : ∀ x y, 0 ≤ S x y) (g₀ : Λ → ℂ)
    (hW0 : ∀ x, 0 ≤ M4.weightField S g₀ x) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Wm Nf : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hNf : ∀ ι, Nf ι = -(G * Wm ι * G))
    {γ : ℕ → ℝ} (hγpos : ∀ j, 0 < γ j) (hγ0 : γ 0 = 1) {CB : ℝ} (hCB : 0 < CB)
    (hbrk : ∀ (j : Fin 3 → ℕ) (u₃ f : Λ × Fin M → ℂ), ∑ ι, ‖f ⬝ᵥ (orbDisplaceNorm γ j (Wm ι) *ᵥ u₃)‖ ^ 2 ≤
      CB * (γ (multiIndexAbs j) ^ 2)⁻¹ / M * ∑ i, (S *ᵥ fun x => nsq x u₃) i.1 * ‖f i‖ ^ 2)
    (x₀ : Λ) (ψ : Fin M → ℂ) (k : Fin 3 → ℕ) (lam : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ)
    (hlam0 : ∀ t ∈ splitIdx k, 0 < lam t)
    (hΨlam : ∀ t ∈ splitIdx k, M4.psiTerm S g₀ G x₀ ψ γ t.1 t.2 (k - t.1 - t.2) ≤ lam t ^ 2) {Ls : ℝ}
    (hlamsum : ∑ t ∈ splitIdx k, splitWt γ k t * lam t ≤ Ls) :
    ∑ ι, ∑ y, M4.weightField S g₀ y * nsq y (orbDisplaceNorm γ k (Nf ι) *ᵥ embed x₀ ψ) ≤ CB * Ls ^ 2 := by
  set W : Λ → ℝ := M4.weightField S g₀ with hW
  set u : Λ × Fin M → ℂ := embed x₀ ψ with hu
  set p : Λ → ℝ := fun y => M3.columnWeight G x₀ ψ y with hp
  have hp0 : ∀ y, 0 ≤ p y := QD.Lib.columnWeight_nonneg G x₀ ψ
  have hpn : ∀ y, nsq y (G *ᵥ u) = p y := fun y => (columnWeight_eq_nsq _ _ _ _).symm
  set X : Λ → Λ → ℝ := fun x y => blockSq G x y with hXdef
  have hX0 : ∀ x y, 0 ≤ X x y := fun x y => blockSq_nonneg G x y
  have hcf0 : ∀ t ∈ splitIdx k, 0 ≤ splitWt γ k t := fun t _ => splitCoeff_nonneg hγpos _ _ _
  have hrow : ∀ x, ∑ ι, nsq x (Nf ι *ᵥ u) ≤ CB * ∑ y, X x y * (S *ᵥ p) y := by
    intro x
    have h8 := sum_nsq_bracket_le G Wm (G *ᵥ u) (S *ᵥ p) (CB := CB) (fun f => by
      have h9 := hbrk 0 (G *ᵥ u) f
      have e0 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm γ 0 Z = Z := fun Z => displace_zero γ hγ0 Z
      have e1 : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by simp [multiIndexAbs, hγ0]
      have e2 : (fun x => nsq x (G *ᵥ u)) = p := funext hpn
      simpa only [e0, e1, e2, mul_one] using h9) x
    refine le_of_eq_of_le (Finset.sum_congr rfl fun ι _ => ?_) h8
    rw [hNf, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    unfold nsq
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.neg_apply, norm_neg]
  set d : Λ → ℝ := fun x => (displacementMonomial k (x.1 - x₀.1) : ℝ) / γ (multiIndexAbs k) with hddef
  have hdisp : ∀ ι x, nsq x (orbDisplaceNorm γ k (Nf ι) *ᵥ u) = d x ^ 2 * nsq x (Nf ι *ᵥ u) := by
    intro ι x
    rw [hu, ← columnWeight_eq_nsq, ← columnWeight_eq_nsq, columnWeight_displace]
    simp only [hddef, div_pow]
  set μ : Λ × Λ × Λ → ℝ := fun z => W z.1 * X z.1 z.2.1 * S z.2.1 z.2.2 * p z.2.2 with hμ
  have hμ0 : ∀ z, 0 ≤ μ z := fun z =>
    mul_nonneg (mul_nonneg (mul_nonneg (hW0 _) (hX0 _ _)) (hSnn _ _)) (hp0 _)
  set f : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → Λ × Λ × Λ → ℝ := fun t z =>
    ((displacementMonomial t.1 (z.1.1 - z.2.1.1) : ℝ) / γ (multiIndexAbs t.1)) *
    ((displacementMonomial t.2 (z.2.1.1 - z.2.2.1) : ℝ) / γ (multiIndexAbs t.2)) *
    ((displacementMonomial (k - t.1 - t.2) (z.2.2.1 - x₀.1) : ℝ) / γ (multiIndexAbs (k - t.1 - t.2))) with hfdef
  have hdf' : ∀ z : Λ × Λ × Λ, d z.1 = ∑ t ∈ splitIdx k, splitWt γ k t * f t z := by
    intro z
    have h8 := monomial_split hγpos k (z.1.1 - z.2.1.1) (z.2.1.1 - z.2.2.1) (z.2.2.1 - x₀.1)
    have e : z.1.1 - z.2.1.1 + (z.2.1.1 - z.2.2.1) + (z.2.2.1 - x₀.1) = z.1.1 - x₀.1 := by abel
    rw [e] at h8
    exact h8
  have htriple : ∀ F₀ : Λ × Λ × Λ → ℝ, ∑ z, F₀ z = ∑ x, ∑ y, ∑ y', F₀ (x, y, y') := by
    intro F₀
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  have h1' : ∑ ι, ∑ y, W y * nsq y (orbDisplaceNorm γ k (Nf ι) *ᵥ u) ≤ CB * ∑ z, μ z * d z.1 ^ 2 := by
    have e : ∑ ι, ∑ y, W y * nsq y (orbDisplaceNorm γ k (Nf ι) *ᵥ u) =
        ∑ x, W x * d x ^ 2 * ∑ ι, nsq x (Nf ι *ᵥ u) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ι _ => by rw [hdisp, mul_assoc]
    rw [e, htriple, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (hW0 _) (sq_nonneg _))).trans_eq ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hμ]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have hnormsq : ∀ (z : Λ × Λ × Λ) (v : ℝ), ‖((√(μ z) * v : ℝ) : ℂ)‖ ^ 2 = μ z * v ^ 2 := by
    intro z v
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ0 z)]
  have h2' := sum_norm_sum_le_sq (splitIdx k) (splitWt γ k) lam hcf0 hlam0 (fun t z => ((√(μ z) * f t z : ℝ) : ℂ)) (fun t htI => by
    refine le_of_eq_of_le ?_ (hΨlam t htI)
    rw [psiTerm_eq, ← htriple (fun z => W z.1 * X z.1 z.2.1 * S z.2.1 z.2.2 * p z.2.2 *
      ((displacementMonomial t.1 (z.1.1 - z.2.1.1) : ℝ) ^ 2 / γ (multiIndexAbs t.1) ^ 2) *
      ((displacementMonomial t.2 (z.2.1.1 - z.2.2.1) : ℝ) ^ 2 / γ (multiIndexAbs t.2) ^ 2) *
      ((displacementMonomial (k - t.1 - t.2) (z.2.2.1 - x₀.1) : ℝ) ^ 2 /
        γ (multiIndexAbs (k - t.1 - t.2)) ^ 2))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hnormsq]
    simp only [hμ, hfdef]
    ring)
  have h3' : ∑ z, μ z * d z.1 ^ 2 = ∑ z, ‖∑ t ∈ splitIdx k, (splitWt γ k t : ℂ) * ((√(μ z) * f t z : ℝ) : ℂ)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : ∑ t ∈ splitIdx k, (splitWt γ k t : ℂ) * ((√(μ z) * f t z : ℝ) : ℂ) = ((√(μ z) * d z.1 : ℝ) : ℂ) := by
      rw [hdf', Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    rw [e, hnormsq]
  refine h1'.trans (mul_le_mul_of_nonneg_left ?_ hCB.le)
  rw [h3']
  exact h2'.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun t ht' => mul_nonneg (hcf0 t ht') (hlam0 t ht').le)
    hlamsum 2)

end QD.Column
