module

public import QD.Proofs.Column.Phi
public import QD.Proofs.Column.Bounds
public import QD.Proofs.Column.Splits
public import QD.Lib.BlockTools
public import QD.Lib.OrbDisplace
public import QD.Lib.Split
public import QD.Defs.M4.Bounds
public import QD.Defs.M2.Ito

/-!
# Lemma 8.19: the martingale term

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The three factors of a split have order at most `|k|`. -/
lemma multiIndexAbs_le_of_splitIdx {k : Fin 3 → ℕ} {t : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ)} (ht : t ∈ splitIdx k) :
    multiIndexAbs t.1 ≤ multiIndexAbs k ∧ multiIndexAbs t.2 ≤ multiIndexAbs k ∧
      multiIndexAbs (k - t.1 - t.2) ≤ multiIndexAbs k := by
  rw [splitIdx, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Iic] at ht
  have := multiIndexAbs_split ht.1 ht.2
  omega

/-- **The martingale term** (proof of Lemma 8.19): (6.13), then (6.18) for the middle factor, (8.7) for the others. -/
lemma sum_inner_colT_sq_le (S : Matrix Λ Λ ℝ) (hSsymm : ∀ x y, S x y = S y x) (hSnn : ∀ x y, 0 ≤ S x y)
    (hSrow : ∀ x, ∑ y, S x y = 1) {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) {R : ℝ} (hR0 : 0 < R) (hWhi : ∀ x, W x ≤ R)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Wm Nf : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hNf : ∀ ι, Nf ι = -(G * Wm ι * G)) {γ : ℕ → ℝ} (hγpos : ∀ j, 0 < γ j) (hγ1 : ∀ j, 1 ≤ γ j) {CB : ℝ}
    (hCB : 0 < CB) (hM : 1 ≤ M)
    (hbrk : ∀ (j : Fin 3 → ℕ) (u₃ f : Λ × Fin M → ℂ), ∑ ι, ‖f ⬝ᵥ (orbDisplaceNorm γ j (Wm ι) *ᵥ u₃)‖ ^ 2 ≤
      CB * (γ (multiIndexAbs j) ^ 2)⁻¹ / M * ∑ i, (S *ᵥ fun x => nsq x u₃) i.1 * ‖f i‖ ^ 2)
    (x₀ : Λ) (ψ : Fin M → ℂ) (k : Fin 3 → ℕ) {h U υ bb fF Kq : ℝ} (hh0 : 0 < h) (hU0 : 0 < U) (hυ0 : 0 < υ)
    (hυbb : υ ≤ bb) (hfF0 : 0 < fF) {q topq : ℕ} (htop : multiIndexAbs k ≤ topq)
    (htot : ∑ t ∈ splitIdx k, splitWt γ k t ≤ Kq)
    (hcol : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ topq →
      √(∑ y, M3.columnWeight (orbDisplaceNorm γ j G) x₀ ψ y ^ 2) ≤
        5 * R ^ 2 * h * υ ^ (1 - M4.thetaIndex q j) * bb ^ M4.thetaIndex q j)
    (hsite : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ topq → ∀ y : Λ, ‖orbDisplaceNorm γ j G * siteProj M y‖ ≤ 5 * R ^ 2 * h)
    (hnorm : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ topq → ‖orbDisplaceNorm γ j G‖ ≤ 28 * R * fF * h ^ 2)
    (hTG : ∑ y, W y * nsq y (orbDisplaceNorm γ k G *ᵥ embed x₀ ψ) ≤ h ^ 2 * U) :
    ∑ ι, ⟪colT W γ k (embed x₀ ψ) (Matrix.of.symm G), colT W γ k (embed x₀ ψ) (Matrix.of.symm (Nf ι))⟫_ℝ ^ 2 ≤
      Kq ^ 2 * (CB * (M : ℝ)⁻¹ * (700 * R ^ 6 * bb * fF * h ^ 6 * U)) := by
  set u : Λ × Fin M → ℂ := embed x₀ ψ with hu
  have hbb0 : 0 < bb := hυ0.trans_le hυbb
  have hcf0 : ∀ t ∈ splitIdx k, 0 ≤ splitWt γ k t := fun t _ => splitCoeff_nonneg hγpos _ _ _
  have hθ : ∀ j, 0 ≤ M4.thetaIndex q j ∧ M4.thetaIndex q j ≤ 1 := fun j =>
    ⟨le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one, min_le_right _ _⟩
  have hsplitM : ∀ A U₀ B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm γ k (A * U₀ * B) =
      ∑ t ∈ splitIdx k, (splitWt γ k t : ℂ) • (orbDisplaceNorm γ t.1 A * orbDisplaceNorm γ t.2 U₀ *
        orbDisplaceNorm γ (k - t.1 - t.2) B) := by
    intro A U₀ B
    rw [orbDisplaceNorm_mul_mul hγpos, splitIdx, Finset.sum_sigma]
  set v : Λ × Fin M → ℂ := fun j => (W j.1 : ℂ) * (orbDisplaceNorm γ k G *ᵥ u) j with hv
  have hvn : ∑ j, ‖v j‖ ^ 2 ≤ R * (h ^ 2 * U) := by
    have e : ∑ j, ‖v j‖ ^ 2 = ∑ y, W y * (W y * nsq y (orbDisplaceNorm γ k G *ᵥ u)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold nsq
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 _)]
      ring
    rw [e]
    have h8 : ∑ y, W y * nsq y (orbDisplaceNorm γ k G *ᵥ u) ≤ h ^ 2 * U := by
      exact hTG
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 hR0.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hWhi y)
      (mul_nonneg (hW0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  set Tm : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → CubeDirection Λ M → ℂ := fun t ι =>
    (star v ᵥ* orbDisplaceNorm γ t.1 G) ⬝ᵥ
      (orbDisplaceNorm γ t.2 (Wm ι) *ᵥ (orbDisplaceNorm γ (k - t.1 - t.2) G *ᵥ u)) with hTm
  have hpairT : ∀ ι, star v ⬝ᵥ (orbDisplaceNorm γ k (Nf ι) *ᵥ u) = -∑ t ∈ splitIdx k, (splitWt γ k t : ℂ) * Tm t ι := by
    intro ι
    have e : orbDisplaceNorm γ k (Nf ι) = -orbDisplaceNorm γ k (G * Wm ι * G) := by
      rw [hNf, QD.Lib.OrbDisplace.orbDisplaceNorm_neg]
    rw [e, Matrix.neg_mulVec, dotProduct_neg, hsplitM, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hTm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
  set Lm : ℝ := CB * (M : ℝ)⁻¹ * (700 * R ^ 6 * bb * fF * h ^ 6 * U) with hLm
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hLm0 : 0 < Lm := by positivity
  have hTmL : ∀ t ∈ splitIdx k, ∑ ι, ‖Tm t ι‖ ^ 2 ≤ √Lm ^ 2 := by
    intro t htI
    rw [Real.sq_sqrt hLm0.le]
    have hm := multiIndexAbs_le_of_splitIdx htI
    have hk1t : multiIndexAbs t.1 ≤ topq := hm.1.trans htop
    have hk3t : multiIndexAbs (k - t.1 - t.2) ≤ topq := hm.2.2.trans htop
    set u₃ := orbDisplaceNorm γ (k - t.1 - t.2) G *ᵥ u with hu₃
    set A := orbDisplaceNorm γ t.1 G with hA
    set f := star v ᵥ* A with hf'
    have hfn : ∀ j, ‖f j‖ = ‖(Aᴴ *ᵥ v) j‖ := by
      intro j
      have e : Aᴴ *ᵥ v = star f := by
        rw [hf', Matrix.star_vecMul, star_star]
      rw [e, Pi.star_apply, norm_star]
    have h8 := hbrk t.2 u₃ f
    have hγ2 : (γ (multiIndexAbs t.2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hγ1 _))
    set p3 : Λ → ℝ := fun x => nsq x u₃ with hp3
    have hp30 : ∀ x, 0 ≤ p3 x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    set n1 : Λ → ℝ := fun y => nsq y (Aᴴ *ᵥ v) with hn1'
    have hn10 : ∀ y, 0 ≤ n1 y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsumform : ∑ i, (S *ᵥ p3) i.1 * ‖f i‖ ^ 2 = ∑ y, (S *ᵥ p3) y * n1 y := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hn1', nsq, Finset.mul_sum, hfn]
    set V2 : ℝ := ∑ j, ‖v j‖ ^ 2 with hV2
    have hV20 : 0 ≤ V2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp3b : √(∑ x, p3 x ^ 2) ≤ 5 * R ^ 2 * h * bb := by
      have h9 := hcol _ hk3t
      have e : ∀ x, M3.columnWeight (orbDisplaceNorm γ (k - t.1 - t.2) G) x₀ ψ x = p3 x := fun x =>
        columnWeight_eq_nsq _ _ _ _
      simp only [e] at h9
      refine h9.trans ?_
      set θ := M4.thetaIndex q (k - t.1 - t.2) with hθdef
      have h10 : υ ^ (1 - θ) * bb ^ θ ≤ bb := by
        have h11 : υ ^ (1 - θ) ≤ bb ^ (1 - θ) :=
          Real.rpow_le_rpow hυ0.le hυbb (by linarith [(hθ (k - t.1 - t.2)).2])
        refine (mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hbb0.le _)).trans_eq ?_
        rw [← Real.rpow_add hbb0, sub_add_cancel, Real.rpow_one]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h10 (by positivity)
    have hsite' : ∀ y : Λ, ‖A * siteProj M y‖ ≤ 5 * R ^ 2 * h := fun y => hsite _ hk1t y
    have hn1max : ∀ y, n1 y ≤ (5 * R ^ 2 * h) ^ 2 * V2 := fun y => nsq_adjoint_mulVec_le A y (hsite' y) v
    have hn1sum : ∑ y, n1 y ≤ (28 * R * fF * h ^ 2) ^ 2 * V2 := by
      have h9 := Matrix.l2_opNorm_mulVec Aᴴ (WithLp.toLp 2 v)
      rw [Matrix.l2_opNorm_conjTranspose] at h9
      have h10 := h9.trans (mul_le_mul_of_nonneg_right (hnorm _ hk1t) (norm_nonneg _))
      have h11 := pow_le_pow_left₀ (norm_nonneg _) h10 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h11
      rw [sum_nsq]
      exact h11
    have hn1sq : √(∑ y, n1 y ^ 2) ≤ (5 * R ^ 2 * h) * (28 * R * fF * h ^ 2) * V2 := by
      have h9 : ∑ y, n1 y ^ 2 ≤ ((5 * R ^ 2 * h) ^ 2 * V2) * ∑ y, n1 y := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hn1max y) (hn10 y)
      rw [Real.sqrt_le_left (mul_nonneg (by positivity) hV20)]
      refine h9.trans ((mul_le_mul_of_nonneg_left hn1sum (mul_nonneg (sq_nonneg _) hV20)).trans_eq ?_)
      ring
    have hcs' : ∑ y, (S *ᵥ p3) y * n1 y ≤ √(∑ x, p3 x ^ 2) * √(∑ y, n1 y ^ 2) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (S *ᵥ p3) n1).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sum_mulVec_sq_le S hSsymm hSnn hSrow p3))
        (Real.sqrt_nonneg _)
    have hS0 : 0 ≤ ∑ y, (S *ᵥ p3) y * n1 y := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hSnn _ _) (hp30 _)) (hn10 _)
    have hfin : ∑ y, (S *ᵥ p3) y * n1 y ≤ 700 * R ^ 6 * bb * fF * h ^ 6 * U := by
      refine hcs'.trans ((mul_le_mul hp3b hn1sq (Real.sqrt_nonneg _) (by positivity)).trans ?_)
      have h9 := mul_le_mul_of_nonneg_left hvn
        (show 0 ≤ (5 * R ^ 2 * h * bb) * ((5 * R ^ 2 * h) * (28 * R * fF * h ^ 2)) by positivity)
      refine le_of_eq_of_le (by ring) (h9.trans_eq (by ring))
    refine h8.trans ?_
    rw [hsumform, hLm, div_eq_mul_inv]
    have h9 : CB * (γ (multiIndexAbs t.2) ^ 2)⁻¹ ≤ CB := mul_le_of_le_one_right hCB.le hγ2
    exact mul_le_mul (mul_le_mul_of_nonneg_right h9 (inv_nonneg.2 hM0.le)) hfin hS0
      (mul_nonneg hCB.le (inv_nonneg.2 hM0.le))
  have h8 := sum_norm_sum_le_sq (splitIdx k) (splitWt γ k) (fun _ => √Lm) hcf0 (fun _ _ => Real.sqrt_pos.2 hLm0) Tm hTmL
  have h9 : (∑ t ∈ splitIdx k, splitWt γ k t * √Lm) ^ 2 ≤ Kq ^ 2 * Lm := by
    rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt hLm0.le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg hcf0) htot 2) hLm0.le
  refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (h8.trans h9)
  rw [inner_colT hW0, hpairT, Complex.neg_re, neg_sq]
  have h10 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (∑ t ∈ splitIdx k, (splitWt γ k t : ℂ) * Tm t ι)) 2
  rwa [sq_abs] at h10

end QD.Column
