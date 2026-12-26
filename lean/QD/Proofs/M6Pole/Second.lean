module

public import QD.Proofs.M6Pole.Deriv
public import QD.Proofs.M6Pole.Scalar

/-!
# Lemma 10.10, Step 1: the bracket and the second-order term of the level (proof of Lemma 10.10)

At a block `Q` with level `λ = F Q ≥ a = C_op/16`, for noise directions `V_ι` with
`‖∑_ι L_ι²‖ ≤ v₁` and `∑_ι |(L̂_ι)_jk|² ≤ e` (`L_ι = dilation V_ι`, the bilinear tests on the eigenvectors, `e = v₂/M`), and with
the moment `∑_j μ_j¹⁶ ≤ 2M m⁸` of the eigenvalues of `dilation Q`:

* `level_bracket`: `∑_ι (DF(Q)V_ι)² ≤ e` ("convexity gives the bracket bound");
* `level_second_le`: `½ ∑_ι D²F(Q)[V_ι, V_ι] ≤ (3/2)((2/a)(2v₁ + 2e) + 4e · 2M m⁴(2/a)⁸/a)` ((10.39) and the count of
  the eigenvalues above `a/2`; the last term of (10.38)).
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- `∑_k |Y_jk|² = (Y Y^*)_jj`. -/
lemma sum_norm_sq_entry {n : Type*} [Fintype n] (Y : Matrix n n ℂ) (j : n) :
    ((∑ k, ‖Y j k‖ ^ 2 : ℝ) : ℂ) = (Y * Yᴴ) j j := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma hat_mul_hat {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU' : U * Uᴴ = 1)
    {L : Matrix n n ℂ} (hL : L.IsHermitian) : hat U L * (hat U L)ᴴ = hat U (L * L) := by
  have h := (hat_isHermitian U hL).eq
  rw [h]
  unfold hat
  calc Uᴴ * L * U * (Uᴴ * L * U) = Uᴴ * L * (U * Uᴴ) * L * U := by noncomm_ring
    _ = Uᴴ * (L * L) * U := by rw [hU', Matrix.mul_one, Matrix.mul_assoc Uᴴ L L]

lemma hat_sum {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (U : Matrix n n ℂ) (X : κ → Matrix n n ℂ) :
    hat U (∑ i, X i) = ∑ i, hat U (X i) := by
  unfold hat
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  have h0 := norm_nonneg (u - v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

variable (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B))
include hM hF

/-- **The bracket of the level**: `∑_ι (DF(Q)V_ι)² ≤ e`. -/
theorem level_bracket (hFd : Differentiable ℝ F) (Q : Matrix (Fin M) (Fin M) ℂ) {κ : Type*} [Fintype κ]
    (V : κ → Matrix (Fin M) (Fin M) ℂ) {e : ℝ}
    (h2 : ∀ j k, ∑ i, ‖hat (bU Q) (dilation (V i)) j k‖ ^ 2 ≤ e) :
    ∑ i, fderiv ℝ F Q (V i) ^ 2 ≤ e := by
  have : Nonempty (Fin M ⊕ Fin M) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine sum_sq_le_of_weighted (wt_pos hF Q) (fun i => level_first hM hF hFd Q (V i)) fun j => ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h2 j j)
  rw [sq_le_sq, abs_norm]
  exact Complex.abs_re_le_norm _

omit hM hF in
lemma norm_sq_smul_one_apply_le (c : ℝ) (j k : Fin M ⊕ Fin M) :
    ‖((c : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)) j k‖ ^ 2 ≤ c ^ 2 := by
  rw [Matrix.smul_apply, Matrix.one_apply]
  split_ifs
  · rw [smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [smul_zero, norm_zero, sq, mul_zero]
    exact sq_nonneg c

omit hM hF in
lemma sum_norm_sq_smul_one_apply (c : ℝ) (j : Fin M ⊕ Fin M) :
    ∑ k, ‖((c : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)) j k‖ ^ 2 = c ^ 2 := by
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hk),
    smul_zero, norm_zero, sq, mul_zero]) (fun h => absurd (Finset.mem_univ j) h)]
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The second-order term of the level** ((10.39) and the count of the large eigenvalues). -/
theorem level_second_le (hFs : ContDiff ℝ 2 F) (Q : Matrix (Fin M) (Fin M) ℂ) {κ : Type*} [Fintype κ]
    (V : κ → Matrix (Fin M) (Fin M) ℂ) {v₁ e m : ℝ}
    (h1 : ‖∑ i, dilation (V i) * dilation (V i)‖ ≤ v₁)
    (h2 : ∀ j k, ∑ i, ‖hat (bU Q) (dilation (V i)) j k‖ ^ 2 ≤ e)
    (hCop : 16 < Cop) (ha : Cop / 16 ≤ F Q)
    (hmom : ∑ j, (dilation_isHermitian Q).eigenvalues j ^ 16 ≤ 2 * M * m ^ 8) :
    (1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) Q (V i) (V i) ≤
      (3 / 2) * ((2 / (Cop / 16)) * (2 * v₁ + 2 * e) +
        4 * e * (2 * M * m ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) := by
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have : Nonempty (Fin M ⊕ Fin M) := ⟨Sum.inl ⟨0, by omega⟩⟩
  set a := Cop / 16 with ha_def
  have ha0 : 0 < a := by rw [ha_def]; linarith
  set U := bU Q with hUdef
  set w := wt F Q with hwdef
  set μ := (dilation_isHermitian Q).eigenvalues with hμdef
  have hU : Uᴴ * U = 1 := evU_star_mul _
  have hU' : U * Uᴴ = 1 := evU_mul_star _
  have hw : ∀ j, 0 < w j := wt_pos hF Q
  set ξ : κ → ℝ := fun i => fderiv ℝ F Q (V i) with hξdef
  set A : κ → Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := fun i =>
    ((ξ i : ℝ) : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation (V i) with hAdef
  have hAH : ∀ i, (A i).IsHermitian := fun i => isHermitian_real_smul_one_sub _ (dilation_isHermitian _)
  set c : Fin M ⊕ Fin M → Fin M ⊕ Fin M → ℝ := fun j k => ∑ i, ‖hat U (A i) j k‖ ^ 2 with hcdef
  have he : 0 ≤ e := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) (h2 (Classical.arbitrary _)
    (Classical.arbitrary _))
  have hξ : ∑ i, ξ i ^ 2 ≤ e := level_bracket hM hF hFd Q V h2
  have hc0 : ∀ j k, 0 ≤ c j k := fun j k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsym : ∀ j k, c j k = c k j := fun j k => Finset.sum_congr rfl fun i _ => by
    rw [← ((hat_isHermitian U (hAH i)).apply k j), norm_star]
  have hAe : ∀ i j k, hat U (A i) j k = ((ξ i : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)) j k -
      hat U (dilation (V i)) j k := fun i j k => by
    simp only [hAdef]
    rw [hat_smul_one_sub U hU, Matrix.sub_apply]
  -- the entry bound
  have hce : ∀ j k, c j k ≤ 4 * e := by
    intro j k
    calc c j k ≤ ∑ i, (2 * ξ i ^ 2 + 2 * ‖hat U (dilation (V i)) j k‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hAe]
          refine (norm_sub_sq_le _ _).trans ?_
          linarith [norm_sq_smul_one_apply_le (ξ i) j k]
      _ = 2 * ∑ i, ξ i ^ 2 + 2 * ∑ i, ‖hat U (dilation (V i)) j k‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * e := by linarith [h2 j k]
  -- the row bound
  have hrow : ∀ j, ∑ k, c j k ≤ 2 * v₁ + 2 * e := by
    intro j
    have hL : ∑ i, ∑ k, ‖hat U (dilation (V i)) j k‖ ^ 2 ≤ v₁ := by
      have e1 : ((∑ i, ∑ k, ‖hat U (dilation (V i)) j k‖ ^ 2 : ℝ) : ℂ) =
          hat U (∑ i, dilation (V i) * dilation (V i)) j j := by
        rw [hat_sum, Matrix.sum_apply]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hat_mul_hat hU' (dilation_isHermitian _), ← sum_norm_sq_entry]
        push_cast
        rfl
      have e2 := (Walk.norm_entry_le_norm _ j j).trans (norm_hat_le hU hU' (∑ i, dilation (V i) * dilation (V i)))
      rw [← e1, Complex.norm_real, Real.norm_eq_abs] at e2
      exact (le_abs_self _).trans (e2.trans h1)
    calc ∑ k, c j k = ∑ i, ∑ k, ‖hat U (A i) j k‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ i, ∑ k, (2 * ‖((ξ i : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)) j k‖ ^ 2 +
          2 * ‖hat U (dilation (V i)) j k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by rw [hAe]; exact norm_sub_sq_le _ _
      _ = 2 * ∑ i, ξ i ^ 2 + 2 * ∑ i, ∑ k, ‖hat U (dilation (V i)) j k‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_norm_sq_smul_one_apply]
      _ ≤ 2 * v₁ + 2 * e := by linarith
  -- the weights
  have hlow : ∀ k, μ k ≤ a / 2 → w k ≤ 2 / a := by
    intro k hk
    have h0 : a / 2 ≤ F Q - μ k := by linarith
    have h0' : 0 < a / 2 := by positivity
    calc w k = (F Q - μ k)⁻¹ := rfl
      _ ≤ (a / 2)⁻¹ := inv_anti₀ h0' h0
      _ = 2 / a := by rw [inv_div]
  have hsq : ∑ k, w k ^ 2 = 2 * M / a ^ 2 := by
    rw [hwdef, level_sum_sq hM hF Q, ha_def]
    ring
  set X : ℝ := 2 * M * m ^ 4 * (2 / a) ^ 8 / a with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hcard := card_large_le μ (show 0 < a / 2 by positivity)
  have hlarge : ∑ k ∈ Finset.univ.filter (fun k => a / 2 < μ k), w k ≤ X := by
    refine sum_large_le (fun k => (hw k).le) (a / 2) hX0 ?_
    set N : ℝ := ((Finset.univ.filter fun k => a / 2 < μ k).card : ℝ)
    have hN : N ≤ 2 * M * m ^ 8 * (2 / a) ^ 16 := by
      have h' : N * (a / 2) ^ 16 ≤ 2 * M * m ^ 8 := hcard.trans hmom
      have e' : N = N * (a / 2) ^ 16 * (2 / a) ^ 16 := by
        field_simp
      rw [e']
      exact mul_le_mul_of_nonneg_right h' (by positivity)
    rw [hsq]
    calc N * (2 * M / a ^ 2) ≤ 2 * M * m ^ 8 * (2 / a) ^ 16 * (2 * M / a ^ 2) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = X ^ 2 := by rw [hXdef]; ring
  -- the row of `c` against the weights
  set β : ℝ := 2 / a * (2 * v₁ + 2 * e) + 4 * e * X with hβdef
  have hβ : ∀ j, ∑ k, w k * c j k ≤ β := by
    intro j
    refine (row_le (fun k => (hw k).le) (hc0 j) (by positivity) hlow (hce j) (hrow j)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlarge (by linarith))
  have hS : 0 < ∑ j, w j ^ 3 := Finset.sum_pos (fun j _ => pow_pos (hw j) 3) Finset.univ_nonempty
  have hsec := second_le (fun j => (hw j).le) hc0 hsym
  have hsum : (∑ i, fderiv ℝ (fderiv ℝ F) Q (V i) (V i)) * ∑ j, w j ^ 3 =
      ∑ j, ∑ k, (2 * w j ^ 3 * w k + w j ^ 2 * w k ^ 2) * c j k := by
    have hl : ∀ i, fderiv ℝ (fderiv ℝ F) Q (V i) (V i) * ∑ j, w j ^ 3 =
        ∑ j, ∑ k, (2 * w j ^ 3 * w k + w j ^ 2 * w k ^ 2) * ‖hat U (A i) j k‖ ^ 2 :=
      fun i => level_second hM hF hFs Q (V i)
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => hl i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hcdef, Finset.mul_sum]
  have hmain : (∑ i, fderiv ℝ (fderiv ℝ F) Q (V i) (V i)) * ∑ j, w j ^ 3 ≤ (3 * β) * ∑ j, w j ^ 3 := by
    rw [hsum]
    refine hsec.trans ?_
    calc 3 * ∑ j, w j ^ 3 * ∑ k, w k * c j k ≤ 3 * ∑ j, w j ^ 3 * β :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hβ j) (pow_nonneg (hw j).le 3)) (by norm_num)
      _ = 3 * β * ∑ j, w j ^ 3 := by rw [← Finset.sum_mul]; ring
  have := le_of_mul_le_mul_right hmain hS
  linarith

end QD.M6Pole
