module

public import QD.Lib.SlopeMultipliers
public import QD.Proofs.M9Slopes.Slopes

/-!
# The gradient estimate (proof of Lemma 14.15, the first sum of the first line of (14.24))
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Slopes

open QD.Lib.AltSlopes

open Finset

variable {ι : Type*} [Fintype ι] {a₀ : Fin 3 → ℤ} {n : ℕ} {A C Φ L : ℝ}
  {ψ : ι → (Fin 3 → ℤ) → ℝ} {cen : ι → Fin 3 → ℝ} {φ : ℝ → ℝ}

lemma sum_shift_sq_le {Λ : Finset (Fin 3 → ℤ)} (g : Λ → ℝ) (a : Fin 3 → ℤ) :
    ∑ x : Λ, M7.extendZero g (x.1 + a) ^ 2 ≤ ∑ x, g x ^ 2 := by
  have h : ∀ x : Λ, M7.extendZero g (x.1 + a) ^ 2 =
      ∑ y : Λ, if y.1 = x.1 + a then M7.extendZero g y.1 ^ 2 else 0 := by
    intro x
    rw [sum_ite_site (x.1 + a) (fun z => M7.extendZero g z ^ 2)]
    split_ifs with hm
    · rfl
    · unfold M7.extendZero
      rw [dite_eq_right hm, zero_pow two_ne_zero]
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have e : ∀ x : Λ, (if y.1 = x.1 + a then M7.extendZero g y.1 ^ 2 else 0) =
      if x.1 = y.1 - a then M7.extendZero g y.1 ^ 2 else 0 := fun x => by
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [eq_sub_iff_add_eq, eq_comm]
  simp_rw [e]
  rw [sum_ite_site (y.1 - a) (fun _ => M7.extendZero g y.1 ^ 2), extendZero_val]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma sum_sites_le {Λ Q : Finset (Fin 3 → ℤ)} (F : (Fin 3 → ℤ) → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ x : Λ, (if x.1 ∈ Q then F x.1 else 0) ≤ ∑ y ∈ Q, F y := by
  rw [sum_coe_sort Λ (fun y => if y ∈ Q then F y else 0), sum_ite_mem]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun y _ _ => hF y

/-- The first order majorant of the error in `∇bᵢ - tᵢ∇w₁` at a site of `Q'ᵢ`. -/
noncomputable def slopeErr (a₀ : Fin 3 → ℤ) (n : ℕ) (w₁ : cube a₀ n → ℝ) (v : Fin 3 → ℝ) (δ : ℝ) (y : Fin 3 → ℤ)
    (j : Fin 3) : ℝ :=
  2 * (evenExt w₁ (y + coordVec j) - evenExt w₁ y - v j) ^ 2 + 2 * δ ^ 2 * ∑ k, v k ^ 2

lemma slopeErr_nonneg (w₁ : cube a₀ n → ℝ) (v : Fin 3 → ℝ) (δ : ℝ) (y : Fin 3 → ℤ) (j : Fin 3) :
    0 ≤ slopeErr a₀ n w₁ v δ y j :=
  add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))

/-- One edge of `∇w̃ - t∇(w₁ + w₂)`. -/
lemma edge_le (t b : (Fin 3 → ℤ) → ℝ) (w₁ w₂ : cube a₀ n → ℝ) (Q : Finset (Fin 3 → ℤ)) (v : Fin 3 → ℝ) (δ : ℝ)
    (x : cube a₀ n) (j : Fin 3)
    (hbr : x.1 + coordVec j ∈ cube a₀ n →
      |b (x.1 + coordVec j) - b x.1 - t x.1 * edgeGrad w₁ x j| ≤
        if x.1 ∈ Q then |v j - edgeGrad w₁ x j| + δ * eucNorm v else 0) :
    (edgeGrad (localTrial b t w₂) x j - t x.1 * edgeGrad (w₁ + w₂) x j) ^ 2 ≤
      2 * (if x.1 ∈ Q then slopeErr a₀ n w₁ v δ x.1 j else 0) +
        (t x.1 - t (x.1 + coordVec j)) ^ 2 * (2 * M7.extendZero w₂ (x.1 + coordVec j) ^ 2) := by
  have h0 : (0 : ℝ) ≤ if x.1 ∈ Q then slopeErr a₀ n w₁ v δ x.1 j else 0 := by
    split_ifs
    · exact slopeErr_nonneg _ _ _ _ _
    · exact le_rfl
  by_cases hy : x.1 + coordVec j ∈ cube a₀ n
  swap
  · have e : edgeGrad (localTrial b t w₂) x j - t x.1 * edgeGrad (w₁ + w₂) x j = 0 := by
      unfold edgeGrad
      rw [ite_eq_right hy, ite_eq_right hy, mul_zero, sub_zero]
    rw [e, zero_pow two_ne_zero]
    exact add_nonneg (mul_nonneg zero_le_two h0) (mul_nonneg (sq_nonneg _) (by positivity))
  have h1 := hbr hy
  set br := b (x.1 + coordVec j) - b x.1 - t x.1 * edgeGrad w₁ x j with hbrdef
  have e : edgeGrad (localTrial b t w₂) x j - t x.1 * edgeGrad (w₁ + w₂) x j =
      br + (t (x.1 + coordVec j) - t x.1) * M7.extendZero w₂ (x.1 + coordVec j) := by
    have e1 : edgeGrad (localTrial b t w₂) x j =
        b (x.1 + coordVec j) + t (x.1 + coordVec j) * M7.extendZero w₂ (x.1 + coordVec j) -
          (b x.1 + t x.1 * w₂ x) := by
      rw [edgeGrad, ite_eq_left hy, extendZero_mem _ hy, extendZero_mem w₂ hy]
      rfl
    have e2 : edgeGrad w₂ x j = M7.extendZero w₂ (x.1 + coordVec j) - w₂ x := by
      rw [edgeGrad, ite_eq_left hy]
    rw [e1, edgeGrad_add, e2, hbrdef]
    ring
  have hg : edgeGrad w₁ x j = evenExt w₁ (x.1 + coordVec j) - evenExt w₁ x.1 := by
    rw [edgeGrad, ite_eq_left hy, evenExt_of_mem w₁ hy, evenExt_of_mem w₁ x.2, extendZero_mem _ hy]
  have hbrle : br ^ 2 ≤ if x.1 ∈ Q then slopeErr a₀ n w₁ v δ x.1 j else 0 := by
    split_ifs at h1 ⊢ with hm
    · have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, hg] at h2
      unfold slopeErr
      rw [← eucNorm_sq]
      refine h2.trans ?_
      rw [sub_sq_comm (evenExt w₁ (x.1 + coordVec j) - evenExt w₁ x.1),
        ← sq_abs (v j - (evenExt w₁ (x.1 + coordVec j) - evenExt w₁ x.1))]
      nlinarith [sq_nonneg (|v j - (evenExt w₁ (x.1 + coordVec j) - evenExt w₁ x.1)| - δ * eucNorm v)]
    · have : br = 0 := abs_nonpos_iff.1 h1
      rw [this, zero_pow two_ne_zero]
  rw [e]
  have h3 : (br + (t (x.1 + coordVec j) - t x.1) * M7.extendZero w₂ (x.1 + coordVec j)) ^ 2 ≤
      2 * br ^ 2 + (t x.1 - t (x.1 + coordVec j)) ^ 2 * (2 * M7.extendZero w₂ (x.1 + coordVec j) ^ 2) := by
    nlinarith [sq_nonneg (br - (t (x.1 + coordVec j) - t x.1) * M7.extendZero w₂ (x.1 + coordVec j))]
  linarith

/-- The term `(∇tᵢ)w₂`. -/
lemma shift_le (t : ι → (Fin 3 → ℤ) → ℝ) (w₂ : cube a₀ n → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hmult : ∀ x y : cube a₀ n, ∑ i, (t i x.1 - t i y.1) ^ 2 ≤ M * (supDist x.1 y.1 : ℝ) ^ 2) :
    ∑ i, ∑ x : cube a₀ n, ∑ j,
      (t i x.1 - t i (x.1 + coordVec j)) ^ 2 * (2 * M7.extendZero w₂ (x.1 + coordVec j) ^ 2) ≤
        6 * M * ∑ x, w₂ x ^ 2 := by
  have h1 : ∀ x : cube a₀ n, ∀ j, ∑ i,
      (t i x.1 - t i (x.1 + coordVec j)) ^ 2 * (2 * M7.extendZero w₂ (x.1 + coordVec j) ^ 2) ≤
        2 * M * M7.extendZero w₂ (x.1 + coordVec j) ^ 2 := by
    intro x j
    by_cases hy : x.1 + coordVec j ∈ cube a₀ n
    swap
    · have : M7.extendZero w₂ (x.1 + coordVec j) = 0 := by
        unfold M7.extendZero
        rw [dite_eq_right hy]
      simp [this]
    rw [← sum_mul]
    have hd : (supDist x.1 (x.1 + coordVec j) : ℝ) ≤ 1 := by
      have : supDist x.1 (x.1 + coordVec j) ≤ 1 := by
        refine Finset.sup_le fun k _ => ?_
        rw [Pi.add_apply]
        unfold coordVec
        rw [Pi.single_apply]
        split_ifs <;> omega
      exact_mod_cast this
    have h2 := hmult x ⟨_, hy⟩
    have h3 : M * (supDist x.1 (x.1 + coordVec j) : ℝ) ^ 2 ≤ M :=
      mul_le_of_le_one_right hM0 (pow_le_one₀ (Nat.cast_nonneg _) hd)
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h3)
      (mul_nonneg zero_le_two (sq_nonneg (M7.extendZero w₂ (x.1 + coordVec j))))
    linarith
  have h5 : ∑ x : cube a₀ n, ∑ j, 2 * M * M7.extendZero w₂ (x.1 + coordVec j) ^ 2 ≤ 6 * M * ∑ x, w₂ x ^ 2 := by
    rw [sum_comm]
    have h6 : ∀ j : Fin 3, ∑ x : cube a₀ n, 2 * M * M7.extendZero w₂ (x.1 + coordVec j) ^ 2 ≤
        2 * M * ∑ x, w₂ x ^ 2 := fun j => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_shift_sq_le w₂ _) (mul_nonneg zero_le_two hM0)
    refine (sum_le_sum fun j (_ : j ∈ univ) => h6 j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => ?_) h5
  rw [sum_comm]
  exact sum_le_sum fun j _ => h1 x j

/-- The majorant summed over the boxes `Q'ᵢ`, by (14.22). -/
lemma slopeErr_sum_le [NeZero n] (w₁ : cube a₀ n → ℝ) (Q : ι → Finset (Fin 3 → ℤ)) (m : ℕ)
    (hm : HasOverlapAtMost m Q) (hQ : ∀ i, Q i ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) (N δ : ℝ)
    (hbox : ∀ i, Q i = ∅ ∨ ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Q i = box lo hi ∧ ∀ k, (boxSide lo hi k : ℝ) ≤ N) :
    ∑ i, ∑ x : cube a₀ n, ∑ j,
        (if x.1 ∈ Q i then slopeErr a₀ n w₁ (evenGradMean a₀ n w₁ (Q i)) δ x.1 j else 0) ≤
      2 * (3 * N ^ 2 * (m * (64 * ((neumannLaplacian (cube a₀ n) *ᵥ w₁) ⬝ᵥ
        (neumannLaplacian (cube a₀ n) *ᵥ w₁))))) + 6 * δ ^ 2 * (m * (128 * gradSq w₁)) := by
  set v : ι → Fin 3 → ℝ := fun i => evenGradMean a₀ n w₁ (Q i) with hv
  have h1 : ∀ i, ∑ x : cube a₀ n, ∑ j, (if x.1 ∈ Q i then slopeErr a₀ n w₁ (v i) δ x.1 j else 0) ≤
      ∑ y ∈ Q i, ∑ j, slopeErr a₀ n w₁ (v i) δ y j := by
    intro i
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      (sum_sites_le (fun y => ∑ j, slopeErr a₀ n w₁ (v i) δ y j) fun y => sum_nonneg fun _ _ =>
        slopeErr_nonneg _ _ _ _ _)
    split_ifs
    · rfl
    · exact sum_const_zero
  have h2 : ∀ i, ∑ y ∈ Q i, ∑ j, slopeErr a₀ n w₁ (v i) δ y j =
      2 * (∑ y ∈ Q i, ∑ j, (evenExt w₁ (y + coordVec j) - evenExt w₁ y - v i j) ^ 2) +
        6 * δ ^ 2 * ∑ _y ∈ Q i, ∑ k, v i k ^ 2 := by
    intro i
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold slopeErr
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hS1 := slope_sum_le w₁ Q m hm hQ
  have hS2 := slope_osc_le w₁ Q m hm hQ N hbox
  refine (sum_le_sum fun i _ => (h1 i).trans (h2 i).le).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hS2 zero_le_two)
    (mul_le_mul_of_nonneg_left hS1 (by positivity))

variable (hf : IsSquareCutoffFamily (cube a₀ n) A C ψ cen) (hφ1 : ∀ t, |deriv φ t| ≤ 1) (hL : 0 ≤ L)
  (hφL : ∀ s t, |deriv φ s - deriv φ t| ≤ L * |s - t|)
include hf hφ1 hL hφL

/-- The error in `∇bᵢ - tᵢ∇w₁`, with the mean over the box of the active indices. -/
lemma bump_act (hA : 1 ≤ A) (hφd : Differentiable ℝ φ) (hφ : ∀ t, |φ t| ≤ Φ) (i : ι) (w₁ : cube a₀ n → ℝ) (θ : ℝ)
    (x : cube a₀ n) (j : Fin 3) (hy : x.1 + coordVec j ∈ cube a₀ n) (u v : Fin 3 → ℝ)
    (hu : u = evenGradMean a₀ n w₁ (realBox (cen i) (5 * A)))
    (hv : v = evenGradMean a₀ n w₁ (actBox a₀ n ψ cen A i)) :
    |slopeBump φ (ψ i) u θ (x.1 + coordVec j) - slopeBump φ (ψ i) u θ x.1 -
        slopeMultiplier φ (ψ i) u θ x.1 * edgeGrad w₁ x j| ≤
      if x.1 ∈ actBox a₀ n ψ cen A i then |v j - edgeGrad w₁ x j| + (|C| / A * Φ + L) * eucNorm v else 0 := by
  refine (bump_grad hf hφ1 hL hφL hA hφd hφ i u θ (edgeGrad w₁ x j) x.2 hy).trans (le_of_eq ?_)
  split_ifs with hm
  · have hQ : actBox a₀ n ψ cen A i = realBox (cen i) (5 * A) := by
      unfold actBox at hm ⊢
      split_ifs at hm ⊢
      · rfl
      · simp at hm
    rw [hu, hv, hQ]
  · rfl

/-- The multipliers and trial potentials of (14.23) satisfy the hypotheses of the residual estimates. -/
lemma data_slopes [NeZero n] (hA : 1 ≤ A) (hAn : 7 * A ≤ n) (hφd : Differentiable ℝ φ) (hφ : ∀ t, |φ t| ≤ Φ)
    (w₁ w₂ : cube a₀ n → ℝ) (θ : ι → ℝ) (M E : ℝ)
    (hM : M = 2 * ⌊C⌋₊ * (|C| / A + 3 * L) ^ 2)
    (hE : E = 4 * (3 * (11 * A) ^ 2 * (⌊C⌋₊ * (64 * ((neumannLaplacian (cube a₀ n) *ᵥ w₁) ⬝ᵥ
          (neumannLaplacian (cube a₀ n) *ᵥ w₁))))) +
        12 * (|C| / A * Φ + L) ^ 2 * (⌊C⌋₊ * (128 * gradSq w₁)) + 6 * M * ∑ x, w₂ x ^ 2)
    (t : ι → (Fin 3 → ℤ) → ℝ) (wt : ι → cube a₀ n → ℝ)
    (ht : t = fun i => slopeMultiplier φ (ψ i) (evenGradMean a₀ n w₁ (realBox (cen i) (5 * A))) (θ i))
    (hwt : wt = fun i => localTrial (slopeBump φ (ψ i) (evenGradMean a₀ n w₁ (realBox (cen i) (5 * A))) (θ i))
      (t i) w₂) :
    Data t wt (w₁ + w₂) M E := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hmult : ∀ x y : cube a₀ n, ∑ i, (t i x.1 - t i y.1) ^ 2 ≤ M * (supDist x.1 y.1 : ℝ) ^ 2 := by
    intro x y
    rw [hM, ht]
    exact mult_sum hf hφ1 hL hφL hA0 _ θ x y
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨hM0, hmult, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |C| / A * Φ + L := ⟨_, rfl⟩
  have hpt : ∀ i, ∀ x : cube a₀ n, ∀ j,
      (edgeGrad (wt i) x j - t i x.1 * edgeGrad (w₁ + w₂) x j) ^ 2 ≤
        2 * (if x.1 ∈ actBox a₀ n ψ cen A i then
              slopeErr a₀ n w₁ (evenGradMean a₀ n w₁ (actBox a₀ n ψ cen A i)) δ x.1 j else 0) +
          (t i x.1 - t i (x.1 + coordVec j)) ^ 2 * (2 * M7.extendZero w₂ (x.1 + coordVec j) ^ 2) := by
    intro i x j
    rw [hwt]
    refine edge_le (t i) _ w₁ w₂ _ _ δ x j fun hy => ?_
    rw [ht, hδ]
    exact bump_act hf hφ1 hL hφL hA hφd hφ i w₁ (θ i) x j hy _ _ rfl rfl
  have hfirst := slopeErr_sum_le w₁ (actBox a₀ n ψ cen A) ⌊C⌋₊ (actBox_overlap hf) (actBox_window hf hAn)
    (11 * A) δ (actBox_box hf hA)
  have hsecond := shift_le t w₂ hM0 hmult
  refine (sum_le_sum fun i _ => sum_le_sum fun x _ => sum_le_sum fun j _ => hpt i x j).trans ?_
  simp only [sum_add_distrib, ← mul_sum (a := (2 : ℝ))]
  rw [hE, ← hδ]
  linarith only [hfirst, hsecond]

end QD.M9Slopes
