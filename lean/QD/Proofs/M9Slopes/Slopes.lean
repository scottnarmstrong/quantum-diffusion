module

public import QD.Proofs.M9Slopes.Extend
public import QD.Lib.BoxMeans
public import QD.Lib.DirichletForms

/-!
# The slopes `uᵢ` (§14.10, (14.22))

Over sets `Qᵢ` of overlap at most `m` in a window of side `3n`: `∑ᵢ |Qᵢ| |uᵢ|² ≤ 128 m ‖∇w‖²`, and, for boxes with sides at most
`N`, `∑ᵢ ‖∇w - uᵢ‖²_{Qᵢ} ≤ 192 m N² ‖Lw‖²`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Slopes

open QD.Lib.AltSlopes

open Finset

variable {a₀ : Fin 3 → ℤ} {n : ℕ} (w : cube a₀ n → ℝ)

/-- The even extension of a function on the cube. -/
noncomputable def evenExt (y : Fin 3 → ℤ) : ℝ :=
  M7.extendZero w (fold a₀ n y)

lemma evenExt_rep [NeZero n] (y : Fin 3 → ℤ) : evenExt w (rep a₀ n (proj a₀ n y)) = evenExt w y := by
  unfold evenExt
  rw [fold_rep_proj]

lemma evenExt_of_mem {x : Fin 3 → ℤ} (hx : x ∈ cube a₀ n) : evenExt w x = w ⟨x, hx⟩ := by
  rw [evenExt, fold_id a₀ n x hx, extendZero_mem]

/-- The gradient on the internal edges, as a function on `ℤ³`. -/
noncomputable def intGrad (j : Fin 3) (x : Fin 3 → ℤ) : ℝ :=
  if h : x ∈ cube a₀ n then edgeGrad w ⟨x, h⟩ j else 0

lemma intGrad_sq_back (j : Fin 3) :
    ∑ x : cube a₀ n, intGrad w j (x.1 - coordVec j) ^ 2 ≤ ∑ x : cube a₀ n, edgeGrad w x j ^ 2 := by
  have h : ∀ x : cube a₀ n, intGrad w j (x.1 - coordVec j) ^ 2 =
      ∑ u : cube a₀ n, if u.1 = x.1 - coordVec j then intGrad w j u.1 ^ 2 else 0 := by
    intro x
    rw [sum_ite_site (x.1 - coordVec j) (fun z => intGrad w j z ^ 2)]
    split_ifs with hm
    · rfl
    · rw [intGrad, dite_eq_right hm]
      ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  have e : ∀ x : cube a₀ n, (if u.1 = x.1 - coordVec j then intGrad w j u.1 ^ 2 else 0) =
      if x.1 = u.1 + coordVec j then intGrad w j u.1 ^ 2 else 0 := fun x => by
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [eq_sub_iff_add_eq, eq_comm]
  simp_rw [e]
  rw [sum_ite_site (u.1 + coordVec j) (fun _ => intGrad w j u.1 ^ 2), intGrad, dite_eq_left u.2]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma evenExt_grad_sq_le [NeZero n] (y : Fin 3 → ℤ) (j : Fin 3) :
    (evenExt w (y + coordVec j) - evenExt w y) ^ 2 ≤
      intGrad w j (fold a₀ n y) ^ 2 + intGrad w j (fold a₀ n y - coordVec j) ^ 2 := by
  set x := fold a₀ n y with hx
  have hmem : x ∈ cube a₀ n := fold_mem a₀ n y
  have h := fold_nbr a₀ n y j (fun v => if v = fold a₀ n (y + coordVec j) then 1 else 0)
  rw [← hx, ite_eq_left rfl] at h
  have hor : fold a₀ n (y + coordVec j) = (if x + coordVec j ∈ cube a₀ n then x + coordVec j else x) ∨
      fold a₀ n (y + coordVec j) = (if x - coordVec j ∈ cube a₀ n then x - coordVec j else x) := by
    by_contra hc
    push Not at hc
    rw [ite_eq_right (Ne.symm hc.1), ite_eq_right (Ne.symm hc.2)] at h
    split_ifs at h <;> norm_num at h
  have h0 : evenExt w y = M7.extendZero w x := rfl
  have h1 : evenExt w (y + coordVec j) = M7.extendZero w (fold a₀ n (y + coordVec j)) := rfl
  have zero : (M7.extendZero w x - M7.extendZero w x) ^ 2 ≤
      intGrad w j x ^ 2 + intGrad w j (x - coordVec j) ^ 2 := by
    rw [sub_self, zero_pow two_ne_zero]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [h0, h1]
  rcases hor with h2 | h2 <;> rw [h2] <;> split_ifs with hm
  · have e : intGrad w j x = M7.extendZero w (x + coordVec j) - M7.extendZero w x := by
      rw [intGrad, dite_eq_left hmem, edgeGrad, ite_eq_left hm, extendZero_mem w hmem]
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact zero
  · have e : intGrad w j (x - coordVec j) = M7.extendZero w x - M7.extendZero w (x - coordVec j) := by
      rw [intGrad, dite_eq_left hm, edgeGrad]
      dsimp only
      rw [sub_add_cancel, ite_eq_left hmem, extendZero_mem w hm]
    rw [e, sub_sq_comm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact zero

lemma sum_torus_fold [NeZero n] (H : (Fin 3 → ℤ) → ℝ) (hH : ∀ x, 0 ≤ H x) :
    ∑ z : Torus n, H (fold a₀ n (rep a₀ n z)) ≤ 8 * ∑ x : cube a₀ n, H x.1 := by
  have h := sum_comp_le (univ : Finset (Torus n))
    (fun z => (⟨fold a₀ n (rep a₀ n z), fold_mem a₀ n _⟩ : cube a₀ n)) (fun x => H x.1) (fun x => hH _) 8
    (fun x => by
      refine le_trans (le_of_eq (congrArg card (filter_congr fun z _ => ?_))) (card_fold_fibre a₀ n x.1)
      rw [Subtype.ext_iff])
  exact_mod_cast h

/-- The gradient of the even extension over a window. -/
lemma evenExt_grad_sum [NeZero n] (U : Finset (Fin 3 → ℤ))
    (hU : U ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) :
    ∑ y ∈ U, ∑ j, (evenExt w (y + coordVec j) - evenExt w y) ^ 2 ≤ 128 * gradSq w := by
  set F : Torus n → ℝ := fun z => ∑ j, (evenExt w (rep a₀ n (z + tvec n j)) - evenExt w (rep a₀ n z)) ^ 2 with hF
  have hFp : ∀ y, ∑ j, (evenExt w (y + coordVec j) - evenExt w y) ^ 2 = F (proj a₀ n y) := fun y => by
    refine sum_congr rfl fun j _ => ?_
    rw [← proj_add, evenExt_rep, evenExt_rep]
  have h1 := sum_comp_le U (proj a₀ n) F (fun z => sum_nonneg fun _ _ => sq_nonneg _) 8
    (card_proj_fibre a₀ n U hU)
  set H : (Fin 3 → ℤ) → ℝ := fun x => ∑ j, (intGrad w j x ^ 2 + intGrad w j (x - coordVec j) ^ 2) with hH
  have h2 : ∑ z, F z ≤ ∑ z : Torus n, H (fold a₀ n (rep a₀ n z)) := by
    refine sum_le_sum fun z _ => sum_le_sum fun j _ => ?_
    set y := rep a₀ n z
    have hz : proj a₀ n y = z := by
      funext i
      simp only [y, proj, rep, add_sub_cancel_left]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have e : evenExt w (rep a₀ n (z + tvec n j)) = evenExt w (y + coordVec j) := by
      rw [← hz, ← proj_add, evenExt_rep]
    rw [e]
    exact evenExt_grad_sq_le w y j
  have h3 := sum_torus_fold (a₀ := a₀) (n := n) H
    (fun x => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h4 : ∑ x : cube a₀ n, H x.1 ≤ 2 * gradSq w := by
    unfold gradSq
    rw [sum_comm (f := fun x j => edgeGrad w x j ^ 2), hH]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_add_distrib, two_mul]
    refine add_le_add (le_of_eq (sum_congr rfl fun x _ => ?_)) (intGrad_sq_back w j)
    rw [intGrad, dite_eq_left x.2]
  simp_rw [hFp]
  push_cast at h1
  linarith

lemma proj_rep [NeZero n] (z : Torus n) : proj a₀ n (rep a₀ n z) = z := by
  funext i
  simp only [proj, rep, add_sub_cancel_left]
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The Laplacian of the even extension is the Neumann Laplacian at the folded site. -/
lemma torus_lap [NeZero n] (z : Torus n) :
    ∑ j, (evenExt w (rep a₀ n (z + tvec n j)) + evenExt w (rep a₀ n (z - tvec n j)) -
        2 * evenExt w (rep a₀ n z)) =
      -(neumannLaplacian (cube a₀ n) *ᵥ w) ⟨fold a₀ n (rep a₀ n z), fold_mem a₀ n _⟩ := by
  set y := rep a₀ n z with hy
  have hz : proj a₀ n y = z := proj_rep z
  set x := fold a₀ n y with hx
  have hmem : x ∈ cube a₀ n := fold_mem a₀ n y
  have hp : ∀ j, evenExt w (rep a₀ n (z + tvec n j)) = evenExt w (y + coordVec j) := fun j => by
    rw [← hz, ← proj_add, evenExt_rep]
  have hm : ∀ j, evenExt w (rep a₀ n (z - tvec n j)) = evenExt w (y - coordVec j) := fun j => by
    have h := proj_add a₀ n (y - coordVec j) j
    rw [sub_add_cancel] at h
    rw [← hz, h, add_sub_cancel_right, evenExt_rep]
  have h0 : evenExt w y = M7.extendZero w x := rfl
  have hL : (neumannLaplacian (cube a₀ n) *ᵥ w) ⟨x, hmem⟩ =
      ∑ y' : cube a₀ n, if IsNNBond x y'.1 then M7.extendZero w x - M7.extendZero w y'.1 else 0 := by
    rw [neumann_mulVec]
    refine sum_congr rfl fun y' _ => ?_
    rw [extendZero_val, extendZero_mem w hmem]
  rw [hL, sum_nn (Λ := cube a₀ n) x (fun v => M7.extendZero w x - M7.extendZero w v), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := fold_nbr a₀ n y j (M7.extendZero w)
  rw [← hx] at h
  have h' : evenExt w (y + coordVec j) + evenExt w (y - coordVec j) =
      M7.extendZero w (fold a₀ n (y + coordVec j)) + M7.extendZero w (fold a₀ n (y - coordVec j)) := rfl
  rw [hp, hm, h0, h', h]
  split_ifs <;> ring

/-- The second differences of the even extension over a window. -/
lemma evenExt_second_sum [NeZero n] (U : Finset (Fin 3 → ℤ))
    (hU : U ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) :
    ∑ y ∈ U, ∑ j, ∑ k, (evenExt w (y + coordVec k + coordVec j) - evenExt w (y + coordVec k) -
        (evenExt w (y + coordVec j) - evenExt w y)) ^ 2 ≤
      64 * ((neumannLaplacian (cube a₀ n) *ᵥ w) ⬝ᵥ (neumannLaplacian (cube a₀ n) *ᵥ w)) := by
  set V : Torus n → ℝ := fun z => evenExt w (rep a₀ n z) with hV
  have hVp : ∀ y, evenExt w y = V (proj a₀ n y) := fun y => (evenExt_rep w y).symm
  set F : Torus n → ℝ := fun z => ∑ j, ∑ k,
    (V (z + tvec n k + tvec n j) - V (z + tvec n k) - (V (z + tvec n j) - V z)) ^ 2 with hF
  have h1 := sum_comp_le U (proj a₀ n) F (fun z => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) 8
    (card_proj_fibre a₀ n U hU)
  have h2 : ∑ z, F z = ∑ z : Torus n, (∑ j, (V (z + tvec n j) + V (z - tvec n j) - 2 * V z)) ^ 2 := by
    have e : ∑ z, F z = ∑ j, ∑ k, ∑ z, (V (z + tvec n k) + V (z - tvec n k) - 2 * V z) *
        (V (z + tvec n j) + V (z - tvec n j) - 2 * V z) := by
      simp only [hF]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_second_diff V _ _
    rw [e]
    simp_rw [sq, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => mul_comm _ _
  set L := neumannLaplacian (cube a₀ n) *ᵥ w with hL
  have h3 := sum_torus_fold (a₀ := a₀) (n := n) (fun x => (M7.extendZero L x) ^ 2) (fun _ => sq_nonneg _)
  have h4 : ∑ z : Torus n, (∑ j, (V (z + tvec n j) + V (z - tvec n j) - 2 * V z)) ^ 2 =
      ∑ z : Torus n, (M7.extendZero L (fold a₀ n (rep a₀ n z))) ^ 2 := by
    refine sum_congr rfl fun z _ => ?_
    rw [extendZero_mem L (fold_mem a₀ n _), torus_lap w z, neg_sq]
  have h5 : ∑ x : cube a₀ n, (M7.extendZero L x.1) ^ 2 = L ⬝ᵥ L :=
    sum_congr rfl fun x _ => by rw [extendZero_val, sq]
  have h6 : ∀ y, ∑ j, ∑ k, (evenExt w (y + coordVec k + coordVec j) - evenExt w (y + coordVec k) -
      (evenExt w (y + coordVec j) - evenExt w y)) ^ 2 = F (proj a₀ n y) := fun y => by
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hVp, proj_add]
  simp_rw [h6]
  push_cast at h1
  rw [h2, h4] at h1
  rw [h5] at h3
  linarith

/-! ### The estimates (14.22) -/

section Family

variable {ι : Type*} [Fintype ι] (Q : ι → Finset (Fin 3 → ℤ)) (m : ℕ)

lemma sum_family_le (hm : HasOverlapAtMost m Q) (g : (Fin 3 → ℤ) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ i, ∑ y ∈ Q i, g y ≤ m * ∑ y ∈ univ.biUnion Q, g y :=
  Lib.DirichletForms.sum_overlap (fun i => subset_biUnion_of_mem Q (mem_univ i)) hm g hg

lemma slope_sum_le [NeZero n] (hm : HasOverlapAtMost m Q)
    (hQ : ∀ i, Q i ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) :
    ∑ i, ∑ _y ∈ Q i, ∑ j, evenGradMean a₀ n w (Q i) j ^ 2 ≤ m * (128 * gradSq w) := by
  have h1 : ∀ i, ∑ _y ∈ Q i, ∑ j, evenGradMean a₀ n w (Q i) j ^ 2 ≤
      ∑ y ∈ Q i, ∑ j, (evenExt w (y + coordVec j) - evenExt w y) ^ 2 := by
    intro i
    rw [sum_comm, sum_comm (s := Q i)]
    refine sum_le_sum fun j _ => ?_
    have e : evenGradMean a₀ n w (Q i) j =
        ((Q i).card : ℝ)⁻¹ * ∑ y ∈ Q i, (evenExt w (y + coordVec j) - evenExt w y) := by
      rw [evenGradMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rfl
    rw [sum_const, nsmul_eq_mul, e]
    rcases (Q i).eq_empty_or_nonempty with h | h
    · simp [h]
    have hc : (0 : ℝ) < (Q i).card := by exact_mod_cast h.card_pos
    have := sq_sum_le_card_mul_sum_sq (s := Q i) (f := fun y => evenExt w (y + coordVec j) - evenExt w y)
    rw [mul_pow, inv_pow, ← mul_assoc, sq ((Q i).card : ℝ), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul, inv_mul_le_iff₀ hc]
    exact this
  refine (sum_le_sum fun i _ => h1 i).trans ((sum_family_le Q m hm _ fun y =>
    sum_nonneg fun _ _ => sq_nonneg _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  exact evenExt_grad_sum w _ (biUnion_subset.2 fun i _ => hQ i)

lemma slope_osc_le [NeZero n] (hm : HasOverlapAtMost m Q)
    (hQ : ∀ i, Q i ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) (N : ℝ)
    (hbox : ∀ i, Q i = ∅ ∨ ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Q i = box lo hi ∧ ∀ k, (boxSide lo hi k : ℝ) ≤ N) :
    ∑ i, ∑ y ∈ Q i, ∑ j, (evenExt w (y + coordVec j) - evenExt w y - evenGradMean a₀ n w (Q i) j) ^ 2 ≤
      3 * N ^ 2 * (m * (64 * ((neumannLaplacian (cube a₀ n) *ᵥ w) ⬝ᵥ (neumannLaplacian (cube a₀ n) *ᵥ w)))) := by
  set g : (Fin 3 → ℤ) → ℝ := fun y => ∑ j, ∑ k, (evenExt w (y + coordVec k + coordVec j) -
    evenExt w (y + coordVec k) - (evenExt w (y + coordVec j) - evenExt w y)) ^ 2 with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i, ∑ y ∈ Q i, ∑ j, (evenExt w (y + coordVec j) - evenExt w y - evenGradMean a₀ n w (Q i) j) ^ 2 ≤
      3 * N ^ 2 * ∑ y ∈ Q i, g y := by
    intro i
    rcases hbox i with h | ⟨lo, hi, hle, hQi, hN⟩
    · simp [h]
    rw [hg, sum_comm, sum_comm (s := Q i) (t := univ) (f := fun y j => ∑ k, _), mul_sum]
    refine sum_le_sum fun j _ => ?_
    have e : evenGradMean a₀ n w (Q i) j =
        (∑ y ∈ Q i, (evenExt w (y + coordVec j) - evenExt w y)) / (Q i).card := by
      rw [evenGradMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, inv_mul_eq_div]
      rfl
    rw [e, hQi]
    refine (box_poincare_real (fun y => evenExt w (y + coordVec j) - evenExt w y) lo hi hle N hN).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sum_comm]
    refine sum_le_sum fun y _ => sum_le_sum fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_family_le Q m hm g hg0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact evenExt_second_sum w _ (biUnion_subset.2 fun i _ => hQ i)

end Family

end QD.M9Slopes
