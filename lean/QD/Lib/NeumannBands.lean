module

public import QD.Defs.M9.Tests
public import QD.Lib.Walk
public import QD.Lib.Cplx
public import QD.Lib.DirichletForms
public import Mathlib.Analysis.Matrix.Order

/-!
# Library: Neighbour sums, the Neumann Laplacian and its bands (§14.10)

`⟨v, Lv⟩ = ‖∇v‖²`, `⟨v, (1 - S)v⟩ ≥ c_* ‖∇v‖²`, and the bounds on the low and high bands: `‖∇w₁‖, ‖∇w₂‖ ≤ ‖∇w‖`,
`‖Lw₁‖ ≤ (aq)^{-1}‖∇w‖`, `‖w₂‖ ≤ (a/q)‖∇w‖`.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

namespace QD.Lib.AltSlopes

open Finset

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `‖∇v‖²` on the internal edges. -/
noncomputable def gradSq (v : Λ → ℝ) : ℝ :=
  ∑ x : Λ, ∑ j : Fin 3, edgeGrad v x j ^ 2

lemma gradSq_nonneg (v : Λ → ℝ) : 0 ≤ gradSq v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma extendZero_val (v : Λ → ℝ) (x : Λ) : M7.extendZero v x.1 = v x := by
  unfold M7.extendZero
  rw [dite_eq_left x.2]

lemma extendZero_mem (v : Λ → ℝ) {y : Fin 3 → ℤ} (h : y ∈ Λ) : M7.extendZero v y = v ⟨y, h⟩ := by
  unfold M7.extendZero
  rw [dite_eq_left h]

lemma extendZero_sub (u v : Λ → ℝ) (y : Fin 3 → ℤ) :
    M7.extendZero (u - v) y = M7.extendZero u y - M7.extendZero v y := by
  unfold M7.extendZero
  split_ifs <;> simp

lemma extendZero_add (u v : Λ → ℝ) (y : Fin 3 → ℤ) :
    M7.extendZero (u + v) y = M7.extendZero u y + M7.extendZero v y := by
  unfold M7.extendZero
  split_ifs <;> simp

lemma extendZero_smul (c : ℝ) (v : Λ → ℝ) (y : Fin 3 → ℤ) :
    M7.extendZero (c • v) y = c * M7.extendZero v y := by
  unfold M7.extendZero
  split_ifs <;> simp

lemma edgeGrad_add (u v : Λ → ℝ) (x : Λ) (j : Fin 3) : edgeGrad (u + v) x j = edgeGrad u x j + edgeGrad v x j := by
  unfold edgeGrad
  split_ifs
  · rw [extendZero_add, Pi.add_apply]
    ring
  · ring

lemma edgeGrad_sub_smul (u v : Λ → ℝ) (c : ℝ) (x : Λ) (j : Fin 3) :
    edgeGrad (u - c • v) x j = edgeGrad u x j - c * edgeGrad v x j := by
  unfold edgeGrad
  split_ifs
  · rw [extendZero_sub, extendZero_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ring

lemma gradSq_add_le (u v : Λ → ℝ) : gradSq (u + v) ≤ 2 * gradSq u + 2 * gradSq v := by
  unfold gradSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [edgeGrad_add]
  nlinarith [sq_nonneg (edgeGrad u x j - edgeGrad v x j)]

/-- A sum over the sites of `Λ` that are a given point. -/
lemma sum_ite_site (z : Fin 3 → ℤ) (F : (Fin 3 → ℤ) → ℝ) :
    ∑ y : Λ, (if y.1 = z then F y.1 else 0) = if z ∈ Λ then F z else 0 := by
  rw [sum_coe_sort Λ (fun y => if y = z then F y else 0), sum_ite_eq']

/-- The nearest neighbours of `x` are the six sites `x ± e_j`. -/
lemma ite_nnBond (x w : Fin 3 → ℤ) :
    (if IsNNBond x w then (1 : ℝ) else 0) =
      ∑ j : Fin 3, ((if w = x + coordVec j then (1 : ℝ) else 0) + (if w = x - coordVec j then 1 else 0)) := by
  have e : ∀ j : Fin 3, (w = x + coordVec j ↔ ∀ i, w i = x i + if i = j then 1 else 0) ∧
      (w = x - coordVec j ↔ ∀ i, w i = x i - if i = j then 1 else 0) := fun j => by
    constructor <;> simp [funext_iff, coordVec, Pi.single_apply]
  have f3 : ∀ p : Fin 3 → Prop, (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := fun p =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
  unfold IsNNBond
  simp only [fun j => (e j).1, fun j => (e j).2, Fin.sum_univ_three, f3,
    Fin.reduceEq, ite_true, ite_false, add_zero, sub_zero]
  by_cases h : (x 0 - w 0).natAbs + (x 1 - w 1).natAbs + (x 2 - w 2).natAbs = 1
  · have h' : (x 0 - w 0).natAbs = 1 ∧ w 1 = x 1 ∧ w 2 = x 2 ∨ w 0 = x 0 ∧ (x 1 - w 1).natAbs = 1 ∧ w 2 = x 2 ∨
        w 0 = x 0 ∧ w 1 = x 1 ∧ (x 2 - w 2).natAbs = 1 := by omega
    rw [ite_eq_left h]
    rcases h' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rcases (show w 0 = x 0 + 1 ∨ w 0 = x 0 - 1 by omega) with h0 | h0 <;>
        simp [h0, h1, h2, show x 0 + 1 ≠ x 0 - 1 by omega, show x 0 - 1 ≠ x 0 + 1 by omega]
    · rcases (show w 1 = x 1 + 1 ∨ w 1 = x 1 - 1 by omega) with h1 | h1 <;>
        simp [h0, h1, h2, show x 1 + 1 ≠ x 1 - 1 by omega, show x 1 - 1 ≠ x 1 + 1 by omega]
    · rcases (show w 2 = x 2 + 1 ∨ w 2 = x 2 - 1 by omega) with h2 | h2 <;>
        simp [h0, h1, h2, show x 2 + 1 ≠ x 2 - 1 by omega, show x 2 - 1 ≠ x 2 + 1 by omega]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

/-- The sum over the nearest neighbours in `Λ`, one direction at a time. -/
lemma sum_nn (x : Fin 3 → ℤ) (F : (Fin 3 → ℤ) → ℝ) :
    ∑ y : Λ, (if IsNNBond x y.1 then F y.1 else 0) =
      ∑ j : Fin 3, ((if x + coordVec j ∈ Λ then F (x + coordVec j) else 0) +
        (if x - coordVec j ∈ Λ then F (x - coordVec j) else 0)) := by
  have h : ∀ y : Λ, (if IsNNBond x y.1 then F y.1 else 0) =
      ∑ j : Fin 3, ((if y.1 = x + coordVec j then F y.1 else 0) + (if y.1 = x - coordVec j then F y.1 else 0)) := by
    intro y
    have := congrArg (· * F y.1) (ite_nnBond x y.1)
    simpa only [ite_mul, one_mul, zero_mul, sum_mul, add_mul] using this
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib, sum_ite_site, sum_ite_site]

/-- Each internal edge is met twice. -/
lemma sum_nn_sq (v : Λ → ℝ) :
    ∑ x : Λ, ∑ y : Λ, (if IsNNBond x.1 y.1 then (v x - v y) ^ 2 else 0) = 2 * gradSq v := by
  have h1 : ∀ x : Λ, ∑ y : Λ, (if IsNNBond x.1 y.1 then (v x - v y) ^ 2 else 0) =
      ∑ j : Fin 3, (edgeGrad v x j ^ 2 +
        ∑ y : Λ, (if y.1 = x.1 - coordVec j then (v x - v y) ^ 2 else 0)) := by
    intro x
    have h2 := sum_nn (Λ := Λ) x.1 (fun z => (v x - M7.extendZero v z) ^ 2)
    simp only [extendZero_val] at h2
    rw [h2]
    refine sum_congr rfl fun j _ => ?_
    have h3 := sum_ite_site (Λ := Λ) (x.1 - coordVec j) (fun z => (v x - M7.extendZero v z) ^ 2)
    simp only [extendZero_val] at h3
    rw [h3]
    congr 1
    unfold edgeGrad
    split_ifs
    · ring
    · ring
  have h4 : ∀ j : Fin 3, ∑ x : Λ, ∑ y : Λ, (if y.1 = x.1 - coordVec j then (v x - v y) ^ 2 else 0) =
      ∑ y : Λ, edgeGrad v y j ^ 2 := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have h5 : ∀ x : Λ, (if y.1 = x.1 - coordVec j then (v x - v y) ^ 2 else 0) =
        if x.1 = y.1 + coordVec j then (M7.extendZero v x.1 - v y) ^ 2 else 0 := by
      intro x
      rw [extendZero_val]
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [eq_sub_iff_add_eq, eq_comm]
    simp_rw [h5]
    rw [sum_ite_site (y.1 + coordVec j) (fun z => (M7.extendZero v z - v y) ^ 2)]
    unfold edgeGrad
    split_ifs
    · rfl
    · ring
  simp_rw [h1, sum_add_distrib]
  rw [sum_comm (f := fun (x : Λ) (j : Fin 3) => ∑ y : Λ, _), sum_congr rfl fun j _ => h4 j,
    sum_comm (f := fun (j : Fin 3) (y : Λ) => edgeGrad v y j ^ 2), two_mul]
  rfl

lemma neumann_mulVec (v : Λ → ℝ) (x : Λ) :
    (neumannLaplacian Λ *ᵥ v) x = ∑ y : Λ, if IsNNBond x.1 y.1 then v x - v y else 0 := by
  have hx : ¬ IsNNBond x.1 x.1 := by simp [IsNNBond]
  have h : ∀ y : Λ, neumannLaplacian Λ x y * v y =
      (if x = y then ((univ.filter fun y' : Λ => IsNNBond x.1 y'.1).card : ℝ) * v x else 0) -
        (if IsNNBond x.1 y.1 then v y else 0) := by
    intro y
    unfold neumannLaplacian
    by_cases hxy : x = y
    · subst hxy
      simp [hx]
    · by_cases hb : IsNNBond x.1 y.1 <;> simp [hxy, hb]
  unfold Matrix.mulVec dotProduct
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), card_filter, Nat.cast_sum, sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma neumann_form (v : Λ → ℝ) : v ⬝ᵥ (neumannLaplacian Λ *ᵥ v) = gradSq v := by
  have h1 : v ⬝ᵥ (neumannLaplacian Λ *ᵥ v) =
      ∑ x : Λ, ∑ y : Λ, if IsNNBond x.1 y.1 then v x * (v x - v y) else 0 := by
    unfold dotProduct
    refine sum_congr rfl fun x _ => ?_
    rw [neumann_mulVec, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have h2 : v ⬝ᵥ (neumannLaplacian Λ *ᵥ v) =
      ∑ x : Λ, ∑ y : Λ, if IsNNBond x.1 y.1 then v y * (v y - v x) else 0 := by
    rw [h1, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    unfold IsNNBond
    rw [sum_congr rfl fun i _ => (by omega : (y.1 i - x.1 i).natAbs = (x.1 i - y.1 i).natAbs)]
  have h3 : v ⬝ᵥ (neumannLaplacian Λ *ᵥ v) + v ⬝ᵥ (neumannLaplacian Λ *ᵥ v) = 2 * gradSq v := by
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    rw [← sum_nn_sq, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  linarith

lemma neumann_isHermitian : (neumannLaplacian Λ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h : IsNNBond y.1 x.1 ↔ IsNNBond x.1 y.1 := by
    unfold IsNNBond
    rw [sum_congr rfl fun i _ => (by omega : (y.1 i - x.1 i).natAbs = (x.1 i - y.1 i).natAbs)]
  rw [star_trivial]
  unfold neumannLaplacian
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
    simp only [h]

lemma neumann_posSemidef : (neumannLaplacian Λ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg neumann_isHermitian fun v => ?_
  rw [star_trivial, neumann_form]
  exact gradSq_nonneg v

/-- `⟨v, (1 - S)v⟩ ≥ c_* ‖∇v‖²`. -/
lemma walk_form_ge {c : Cond} {cstar : ℝ} (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (v : Λ → ℝ) :
    cstar * gradSq v ≤ v ⬝ᵥ ((1 - walkMatrix c Λ) *ᵥ v) := by
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  set S := walkMatrix c Λ with hS
  have hD := Lib.DirichletForms.dirichlet_eq S (Lib.Walk.walkMatrix_symm) (Lib.Walk.walkMatrix_row_sum)
    (fun x => (v x : ℂ))
  have hstar : star (fun x => (v x : ℂ)) = fun x => (v x : ℂ) := by
    funext x
    exact Complex.conj_ofReal _
  have hsub : (1 : Matrix Λ Λ ℂ) - cplx S = cplx (1 - S) := by
    rw [Lib.Cplx.cplx_sub, Lib.Cplx.cplx_one]
  rw [hstar, hsub, Lib.Cplx.cplx_form, Complex.ofReal_re] at hD
  have hle : ∀ x y : Λ, cstar * (if IsNNBond x.1 y.1 then (v x - v y) ^ 2 else 0) ≤
      S x y * ‖(v x : ℂ) - (v y : ℂ)‖ ^ 2 := by
    intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hxy : x ≠ y := fun e => by
        rw [e] at h
        simp [IsNNBond] at h
      have h1 := ite_nnBond x.1 y.1
      rw [ite_eq_left h] at h1
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
      have hb : S x y = c.bond x.1 y.1 := by
        rw [hS]
        unfold walkMatrix
        rw [ite_eq_right hxy]
      rw [hb]
      unfold Cond.bond
      refine le_trans ?_ (single_le_sum (fun k _ => add_nonneg ?_ ?_) (mem_univ j))
      · have h2 : y.1 = x.1 + coordVec j ∨ x.1 = y.1 + coordVec j := by
          by_contra hn
          push Not at hn
          have h3 : ¬ y.1 = x.1 - coordVec j := fun e => hn.2 (by rw [e, sub_add_cancel])
          exact hj (by rw [ite_eq_right hn.1, ite_eq_right h3, add_zero])
        rcases h2 with h2 | h2
        · rw [ite_eq_left h2]
          refine le_trans (hc x.1 j) (le_add_of_nonneg_right ?_)
          split_ifs
          exacts [hc0 _ _, le_rfl]
        · rw [ite_eq_left h2]
          refine le_trans (hc y.1 j) (le_add_of_nonneg_left ?_)
          split_ifs
          exacts [hc0 _ _, le_rfl]
      · split_ifs
        exacts [hc0 _ _, le_rfl]
      · split_ifs
        exacts [hc0 _ _, le_rfl]
    · rw [mul_zero]
      exact mul_nonneg (Lib.Walk.walkMatrix_nonneg hc0 hdeg x y) (sq_nonneg _)
  have h := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => hle x y
  simp_rw [← mul_sum] at h
  rw [sum_nn_sq, hD] at h
  linarith

/-! ### The bands -/

section Cfc

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Matrix n n ℝ}

lemma continuousOn_spec (L : Matrix n n ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ L) :=
  (Matrix.finite_real_spectrum (A := L)).continuousOn f

lemma cfc_dot (f g : ℝ → ℝ) (v : n → ℝ) :
    (cfc f L *ᵥ v) ⬝ᵥ (cfc g L *ᵥ v) = v ⬝ᵥ (cfc (fun x => f x * g x) L *ᵥ v) := by
  have h : (cfc f L)ᵀ = cfc f L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact cfc_predicate f L
  rw [cfc_mul f g L (continuousOn_spec L f) (continuousOn_spec L g), ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v (cfc f L), ← Matrix.mulVec_transpose, h]

lemma cfc_form_le (f g : ℝ → ℝ) (h : ∀ x ∈ spectrum ℝ L, f x ≤ g x) (v : n → ℝ) :
    v ⬝ᵥ (cfc f L *ᵥ v) ≤ v ⬝ᵥ (cfc g L *ᵥ v) := by
  have hle : cfc f L ≤ cfc g L := cfc_mono h (continuousOn_spec L f) (continuousOn_spec L g)
  have := (Matrix.le_iff.1 hle).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
  linarith

end Cfc

section Bands

variable (w : Λ → ℝ) (A : Set ℝ)

lemma spec_nonneg {x : ℝ} (hx : x ∈ spectrum ℝ (neumannLaplacian Λ)) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg (neumann_posSemidef (Λ := Λ)).nonneg hx

lemma cfc_neumann_id : cfc (fun x : ℝ => x) (neumannLaplacian Λ) = neumannLaplacian Λ :=
  cfc_id' ℝ _ neumann_isHermitian

lemma gradSq_eq_cfc : gradSq w = w ⬝ᵥ (cfc (fun x : ℝ => x) (neumannLaplacian Λ) *ᵥ w) := by
  rw [cfc_neumann_id, neumann_form]

lemma neumann_mulVec_cfc (f : ℝ → ℝ) :
    neumannLaplacian Λ *ᵥ (cfc f (neumannLaplacian Λ) *ᵥ w) =
      cfc (fun x => x * f x) (neumannLaplacian Λ) *ᵥ w := by
  rw [Matrix.mulVec_mulVec, cfc_mul (fun x : ℝ => x) f (neumannLaplacian Λ) (continuousOn_spec _ _)
    (continuousOn_spec _ _), cfc_neumann_id]

lemma gradSq_band_le : gradSq (spectralProj (neumannLaplacian Λ) A *ᵥ w) ≤ gradSq w := by
  rw [← neumann_form, spectralProj, neumann_mulVec_cfc, cfc_dot, gradSq_eq_cfc w]
  refine cfc_form_le _ _ (fun x hx => ?_) w
  have := spec_nonneg hx
  by_cases h : x ∈ A <;> simp [h, this]

lemma lap_band_low_le {c : ℝ} (hc : 0 ≤ c) :
    (neumannLaplacian Λ *ᵥ (spectralProj (neumannLaplacian Λ) (Set.Iio c) *ᵥ w)) ⬝ᵥ
        (neumannLaplacian Λ *ᵥ (spectralProj (neumannLaplacian Λ) (Set.Iio c) *ᵥ w)) ≤ c * gradSq w := by
  have h : c * gradSq w = w ⬝ᵥ (cfc (fun x => c * x) (neumannLaplacian Λ) *ᵥ w) := by
    rw [cfc_const_mul c (fun x : ℝ => x) _ (continuousOn_spec _ _), Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← gradSq_eq_cfc]
  rw [spectralProj, neumann_mulVec_cfc, cfc_dot, h]
  refine cfc_form_le _ _ (fun x hx => ?_) w
  have h0 := spec_nonneg hx
  by_cases hx' : x < c
  · simp only [Set.indicator_of_mem (Set.mem_Iio.2 hx'), mul_one]
    exact mul_le_mul_of_nonneg_right hx'.le h0
  · simp only [Set.indicator_of_notMem (show x ∉ Set.Iio c from hx'), mul_zero]
    exact mul_nonneg hc h0

lemma norm_band_high_le (d : ℝ) :
    d * ((spectralProj (neumannLaplacian Λ) (Set.Ici d) *ᵥ w) ⬝ᵥ
        (spectralProj (neumannLaplacian Λ) (Set.Ici d) *ᵥ w)) ≤ gradSq w := by
  rw [spectralProj, cfc_dot, gradSq_eq_cfc w, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec,
    ← cfc_const_mul d _ (neumannLaplacian Λ) (continuousOn_spec _ _)]
  refine cfc_form_le _ _ (fun x hx => ?_) w
  have h0 := spec_nonneg hx
  by_cases hx' : d ≤ x
  · simpa only [Set.indicator_of_mem (Set.mem_Ici.2 hx'), mul_one] using hx'
  · simpa only [Set.indicator_of_notMem (show x ∉ Set.Ici d from hx'), mul_zero] using h0

end Bands

end QD.Lib.AltSlopes
