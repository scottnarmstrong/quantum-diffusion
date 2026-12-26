module

public import QD.Defs.M11.Coefficients
public import QD.Lib.InputShift

/-!
# Library: square integrable stationary fields and the form `⟨F, B_J G⟩_st` (§16.1, proof of Proposition 16.1)

The translations of the inputs as measurable equivalences, the boxes `[-n, n]³`, the finite row formula for `B_J F` on samples
whose rows have range `N`, the fields with square integrable components, the stationary inner product and the bilinear form
`bform F G = ⟨F, B_J G⟩_st` under the row setting (the translations preserve the law, the rows have range `N`, `B_J` maps square
integrable fields to square integrable fields), and the fields `(ξ + u, w)` of (16.3).
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.StatField

variable {M : ℕ}

/-! ### Translations of the inputs -/

/-- Translating by `x` and then by `y` is translating by `x + y`. -/
lemma shift_shift (x y : Site) (ω : Input M) : inputShift y (inputShift x ω) = inputShift (x + y) ω := by
  rw [QD.Lib.InputShift.inputShift_inputShift, add_comm]

lemma shift_zero (ω : Input M) : inputShift 0 ω = ω :=
  QD.Lib.InputShift.inputShift_zero ω

/-- The translation by `z`, as a measurable equivalence. -/
noncomputable def shiftEquiv (z : Site) : Input M ≃ᵐ Input M where
  toFun := inputShift z
  invFun := inputShift (-z)
  left_inv ω := by rw [shift_shift, add_neg_cancel, shift_zero]
  right_inv ω := by rw [shift_shift, neg_add_cancel, shift_zero]
  measurable_toFun := QD.Lib.InputShift.measurable_inputShift z
  measurable_invFun := QD.Lib.InputShift.measurable_inputShift (-z)

/-! ### Boxes and the range of the rows -/

/-- The box `[-n, n]³`. -/
def sbox (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(n : ℤ)) fun _ => (n : ℤ)

lemma mem_sbox {n : ℕ} {x : Site} : x ∈ sbox n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [sbox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma coord_le_supDist (x y : Site) (i : Fin 3) : (x i - y i).natAbs ≤ supDist x y :=
  Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)

/-- A site within `ℓ^∞` distance `m` of the box `[-n, n]³` lies in `[-(n + m), n + m]³`. -/
lemma mem_sbox_of_supDist {n m : ℕ} {x y : Site} (hx : x ∈ sbox n) (h : supDist x y ≤ m) : y ∈ sbox (n + m) := by
  rw [mem_sbox] at hx ⊢
  intro i
  have h1 := (coord_le_supDist x y i).trans h
  have h2 := hx i
  push_cast
  omega

lemma sbox_card (n : ℕ) : (sbox n).card = (2 * n + 1) ^ 3 := by
  rw [sbox, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

variable (sol : UpperSolMap M) (E J : ℝ)

/-- On a sample where the rows have range `N`, `B_J F` at the origin is a finite sum over `[-N, N]³`. -/
lemma statApply_eq_sum {N : ℕ} {ω : Input M}
    (hr : ∀ x a y b, N < supDist x y → statKernel sol E J ω x a y b = 0) (F : Input M → Option (Fin 3) → ℝ)
    (a : Option (Fin 3)) :
    statApply sol E J F ω a = ∑ y ∈ sbox N, ∑ b, statKernel sol E J ω 0 a y b * F (inputShift y ω) b := by
  unfold statApply
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyN
  refine hy (Finset.sum_eq_zero fun b _ => ?_)
  have h0 : (0 : Site) ∈ sbox 0 := mem_sbox.2 fun i => by simp
  have hlt : N < supDist 0 y := by
    by_contra hle
    exact hyN (by simpa using mem_sbox_of_supDist h0 (not_lt.1 hle))
  rw [hr 0 a y b hlt, zero_mul]

lemma statApply_add {N : ℕ} {ω : Input M} (hr : ∀ x a y b, N < supDist x y → statKernel sol E J ω x a y b = 0)
    (F G : Input M → Option (Fin 3) → ℝ) (a : Option (Fin 3)) :
    statApply sol E J (F + G) ω a = statApply sol E J F ω a + statApply sol E J G ω a := by
  simp only [statApply_eq_sum sol E J hr, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma statApply_smul {N : ℕ} {ω : Input M} (hr : ∀ x a y b, N < supDist x y → statKernel sol E J ω x a y b = 0)
    (t : ℝ) (F : Input M → Option (Fin 3) → ℝ) (a : Option (Fin 3)) :
    statApply sol E J (t • F) ω a = t * statApply sol E J F ω a := by
  simp only [statApply_eq_sum sol E J hr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### The form on square integrable fields -/

/-- The fields whose components are square integrable. -/
def L2Field (P : Measure (Input M)) (F : Input M → Option (Fin 3) → ℝ) : Prop :=
  ∀ k, MemLp (fun ω => F ω k) 2 P

/-- `⟨F, B_J G⟩_st`. -/
noncomputable def bform (P : Measure (Input M)) (F G : Input M → Option (Fin 3) → ℝ) : ℝ :=
  stInner P F (statApply sol E J G)

variable {sol E J} {P : Measure (Input M)}

lemma L2Field.add {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) : L2Field P (F + G) :=
  fun k => (hF k).add (hG k)

lemma L2Field.smul (t : ℝ) {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (t • F) :=
  fun k => (hF k).const_smul t

lemma L2Field.sub {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) : L2Field P (F - G) :=
  fun k => (hF k).sub (hG k)

lemma integrable_inner {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) :
    Integrable (fun ω => ∑ k, F ω k * G ω k) P :=
  integrable_finsetSum _ fun k _ => (hF k).integrable_mul (hG k)

lemma stInner_add_left {F F' G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hF' : L2Field P F')
    (hG : L2Field P G) : stInner P (F + F') G = stInner P F G + stInner P F' G := by
  unfold stInner
  rw [← integral_add (integrable_inner hF hG) (integrable_inner hF' hG)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma stInner_smul_left (t : ℝ) (F G : Input M → Option (Fin 3) → ℝ) :
    stInner P (t • F) G = t * stInner P F G := by
  unfold stInner
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma stInner_comm (F G : Input M → Option (Fin 3) → ℝ) : stInner P F G = stInner P G F := by
  unfold stInner
  simp only [mul_comm]

lemma stInner_congr {F F' G G' : Input M → Option (Fin 3) → ℝ} (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') :
    stInner P F G = stInner P F' G' := by
  unfold stInner
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with ω h1 h2
  rw [h1, h2]

lemma stInner_self_nonneg (F : Input M → Option (Fin 3) → ℝ) : 0 ≤ stInner P F F :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The hypotheses on the law and on the rows used for the form: the translations preserve `P`, and almost every sample has
rows of range `N`. -/
structure RowSetting (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) : Prop where
  shift : ∀ z, MeasurePreserving (inputShift z) P P
  range : ∀ᵐ ω ∂P, ∀ x a y b, N < supDist x y → statKernel sol E J ω x a y b = 0
  memLp : ∀ F, L2Field P F → L2Field P (statApply sol E J F)

variable {N : ℕ}

lemma statApply_congr (hS : RowSetting P sol E J N) {F G : Input M → Option (Fin 3) → ℝ} (h : F =ᵐ[P] G) :
    statApply sol E J F =ᵐ[P] statApply sol E J G := by
  have hall : ∀ᵐ ω ∂P, ∀ y, F (inputShift y ω) = G (inputShift y ω) :=
    ae_all_iff.2 fun y => (hS.shift y).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hall] with ω hω
  funext a
  unfold statApply
  simp only [hω]

lemma bform_congr (hS : RowSetting P sol E J N) {F F' G G' : Input M → Option (Fin 3) → ℝ} (hF : F =ᵐ[P] F')
    (hG : G =ᵐ[P] G') : bform sol E J P F G = bform sol E J P F' G' :=
  stInner_congr hF (statApply_congr hS hG)

lemma bform_add_left (hS : RowSetting P sol E J N) {F F' G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F)
    (hF' : L2Field P F') (hG : L2Field P G) :
    bform sol E J P (F + F') G = bform sol E J P F G + bform sol E J P F' G :=
  stInner_add_left hF hF' (hS.memLp G hG)

lemma bform_smul_left (t : ℝ) (F G : Input M → Option (Fin 3) → ℝ) :
    bform sol E J P (t • F) G = t * bform sol E J P F G :=
  stInner_smul_left t F _

lemma bform_add_right (hS : RowSetting P sol E J N) {F G G' : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F)
    (hG : L2Field P G) (hG' : L2Field P G') :
    bform sol E J P F (G + G') = bform sol E J P F G + bform sol E J P F G' := by
  have h : statApply sol E J (G + G') =ᵐ[P] statApply sol E J G + statApply sol E J G' := by
    filter_upwards [hS.range] with ω hω
    funext a
    exact statApply_add sol E J hω G G' a
  unfold bform
  rw [stInner_congr (Filter.EventuallyEq.refl _ F) h, stInner_comm,
    stInner_add_left (hS.memLp G hG) (hS.memLp G' hG') hF, stInner_comm (statApply sol E J G),
    stInner_comm (statApply sol E J G')]

lemma bform_smul_right (hS : RowSetting P sol E J N) (t : ℝ) (F G : Input M → Option (Fin 3) → ℝ) :
    bform sol E J P F (t • G) = t * bform sol E J P F G := by
  have h : statApply sol E J (t • G) =ᵐ[P] t • statApply sol E J G := by
    filter_upwards [hS.range] with ω hω
    funext a
    exact statApply_smul sol E J hω t G a
  unfold bform
  rw [stInner_congr (Filter.EventuallyEq.refl _ F) h, stInner_comm, stInner_smul_left, stInner_comm]

/-! ### The fields `(ξ + u, w)` -/

/-- The field `(ξ + u, w)` of an edge class `u` and a scalar class `w`. -/
noncomputable def fieldOf (ξ : Fin 3 → ℝ) (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (w : Lp ℝ 2 P) :
    Input M → Option (Fin 3) → ℝ :=
  edgeScalarOf ξ (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ)

lemma memLp_coord (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (i : Fin 3) :
    MemLp (fun ω => WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp u)

lemma L2Field.fieldOf [IsFiniteMeasure P] (ξ : Fin 3 → ℝ) (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P)
    (w : Lp ℝ 2 P) : L2Field P (fieldOf ξ u w) := by
  intro k
  rcases k with _ | i
  · exact Lp.memLp w
  · exact (memLp_const (ξ i)).add (memLp_coord u i)

lemma fieldOf_add (ξ ξ' : Fin 3 → ℝ) (u u' : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (w w' : Lp ℝ 2 P) :
    fieldOf (ξ + ξ') (u + u') (w + w') =ᵐ[P] fieldOf ξ u w + fieldOf ξ' u' w' := by
  filter_upwards [Lp.coeFn_add u u', Lp.coeFn_add w w'] with ω h1 h2
  funext k
  rcases k with _ | i
  · simp only [fieldOf, edgeScalarOf, Pi.add_apply, h2]
  · simp only [fieldOf, edgeScalarOf, Pi.add_apply, h1, WithLp.ofLp_add]
    ring

lemma fieldOf_smul (t : ℝ) (ξ : Fin 3 → ℝ) (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (w : Lp ℝ 2 P) :
    fieldOf (t • ξ) (t • u) (t • w) =ᵐ[P] t • fieldOf ξ u w := by
  filter_upwards [Lp.coeFn_smul t u, Lp.coeFn_smul t w] with ω h1 h2
  funext k
  rcases k with _ | i
  · simp only [fieldOf, edgeScalarOf, Pi.smul_apply, h2, smul_eq_mul]
  · simp only [fieldOf, edgeScalarOf, Pi.smul_apply, h1, WithLp.ofLp_smul, smul_eq_mul]
    ring

/-- `‖(u, w)‖_st² = ‖u‖² + ‖w‖²`. -/
lemma stInner_fieldOf_zero (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (w : Lp ℝ 2 P) :
    stInner P (fieldOf 0 u w) (fieldOf 0 u w) = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ∫ ω, ∑ i : Fin 3, WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i *
      WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hw : ‖w‖ ^ 2 = ∫ ω, (w : Input M → ℝ) ω * (w : Input M → ℝ) ω ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [sq]
  have i1 : Integrable (fun ω => ∑ i : Fin 3, WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i *
      WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i) P :=
    integrable_finsetSum _ fun i _ => (memLp_coord u i).integrable_mul (memLp_coord u i)
  have i2 : Integrable (fun ω => (w : Input M → ℝ) ω * (w : Input M → ℝ) ω) P :=
    (Lp.memLp w).integrable_mul (Lp.memLp w)
  rw [hu, hw, ← integral_add i1 i2]
  unfold stInner
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Fintype.sum_option, fieldOf, edgeScalarOf, Pi.zero_apply, zero_add]
  ring

end QD.Lib.StatField
