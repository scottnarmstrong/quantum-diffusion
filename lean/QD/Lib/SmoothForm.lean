module

public import QD.Defs.M9.Smoothing
public import QD.Defs.Setting.Inputs
public import QD.Lib.Walk
public import QD.Lib.RelNormForms
public import QD.Lib.SupDist

/-!
# Library: the walk form, the form `Φ` and the real transform

The Dirichlet form of the walk as a sum over bonds, `Φ = (1 - S)(1 - S + τ)⁻¹` with the smoothed potential
`w' = (1 + J²(1 - S))⁻¹ w` and (5.46) with `Ψ = Id` for complex vectors, and the transform
`T⁰ = 1 + diag(v/v_* - 1) 𝒬` of a real energy (proof of Lemma 14.11).
-/

public section

open scoped Matrix ComplexConjugate

open QD.Lib.RelNormForms QD.Lib.Walk

namespace QD.Lib.Smooth

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The oriented bonds `(x, x + eᵢ)` of the cube, each unoriented bond once. -/
@[expose] def bonds (Λ : Finset (Fin 3 → ℤ)) : Finset (Λ × Λ) :=
  Finset.univ.filter fun p => ∃ i : Fin 3, p.2.1 = p.1.1 + coordVec i

lemma mem_bonds {p : Λ × Λ} : p ∈ bonds Λ ↔ ∃ i : Fin 3, p.2.1 = p.1.1 + coordVec i := by
  simp [bonds]

lemma supDist_le_one_of_bond {p : Λ × Λ} (h : p ∈ bonds Λ) : supDist p.1.1 p.2.1 ≤ 1 := by
  obtain ⟨i, hi⟩ := mem_bonds.1 h
  refine Finset.sup_le fun j _ => ?_
  rw [hi, Pi.add_apply, coordVec, Pi.single_apply]
  split_ifs <;> omega

/-- The squared `ℓ²` norm of a site vector. -/
@[expose] noncomputable def sq (u : Λ → ℂ) : ℝ := ∑ x, ‖u x‖ ^ 2

lemma sq_nonneg' (u : Λ → ℂ) : 0 ≤ sq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma re_star_dot_self (u : Λ → ℂ) : (star u ⬝ᵥ u).re = sq u := by
  simp only [dotProduct, sq, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The properties of the walk matrix that are used. -/
structure IsWalk (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  near : ∀ x y, x ≠ y → S x y ≠ 0 → (x, y) ∈ bonds Λ ∨ (y, x) ∈ bonds Λ

lemma IsWalk.supDist_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (x y : Λ) (h : S x y ≠ 0) : supDist x.1 y.1 ≤ 1 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [QD.Lib.Walk.supDist_self]
  rcases hS.near x y hxy h with h1 | h1
  · exact supDist_le_one_of_bond h1
  · rw [QD.Lib.SupDist.supDist_comm]
    exact supDist_le_one_of_bond h1

lemma isWalk_walkMatrix (c : Cond) (h : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    IsWalk (walkMatrix c Λ) := by
  refine ⟨walkMatrix_nonneg h hdeg, walkMatrix_symm, walkMatrix_row_sum, fun x y hxy h0 => ?_⟩
  have h1 : walkMatrix c Λ x y = c.bond x.1 y.1 := by
    unfold walkMatrix
    rw [ite_eq_right hxy]
  rw [h1, Cond.bond] at h0
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  by_cases h2 : y.1 = x.1 + coordVec j
  · exact Or.inl (mem_bonds.2 ⟨j, h2⟩)
  by_cases h3 : x.1 = y.1 + coordVec j
  · exact Or.inr (mem_bonds.2 ⟨j, h3⟩)
  simp [h2, h3] at hj

/-- The conductance of an internal bond lies between `c_*` and `1/2`. -/
lemma walkMatrix_bond {c : Cond} {cstar : ℝ} (hc0 : 0 ≤ cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {p : Λ × Λ} (hp : p ∈ bonds Λ) : cstar ≤ walkMatrix c Λ p.1 p.2 ∧ walkMatrix c Λ p.1 p.2 ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := mem_bonds.1 hp
  have h0 : ∀ x j, 0 ≤ c x j := fun x j => hc0.trans (hc x j)
  have hne : p.1 ≠ p.2 := by
    intro e
    have := congrFun hi i
    rw [← e] at this
    simp [coordVec] at this
  have h1 : walkMatrix c Λ p.1 p.2 = c p.1.1 i := by
    unfold walkMatrix
    rw [ite_eq_right hne, Cond.bond, hi, Finset.sum_eq_single i]
    · have : ¬ p.1.1 = p.1.1 + coordVec i + coordVec i := by
        intro e
        have := congrFun e i
        simp [coordVec] at this
        omega
      simp [this]
    · intro j _ hji
      have h2 : ¬ p.1.1 + coordVec i = p.1.1 + coordVec j := by
        intro e
        have := congrFun (add_left_cancel e) i
        simp [coordVec, Ne.symm hji] at this
      have h3 : ¬ p.1.1 = p.1.1 + coordVec i + coordVec j := by
        intro e
        have := congrFun e i
        simp [coordVec, Ne.symm hji] at this
      simp [h2, h3]
    · simp
  rw [h1]
  refine ⟨hc _ _, le_trans ?_ (hdeg p.1.1)⟩
  unfold Cond.degree
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => add_nonneg (h0 _ _) (h0 _ _)) (Finset.mem_univ i))
  exact le_add_of_nonneg_right (h0 _ _)

/-- A symmetric nearest-neighbour sum over ordered pairs is a sum over bonds. -/
lemma sum_eq_sum_bonds {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (F : Λ → Λ → ℂ) (hF : ∀ x, F x x = 0) :
    ∑ x, ∑ y, (S x y : ℂ) * F x y = ∑ p ∈ bonds Λ, (S p.1 p.2 : ℂ) * (F p.1 p.2 + F p.2 p.1) := by
  have h : ∀ p : Λ × Λ, (S p.1 p.2 : ℂ) * F p.1 p.2 =
      (if p ∈ bonds Λ then (S p.1 p.2 : ℂ) * F p.1 p.2 else 0) +
        if p.swap ∈ bonds Λ then (S p.1 p.2 : ℂ) * F p.1 p.2 else 0 := by
    rintro ⟨x, y⟩
    rcases eq_or_ne x y with rfl | hxy
    · simp [hF]
    by_cases h1 : (x, y) ∈ bonds Λ
    · have h2 : (y, x) ∉ bonds Λ := by
        intro h2
        obtain ⟨i, hi⟩ := mem_bonds.1 h1
        obtain ⟨j, hj⟩ := mem_bonds.1 h2
        dsimp only at hi hj
        have := congrFun hj i
        rw [hi] at this
        simp only [Pi.add_apply, coordVec, Pi.single_eq_same, Pi.single_apply] at this
        split_ifs at this <;> omega
      simp [h1, h2]
    by_cases h2 : (y, x) ∈ bonds Λ
    · simp [h1, h2]
    have h0 : S x y = 0 := by
      by_contra h0
      rcases hS.near x y hxy h0 with h3 | h3
      exacts [h1 h3, h2 h3]
    simp [h0]
  rw [← Fintype.sum_prod_type' fun x y => (S x y : ℂ) * F x y, Finset.sum_congr rfl fun p _ => h p,
    Finset.sum_add_distrib]
  have h3 : ∑ p : Λ × Λ, (if p.swap ∈ bonds Λ then (S p.1 p.2 : ℂ) * F p.1 p.2 else 0) =
      ∑ p : Λ × Λ, if p ∈ bonds Λ then (S p.1 p.2 : ℂ) * F p.2 p.1 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm Λ Λ) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hS.symm p.2 p.1]
  rw [h3, ← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ bonds Λ)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun p => p ∉ bonds Λ), add_zero, Finset.filter_univ_mem]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [ite_eq_left hp, ite_eq_left hp, mul_add]
  · intro p hp
    have := (Finset.mem_filter.1 hp).2
    simp [this]

/-- The Dirichlet form of the walk, polarized, as a sum over bonds. -/
lemma walk_form {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (z w : Λ → ℂ) :
    star z ⬝ᵥ ((1 - cplx S) *ᵥ w) =
      ∑ p ∈ bonds Λ, (S p.1 p.2 : ℂ) * (conj (z p.2 - z p.1) * (w p.2 - w p.1)) := by
  have h1 : star z ⬝ᵥ ((1 - cplx S) *ᵥ w) = ∑ x, ∑ y, (S x y : ℂ) * (conj (z x) * (w x - w y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hr : ∑ y, (S x y : ℂ) = 1 := by exact_mod_cast hS.row x
    have h2 : ((1 - cplx S) *ᵥ w) x = ∑ y, (S x y : ℂ) * (w x - w y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.sub_apply]
      rfl
    rw [h2, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h1, sum_eq_sum_bonds hS _ fun x => by simp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sub]
  ring

/-- The Dirichlet form of the walk. -/
@[expose] noncomputable def dform (S : Matrix Λ Λ ℝ) (u : Λ → ℂ) : ℝ :=
  ∑ p ∈ bonds Λ, S p.1 p.2 * ‖u p.2 - u p.1‖ ^ 2

lemma dform_nonneg {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (u : Λ → ℂ) : 0 ≤ dform S u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hS.nonneg _ _) (sq_nonneg _)

lemma re_walk_form_self {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (u : Λ → ℂ) :
    (star u ⬝ᵥ ((1 - cplx S) *ᵥ u)).re = dform S u := by
  rw [walk_form hS, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_ofReal_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The resolvent `(1 + J²(1 - S))⁻¹`, the smoothing operator. -/
@[expose] noncomputable def smo (J : ℝ) (S : Matrix Λ Λ ℝ) : Matrix Λ Λ ℂ :=
  (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S))⁻¹

lemma smoothedPotential_eq (J : ℝ) (S : Matrix Λ Λ ℝ) (w : Λ → ℂ) : smoothedPotential J S w = smo J S *ᵥ w := rfl

lemma re_resolvent_form {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (u : Λ → ℂ) :
    (star u ⬝ᵥ ((1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) *ᵥ u)).re = sq u + J ^ 2 * dform S u := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul, re_star_dot_self, re_walk_form_self hS]

lemma isUnit_resolvent {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) :
    IsUnit (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h0 : (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  have h1 := re_resolvent_form hS J (a - b)
  rw [h0, dotProduct_zero, Complex.zero_re] at h1
  have h2 : sq (a - b) ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg J) (dform_nonneg hS (a - b))]
  funext x
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖(a - b) x‖).1
    (le_antisymm h2 (sq_nonneg' _)) x (Finset.mem_univ x)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

lemma resolvent_mul_smo {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) :
    (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) * smo J S = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_resolvent hS J))

/-- `w = w' + J²(1 - S) w'`. -/
lemma smo_eq {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) :
    smo J S *ᵥ w + ((J ^ 2 : ℝ) : ℂ) • ((1 - cplx S) *ᵥ (smo J S *ᵥ w)) = w := by
  have h := congrArg (· *ᵥ w) (resolvent_mul_smo hS J)
  simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  rwa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h

lemma sum_walk_mulVec {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (u : Λ → ℂ) : ∑ x, ((1 - cplx S) *ᵥ u) x = 0 := by
  have h := walk_form hS (fun _ => 1) u
  simp only [sub_self, map_zero, zero_mul, mul_zero, Finset.sum_const_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => by simp

lemma sum_smo {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) : ∑ x, (smo J S *ᵥ w) x = ∑ x, w x := by
  conv_rhs => rw [← smo_eq hS J w]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_walk_mulVec hS,
    mul_zero, add_zero]

lemma smo_one {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) : smo J S *ᵥ (fun _ => 1) = fun _ => 1 := by
  have h1 : (1 - cplx S) *ᵥ (fun _ => (1 : ℂ)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    funext x
    have hr : ∑ y, (S x y : ℂ) = 1 := by exact_mod_cast hS.row x
    exact (Eq.trans (Finset.sum_congr rfl fun y _ => mul_one _) hr).symm
  have h2 : (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h1, smul_zero, add_zero]
  conv_lhs => rw [← h2]
  rw [Matrix.mulVec_mulVec, smo,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_resolvent hS J)), Matrix.one_mulVec]

lemma sq_smo_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) : sq (smo J S *ᵥ w) ≤ sq w := by
  set v := smo J S *ᵥ w with hv
  have h1 := re_resolvent_form hS J v
  have h2 : (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) *ᵥ v = w := by
    rw [hv, Matrix.mulVec_mulVec, resolvent_mul_smo hS, Matrix.one_mulVec]
  rw [h2] at h1
  have h3 : (star v ⬝ᵥ w).re ≤ (sq v + sq w) / 2 := by
    simp only [dotProduct, sq, Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Pi.star_apply, norm_star]
    linarith [two_mul_le_add_sq ‖v x‖ ‖w x‖]
  nlinarith [mul_nonneg (sq_nonneg J) (dform_nonneg hS v)]

lemma norm_smo_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)) (smo J S)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
  exact sq_smo_le hS J w.ofLp

/-- `Φ = 1 - (1 + J²(1 - S))⁻¹`. -/
@[expose] noncomputable def phi (J : ℝ) (S : Matrix Λ Λ ℝ) : Matrix Λ Λ ℂ := 1 - smo J S

lemma energyForm_eq_phi {S : Matrix Λ Λ ℝ} (hS : IsWalk S) {J : ℝ} (hJ : 0 < J) :
    energyForm S (tauOf J) 0 = phi J S := by
  have hτ : tauOf J = (J ^ 2)⁻¹ := by
    rw [tauOf, Real.rpow_neg hJ.le, Real.rpow_two]
  set L : Matrix Λ Λ ℂ := 1 - cplx S with hL
  have hJ2 : ((J ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hJ 2).ne'
  have h1 : L + (((0 : ℝ) + tauOf J : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) =
      ((J ^ 2 : ℝ) : ℂ)⁻¹ • (1 + ((J ^ 2 : ℝ) : ℂ) • L) := by
    rw [zero_add, hτ, Complex.ofReal_inv, smul_add, smul_smul, inv_mul_cancel₀ hJ2, one_smul, add_comm]
  have h2 : (L + (((0 : ℝ) + tauOf J : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ))⁻¹ = ((J ^ 2 : ℝ) : ℂ) • smo J S := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hJ2, one_smul, hL, resolvent_mul_smo hS]
  rw [energyForm, Complex.ofReal_zero, zero_smul, add_zero, ← hL, h2, Matrix.mul_smul, phi]
  have h3 := resolvent_mul_smo hS J
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← hL] at h3
  exact eq_sub_of_add_eq' h3

lemma phi_mulVec (J : ℝ) (S : Matrix Λ Λ ℝ) (w : Λ → ℂ) : phi J S *ᵥ w = w - smo J S *ᵥ w := by
  rw [phi, Matrix.sub_mulVec, Matrix.one_mulVec]

lemma phi_mulVec_eq {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) :
    w - smo J S *ᵥ w = ((J ^ 2 : ℝ) : ℂ) • ((1 - cplx S) *ᵥ (smo J S *ᵥ w)) :=
  sub_eq_of_eq_add' (smo_eq hS J w).symm

/-- `‖w‖_Φ² = ‖w - w'‖² + J²⟨w', (1 - S) w'⟩`, and `‖w‖_Φ² ≤ ‖w - h‖² + J²⟨h, (1 - S) h⟩` ((5.46)
with `Ψ = Id`). -/
lemma phi_form_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w h : Λ → ℂ) :
    (star w ⬝ᵥ (phi J S *ᵥ w)).re ≤ sq (w - h) + J ^ 2 * dform S h := by
  obtain ⟨v, hv⟩ : ∃ v, v = smo J S *ᵥ w := ⟨_, rfl⟩
  set A := 1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S) with hA
  have hAv : A *ᵥ v = w := by rw [hv, hA, Matrix.mulVec_mulVec, resolvent_mul_smo hS, Matrix.one_mulVec]
  have hAH : Aᴴ = A := by
    have hSH : (cplx S)ᴴ = cplx S := by
      ext x y
      simp [cplx, hS.symm x y]
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSH, Complex.star_def, Complex.conj_ofReal]
  have hsym : star v ⬝ᵥ (A *ᵥ h) = star w ⬝ᵥ h := by
    rw [Matrix.dotProduct_mulVec, ← hAv, Matrix.star_mulVec A v, hAH]
  have h0 : 0 ≤ (star (h - v) ⬝ᵥ (A *ᵥ (h - v))).re := by
    rw [hA, re_resolvent_form hS]
    exact add_nonneg (sq_nonneg' _) (mul_nonneg (sq_nonneg _) (dform_nonneg hS _))
  have hh := re_resolvent_form hS J h
  rw [← hA] at hh
  have hre : (star h ⬝ᵥ w).re = (star w ⬝ᵥ h).re := by
    rw [← Complex.conj_re, ← Complex.star_def, Matrix.star_dotProduct, star_star]
  have hexp : (star (h - v) ⬝ᵥ (A *ᵥ (h - v))).re =
      sq h + J ^ 2 * dform S h - 2 * (star w ⬝ᵥ h).re + (star w ⬝ᵥ v).re := by
    have hv' : (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := by
      rw [← Complex.conj_re, ← Complex.star_def, Matrix.star_dotProduct, star_star]
    rw [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAv, hsym]
    simp only [Complex.sub_re, hh, hre, hv']
    ring
  have hwh : sq (w - h) = sq w - 2 * (star w ⬝ᵥ h).re + sq h := by
    rw [← re_star_dot_self, ← re_star_dot_self w, ← re_star_dot_self h, star_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    simp only [Complex.sub_re, hre]
    ring
  rw [phi_mulVec, ← hv, dotProduct_sub, Complex.sub_re, re_star_dot_self]
  linarith

lemma phi_form_eq {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) :
    (star w ⬝ᵥ (phi J S *ᵥ w)).re = sq (w - smo J S *ᵥ w) + J ^ 2 * dform S (smo J S *ᵥ w) := by
  set v := smo J S *ᵥ w with hv
  have hh := re_resolvent_form hS J v
  have h2 : (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) *ᵥ v = w := by
    rw [hv, Matrix.mulVec_mulVec, resolvent_mul_smo hS, Matrix.one_mulVec]
  rw [h2] at hh
  have hre : (star v ⬝ᵥ w).re = (star w ⬝ᵥ v).re := by
    rw [← Complex.conj_re, ← Complex.star_def, Matrix.star_dotProduct, star_star]
  have hwv : sq (w - v) = sq w - 2 * (star w ⬝ᵥ v).re + sq v := by
    rw [← re_star_dot_self, ← re_star_dot_self w, ← re_star_dot_self v, star_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    simp only [Complex.sub_re, hre]
    ring
  rw [phi_mulVec, ← hv, dotProduct_sub, Complex.sub_re, re_star_dot_self]
  linarith

lemma phi_form_nonneg {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) :
    0 ≤ (star w ⬝ᵥ (phi J S *ᵥ w)).re := by
  rw [phi_form_eq hS]
  exact add_nonneg (sq_nonneg' _) (mul_nonneg (sq_nonneg _) (dform_nonneg hS _))

/-- `Φ` is real: conjugating the vector keeps its form. -/
lemma formLen_phi_star {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (w : Λ → ℂ) :
    formLen (phi J S) (star w) = formLen (phi J S) w := by
  have hsq : ∀ u : Λ → ℂ, sq (star u) = sq u := fun u => by simp [sq]
  have hd : ∀ u : Λ → ℂ, dform S (star u) = dform S u := fun u => by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.star_apply, Pi.star_apply, ← star_sub, norm_star]
  have key : ∀ u : Λ → ℂ, (star (star u) ⬝ᵥ (phi J S *ᵥ star u)).re ≤ (star u ⬝ᵥ (phi J S *ᵥ u)).re := by
    intro u
    refine (phi_form_le hS J (star u) (star (smo J S *ᵥ u))).trans_eq ?_
    rw [phi_form_eq hS, ← star_sub, hsq, hd]
  rw [formLen, formLen]
  have h1 := key w
  have h2 := key (star w)
  simp only [star_star] at h1 h2 ⊢
  exact congrArg _ (le_antisymm h1 h2)

/-- The transform `T⁰` of a real energy is `1 + diag(v/v_* - 1) 𝒬` with `v = Im g` and `v_* = √(4 - E²)/2`. -/
lemma realT_eq (𝒬 : Matrix Λ Λ ℂ) {s E : ℝ} (hs : s < 1) (hv : 0 < √(4 - E ^ 2) / 2) (g : Λ → ℂ) :
    realT 𝒬 s E g = 1 + Matrix.diagonal (fun x => (((g x).im / (√(4 - E ^ 2) / 2) - 1 : ℝ) : ℂ)) * 𝒬 := by
  have h1 : specGap (E : ℂ) (E : ℂ) = 0 := by simp [specGap]
  have h2 : vStarPair (mscBoundary E) (conj (mscBoundary E)) = ((√(4 - E ^ 2) / 2 : ℝ) : ℂ) := by
    rw [vStarPair, Complex.sub_conj]
    have : (mscBoundary E).im = √(4 - E ^ 2) / 2 := by
      simp [mscBoundary]
      ring
    rw [this]
    push_cast
    field_simp
  have h3 : traceGap g (fun x => conj (g x)) = fun x => (((g x).im : ℝ) : ℂ) := by
    funext x
    rw [traceGap, Complex.sub_conj]
    push_cast
    field_simp
  have hτ : (((1 - s : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.2 hs).ne'
  have hvC : ((√(4 - E ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [realT, pairT, h1, h2, h3, transformT, zero_add, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  congr 2
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  push_cast at hτ hvC ⊢
  rw [div_mul_cancel_left₀ hτ, div_eq_inv_mul (((g x).im : ℝ) : ℂ), mul_sub, inv_mul_cancel₀ hvC]

end QD.Lib.Smooth
