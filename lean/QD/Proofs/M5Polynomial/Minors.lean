module

public import QD.Proofs.M5Polynomial.Fischer
public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Analysis.Complex.Exponential

/-!
# Linear combinations of minors: degrees, permuted monomials and the lower bound for `∑ ι! |u_ι|²`
-/

public section

open MvPolynomial
open scoped Matrix

namespace QD.M5Polynomial

section Det

variable {ι : Type*} [DecidableEq ι] {k N : ℕ}

omit [DecidableEq ι] in
theorem det_formal (r c : Fin k → ι) :
    ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix r c).det =
      ∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π • ∏ j, X (r (π j), c j) := by
  rw [Matrix.det_apply]
  rfl

omit [DecidableEq ι] in
theorem isHomogeneous_minors (r c : Fin N → (Fin k ↪ ι)) (w : Fin N → ℂ) :
    (∑ t, C (w t) * ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det
      ).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun t _ => IsHomogeneous.C_mul ?_ _
  rw [det_formal]
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  have h : (∏ j, (X (r t (π j), c t j) : MvPolynomial (ι × ι) ℂ)).IsHomogeneous k := by
    have h1 := IsHomogeneous.prod Finset.univ (fun j => (X (r t (π j), c t j) : MvPolynomial (ι × ι) ℂ))
      (fun _ => 1) fun j _ => isHomogeneous_X _ _
    simpa using h1
  rw [Units.smul_def]
  exact (homogeneousSubmodule (ι × ι) ℂ k).toAddSubgroup.zsmul_mem h _

/-! ### Dropping the constant terms does not change the top degree -/

/-- `u` and `v` have degree at most `n` and the same coefficients in degree `n`. -/
def TopAgree {κ : Type*} (n : ℕ) (u v : MvPolynomial κ ℂ) : Prop :=
  u.totalDegree ≤ n ∧ v.totalDegree ≤ n ∧ ∀ α : κ →₀ ℕ, n ≤ α.degree → u.coeff α = v.coeff α

theorem degree_le_totalDegree {κ : Type*} {u : MvPolynomial κ ℂ} {α : κ →₀ ℕ} (h : u.coeff α ≠ 0) :
    α.degree ≤ u.totalDegree :=
  le_totalDegree (mem_support_iff.2 h)

theorem topAgree_mul {κ : Type*} {m n : ℕ} {u v u' v' : MvPolynomial κ ℂ} (h : TopAgree m u v)
    (h' : TopAgree n u' v') : TopAgree (m + n) (u * u') (v * v') := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
    (totalDegree_mul _ _).trans (add_le_add h.2.1 h'.2.1), fun α hα => ?_⟩
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree = α.degree := by rw [← map_add, hx]
  have zero : ∀ (z : MvPolynomial κ ℂ) (γ : κ →₀ ℕ) (d : ℕ), z.totalDegree ≤ d → d < γ.degree →
      z.coeff γ = 0 := by
    intro z γ d hz hγ
    by_contra h0
    exact absurd ((degree_le_totalDegree h0).trans hz) (not_le.2 hγ)
  rcases lt_trichotomy x.1.degree m with h1 | h1 | h1
  · rw [zero u' x.2 n h'.1 (by omega), zero v' x.2 n h'.2.1 (by omega), mul_zero, mul_zero]
  · rw [h.2.2 x.1 h1.ge, h'.2.2 x.2 (by omega)]
  · rw [zero u x.1 m h.1 h1, zero v x.1 m h.2.1 h1, zero_mul, zero_mul]

theorem top_agree {κ : Type*} [Fintype κ] (a b : κ → MvPolynomial κ ℂ) (ha : ∀ p, (a p).totalDegree = 0)
    (hb : ∀ p, (b p).totalDegree ≤ 1) {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) :
    (aeval (fun p => a p + b p) P).totalDegree ≤ k ∧
      ∀ α : κ →₀ ℕ, k ≤ α.degree →
        (aeval (fun p => a p + b p) P).coeff α = (aeval b P).coeff α := by
  have hX : ∀ p, TopAgree 1 (a p + b p) (b p) := by
    intro p
    refine ⟨(totalDegree_add _ _).trans (max_le (by rw [ha]; exact zero_le_one) (hb p)), hb p, fun α hα => ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have : (a p).coeff α = 0 := by
      by_contra h0
      have := degree_le_totalDegree h0
      rw [ha] at this
      omega
    rw [this, zero_add]
  have hpow : ∀ p (e : ℕ), TopAgree e ((a p + b p) ^ e) (b p ^ e) := by
    intro p e
    induction e with
    | zero => exact ⟨by simp, by simp, fun _ _ => by simp⟩
    | succ e ih =>
      rw [pow_succ, pow_succ]
      exact topAgree_mul ih (hX p)
  have hprod : ∀ (u : κ →₀ ℕ) (s : Finset κ),
      TopAgree (∑ p ∈ s, u p) (∏ p ∈ s, (a p + b p) ^ u p) (∏ p ∈ s, b p ^ u p) := by
    classical
    intro u s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp, fun _ _ => by simp⟩
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp, Finset.prod_insert hp]
      exact topAgree_mul (hpow p _) ih
  have hmono : ∀ u ∈ P.support,
      TopAgree k (aeval (fun p => a p + b p) (monomial u (P.coeff u))) (aeval b (monomial u (P.coeff u))) := by
    intro u hu
    have hk : ∑ p, u p = k := by
      have h : u.degree = k := by
        rw [Finsupp.degree_eq_weight_one]
        exact hP (mem_support_iff.1 hu)
      rwa [Finsupp.degree_eq_sum] at h
    have hC : TopAgree 0 (C (P.coeff u) : MvPolynomial κ ℂ) (C (P.coeff u)) :=
      ⟨by rw [totalDegree_C], by rw [totalDegree_C], fun _ _ => rfl⟩
    have h := topAgree_mul hC (hprod u Finset.univ)
    rw [zero_add, hk] at h
    rw [aeval_monomial, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact h
  have hsum : ∀ g : κ → MvPolynomial κ ℂ, aeval g P = ∑ u ∈ P.support, aeval g (monomial u (P.coeff u)) := by
    intro g
    rw [← map_sum, support_sum_monomial_coeff]
  refine ⟨?_, fun α hα => ?_⟩
  · rw [hsum]
    exact totalDegree_finsetSum_le fun u hu => (hmono u hu).1
  · rw [hsum, hsum b, coeff_sum, coeff_sum]
    exact Finset.sum_congr rfl fun u hu => (hmono u hu).2.2 α hα

/-! ### Degree in each group of variables -/

/-- Every monomial of `u` has weight at most `n`. -/
def WeightLe {κ : Type*} (w : κ → ℕ) (u : MvPolynomial κ ℂ) (n : ℕ) : Prop :=
  ∀ m ∈ u.support, Finsupp.weight w m ≤ n

theorem weightLe_C {κ : Type*} (w : κ → ℕ) (z : ℂ) (n : ℕ) : WeightLe w (C z) n := by
  classical
  intro m hm
  rw [mem_support_iff, coeff_C] at hm
  split_ifs at hm with h
  · rw [← h, map_zero]
    exact Nat.zero_le _
  · exact absurd rfl hm

theorem weightLe_X {κ : Type*} (w : κ → ℕ) (p : κ) (n : ℕ) (h : w p ≤ n) : WeightLe w (X p) n := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  rw [hm, Finsupp.weight_single, one_smul]
  exact h

theorem weightLe_add {κ : Type*} {w : κ → ℕ} {u v : MvPolynomial κ ℂ} {n : ℕ} (hu : WeightLe w u n)
    (hv : WeightLe w v n) : WeightLe w (u + v) n := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  exacts [hu m h, hv m h]

theorem weightLe_mul {κ : Type*} {w : κ → ℕ} {u v : MvPolynomial κ ℂ} {n n' : ℕ} (hu : WeightLe w u n)
    (hv : WeightLe w v n') : WeightLe w (u * v) (n + n') := by
  classical
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hm)
  rw [map_add]
  exact add_le_add (hu x hx) (hv y hy)

theorem weightLe_C_mul {κ : Type*} {w : κ → ℕ} {u : MvPolynomial κ ℂ} {n : ℕ} (z : ℂ) (hu : WeightLe w u n) :
    WeightLe w (C z * u) n := by
  simpa using weightLe_mul (weightLe_C w z 0) hu

theorem weightLe_prod {κ α : Type*} {w : κ → ℕ} (s : Finset α) (u : α → MvPolynomial κ ℂ) (n : α → ℕ)
    (h : ∀ j ∈ s, WeightLe w (u j) (n j)) : WeightLe w (∏ j ∈ s, u j) (∑ j ∈ s, n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLe_C w 1 0
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    exact weightLe_mul (h p (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weightLe_sum {κ α : Type*} {w : κ → ℕ} (s : Finset α) (u : α → MvPolynomial κ ℂ) (n : ℕ)
    (h : ∀ j ∈ s, WeightLe w (u j) n) : WeightLe w (∑ j ∈ s, u j) n := by
  classical
  intro m hm
  obtain ⟨j, hj, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact h j hj m hm'

theorem groupDegree_minors {n : ℕ} (e : ι ≃ Fin n) (r c : Fin N → (Fin k ↪ ι)) (w : Fin N → ℂ)
    (g : ι × ι → MvPolynomial (ι × ι) ℂ)
    (hg : ∀ (i : Fin n) (p : ι × ι), (if min (e p.1) (e p.2) = i then 1 else 0) ≤ 1 →
      WeightLe (fun q : ι × ι => if min (e q.1) (e q.2) = i then 1 else 0) (g p)
        (if min (e p.1) (e p.2) = i then 1 else 0)) :
    HasGroupDegreeAtMost (aeval g (∑ t, C (w t) *
        ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det))
      (fun p => min (e p.1) (e p.2)) 2 := by
  classical
  intro m hm i
  set W : ι × ι → ℕ := fun q => if min (e q.1) (e q.2) = i then 1 else 0 with hW
  have h2 : WeightLe W (aeval g (∑ t, C (w t) *
      ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det)) 2 := by
    rw [map_sum]
    refine weightLe_sum _ _ _ fun t _ => ?_
    rw [map_mul, aeval_C, algebraMap_eq, det_formal, map_sum]
    refine weightLe_C_mul _ (weightLe_sum _ _ _ fun π _ => ?_)
    have hprod : WeightLe W (∏ j, g (r t (π j), c t j)) 2 := by
      have h := weightLe_prod (w := W) Finset.univ (fun j => g (r t (π j), c t j))
        (fun j => W (r t (π j), c t j))
        (fun j _ => hg i (r t (π j), c t j) (by split_ifs <;> omega))
      refine fun m hm => (h m hm).trans ?_
      have hle : ∀ j, W (r t (π j), c t j) ≤
          (if r t (π j) = e.symm i then 1 else 0) + (if c t j = e.symm i then 1 else 0) := by
        intro j
        simp only [hW]
        by_cases h0 : min (e (r t (π j))) (e (c t j)) = i
        · rcases min_choice (e (r t (π j))) (e (c t j)) with h1 | h1
          · have : r t (π j) = e.symm i := by rw [← h0, h1, e.symm_apply_apply]
            rw [ite_eq_left h0, ite_eq_left this]
            omega
          · have : c t j = e.symm i := by rw [← h0, h1, e.symm_apply_apply]
            rw [ite_eq_left h0, ite_eq_left this]
            omega
        · rw [ite_eq_right h0]
          exact Nat.zero_le _
      have hone : ∀ f : Fin k → ι, Function.Injective f →
          ∑ j, (if f j = e.symm i then 1 else 0 : ℕ) ≤ 1 := by
        intro f hf
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_le_one.2 fun x hx y hy => hf ?_
        rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
      refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (hone _ ((r t).injective.comp π.injective)) (hone _ (c t).injective)
    rw [Units.smul_def, map_zsmul, map_prod]
    simp only [aeval_X]
    intro m hm
    exact hprod m (support_smul hm)
  have h := h2 m hm
  rw [Finsupp.weight_apply] at h
  rw [Finset.sum_filter]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [hW, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-! ### The permuted monomials -/

/-- The monomial `∏ⱼ X_{f(j), j}`. -/
noncomputable def mono {J : Finset ι} (f : J → ι) : ι × ι →₀ ℕ :=
  ∑ j : J, Finsupp.single (f j, (j : ι)) 1

omit [DecidableEq ι] in
theorem mono_def {J : Finset ι} (f : J → ι) : mono f = ∑ j : J, Finsupp.single (f j, (j : ι)) 1 := by
  rw [mono]

omit [DecidableEq ι] in
theorem mono_apply_ne_zero {J : Finset ι} (f : J → ι) (p : ι × ι) (h : mono f p ≠ 0) :
    ∃ j : J, (f j, (j : ι)) = p := by
  rw [mono, Finsupp.finsetSum_apply] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (Finsupp.single_apply_ne_zero.1 hj).1.symm⟩

omit [DecidableEq ι] in
theorem mono_apply_self {J : Finset ι} (f : J → ι) (j : J) : mono f (f j, (j : ι)) ≠ 0 := by
  rw [mono, Finsupp.finsetSum_apply]
  intro h
  have := Finset.sum_eq_zero_iff.1 h j (Finset.mem_univ j)
  simp at this

theorem coeff_det_eq_zero {I J : Finset ι} (β : J ≃ I) (hk : I.card = k) (r c : Fin k → ι)
    (hr : Function.Injective r) (h : Finset.univ.image r ≠ I) :
    (((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix r c).det).coeff
      (mono fun j => (β j : ι)) = 0 := by
  rw [det_formal, coeff_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [Units.smul_def, MvPolynomial.coeff_smul]
  have h0 : (∏ j, (X (r (π j), c j) : MvPolynomial (ι × ι) ℂ)).coeff (mono fun j => (β j : ι)) = 0 := by
    have hm : (∏ j, (X (r (π j), c j) : MvPolynomial (ι × ι) ℂ)) =
        monomial (∑ j, Finsupp.single (r (π j), c j) 1) 1 := by
      rw [monomial_sum_one]
      rfl
    rw [hm, coeff_monomial, ite_eq_right]
    intro heq
    apply h
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      have h1 : mono (fun j => (β j : ι)) (r i, c (π.symm i)) ≠ 0 := by
        rw [← heq, Finsupp.finsetSum_apply]
        intro h0
        have := Finset.sum_eq_zero_iff.1 h0 (π.symm i) (Finset.mem_univ _)
        simp at this
      obtain ⟨j, hj⟩ := mono_apply_ne_zero _ _ h1
      rw [← (Prod.mk.inj hj).1]
      exact (β j).2
    · rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin, hk]
  rw [h0, smul_zero]

theorem norm_coeff_perm [Fintype ι] {I J : Finset ι} (β : J ≃ I) (hk : I.card = k)
    (r c : Fin N → (Fin k ↪ ι)) (w : Fin N → ℂ) (s : Equiv.Perm I) :
    ‖(∑ t, C (w t) * ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det
        ).coeff (mono fun j => (s (β j) : ι))‖ =
      ‖(∑ t, C (w t) * ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det
        ).coeff (mono fun j => (β j : ι))‖ := by
  set P := ∑ t, C (w t) * ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).det
    with hP
  set s' : Equiv.Perm ι := Equiv.Perm.ofSubtype s with hs'
  set f : ι × ι ≃ ι × ι := Equiv.prodCongr s' (Equiv.refl ι) with hf
  have hs'I : ∀ x, s' x ∈ I ↔ x ∈ I := by
    intro x
    by_cases hx : x ∈ I
    · rw [hs', Equiv.Perm.ofSubtype_apply_of_mem s hx]
      exact iff_of_true (s ⟨x, hx⟩).2 hx
    · rw [hs', Equiv.Perm.ofSubtype_apply_of_not_mem s hx]
  have hmono : (mono fun j => (s (β j) : ι)) = Finsupp.mapDomain f (mono fun j => (β j : ι)) := by
    rw [mono, mono, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.mapDomain_single]
    congr 1
    refine Prod.ext ?_ rfl
    exact (Equiv.Perm.ofSubtype_apply_coe s (β j)).symm
  have hPP : P = MvPolynomial.rename f (MvPolynomial.rename f.symm P) := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  have h1 : P.coeff (mono fun j => (s (β j) : ι)) = (MvPolynomial.rename f.symm P).coeff (mono fun j => (β j : ι)) := by
    rw [hmono]
    conv_lhs => rw [hPP]
    exact coeff_rename_mapDomain _ f.injective _ _
  have h2 : ∀ t, (MvPolynomial.rename f.symm (((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix
        (r t) (c t)).det)).coeff (mono fun j => (β j : ι)) =
      ((Equiv.Perm.sign s : ℤ) : ℂ) * ((((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix
        (r t) (c t)).det)).coeff (mono fun j => (β j : ι)) := by
    intro t
    have hren : MvPolynomial.rename f.symm (((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix
        (r t) (c t)).det) = ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix
        (s'.symm ∘ r t) (c t)).det := by
      rw [AlgHom.map_det]
      congr 1
      ext1 i j
      simp [hf]
    rw [hren]
    by_cases hr : Finset.univ.image (r t) = I
    · have hmem : ∀ i, r t i ∈ I := fun i => hr ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      set g : Fin k → I := fun i => ⟨r t i, hmem i⟩ with hg
      have hgbij : Function.Bijective g := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun x y h => (r t).injective (congrArg Subtype.val h), ?_⟩
        rw [Fintype.card_fin, Fintype.card_coe, hk]
      set e := Equiv.ofBijective g hgbij with he
      set τ : Equiv.Perm (Fin k) := e.symm.permCongr s.symm with hτ
      have hrτ : s'.symm ∘ r t = r t ∘ τ := by
        funext i
        have h3 : e (τ i) = s.symm (e i) := by
          rw [hτ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        have h4 : r t (τ i) = (s.symm (e i) : ι) := congrArg Subtype.val h3
        rw [Function.comp_apply, Function.comp_apply, h4, Equiv.symm_apply_eq]
        have h5 : s' (s.symm (e i) : ι) = (s (s.symm (e i)) : ι) := Equiv.Perm.ofSubtype_apply_coe s _
        rw [h5, Equiv.apply_symm_apply]
        rfl
      have hsub : (Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t ∘ τ) (c t) =
          ((Matrix.of fun a b => (X (a, b) : MvPolynomial (ι × ι) ℂ)).submatrix (r t) (c t)).submatrix τ id := rfl
      rw [hrτ, hsub, Matrix.det_permute, hτ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm,
        ← map_intCast (C : ℂ →+* MvPolynomial (ι × ι) ℂ), coeff_C_mul]
    · have hr' : Finset.univ.image (s'.symm ∘ r t) ≠ I := by
        intro h
        apply hr
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
          have h6 : s'.symm (r t i) ∈ I := by
            have h7 := Finset.mem_image_of_mem (s'.symm ∘ r t) (Finset.mem_univ i)
            rwa [h] at h7
          have h8 := (hs'I _).2 h6
          rwa [Equiv.apply_symm_apply] at h8
        · rw [Finset.card_image_of_injective _ (r t).injective, Finset.card_univ, Fintype.card_fin, hk]
      rw [coeff_det_eq_zero β hk _ _ (s'.symm.injective.comp (r t).injective) hr',
        coeff_det_eq_zero β hk _ _ (r t).injective hr, mul_zero]
  have h3 : (MvPolynomial.rename f.symm P).coeff (mono fun j => (β j : ι)) =
      ((Equiv.Perm.sign s : ℤ) : ℂ) * P.coeff (mono fun j => (β j : ι)) := by
    rw [hP, map_sum, coeff_sum, coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, rename_C, coeff_C_mul, coeff_C_mul, h2]
    ring
  rw [h1, h3, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]

end Det

/-! ### The lower bound -/

theorem card_orbitals {σ : Type*} (M : ℕ) (Ω : Finset σ) : Fintype.card (orbitalsOf M Ω) = M * Ω.card := by
  rw [Fintype.card_coe]
  change (Ω ×ˢ (Finset.univ : Finset (Fin M))).card = _
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem coeff_aeval_scale' {κ : Type*} [Fintype κ] (D : κ → ℂ) (P : MvPolynomial κ ℂ) (m : κ →₀ ℕ) :
    (aeval (fun p => C (D p) * X p) P).coeff m = (∏ p, D p ^ m p) * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : aeval (fun p => C (D p) * X p) (monomial u a) = monomial u ((∏ p, D p ^ u p) * a) := by
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hum
    · rw [hum]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq,
      mul_add]


theorem fnorm_lower {σ : Type*} [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) {cg Cg C₀ : ℝ} (hcg : 0 < cg)
    {M : ℕ} (hM : (0 : ℝ) < M) {v : σ → σ → ℝ}
    (hvd : ∀ x, cg / M ≤ v x x ∧ v x x ≤ Cg / M)
    (hve : ∀ x y, G.Adj x y → cg / M ≤ v x y ∧ v x y ≤ Cg / M) {Ω : Finset σ} {k N : ℕ}
    (r c : Fin N → (Fin k ↪ orbitalsOf M Ω)) (w : Fin N → ℂ)
    {P : MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ} (hP : P.IsHomogeneous k)
    (I J : Finset (orbitalsOf M Ω)) (β : J ≃ I)
    (hβ : IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β)
    (hcoef : Real.exp (-(C₀ * (M * Ω.card : ℕ))) ≤ ‖P.coeff (mono fun j => (β j : orbitalsOf M Ω))‖)
    (hPdef : P = ∑ t, C (w t) * ((Matrix.of fun a b => (X (a, b) :
      MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)).submatrix (r t) (c t)).det) :
    Real.exp (-((1 + 2 * C₀ + |Real.log cg|) * (M * Ω.card : ℕ))) ≤
      fnorm (aeval (fun p : orbitalsOf M Ω × orbitalsOf M Ω => C (√(v p.1.1.1 p.2.1.1) : ℂ) * X p) P) := by
  set n := M * Ω.card with hn
  set D := aeval (fun p : orbitalsOf M Ω × orbitalsOf M Ω => C (√(v p.1.1.1 p.2.1.1) : ℂ) * X p) P with hD
  -- the order of the minor
  have h0ne : P.coeff (mono fun j => (β j : orbitalsOf M Ω)) ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hcoef)
  have hJk : J.card = k := by
    have h : (mono fun j => (β j : orbitalsOf M Ω)).degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP h0ne
    rw [mono, map_sum] at h
    simpa using h
  have hIk : I.card = k := by
    rw [← hJk]
    exact (Finset.card_eq_of_equiv β).symm
  have hkn : k ≤ n := by
    rw [← hIk]
    refine (Finset.card_le_univ I).trans_eq ?_
    exact card_orbitals M Ω
  -- the permutations preserving sites
  set site : I → σ := fun a => a.1.1.1 with hsite
  set S : Finset (Equiv.Perm I) := Finset.univ.filter fun s => site ∘ s = site with hS
  have hcount : S.card = ∏ x, (Fintype.card {a : I // site a = x}).factorial := by
    rw [← DomMulAct.stabilizer_card site, Fintype.card_subtype]
  have hMk : (M : ℝ) ^ k ≤ Real.exp n * S.card := by
    set kx : σ → ℕ := fun x => Fintype.card {a : I // site a = x} with hkx
    have hzero : ∀ x ∉ Ω, kx x = 0 := by
      intro x hx
      refine Fintype.card_eq_zero_iff.2 ⟨fun a => hx ?_⟩
      have h := a.1.1.2
      change a.1.1.1 ∈ Ω ×ˢ (Finset.univ : Finset (Fin M)) at h
      rw [Finset.mem_product] at h
      exact a.2 ▸ h.1
    have hsum : ∑ x ∈ Ω, kx x = k := by
      rw [Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => hzero x hx, ← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv site), Fintype.card_coe, hIk]
    have hfac : (∏ x, (kx x).factorial) = ∏ x ∈ Ω, (kx x).factorial :=
      (Finset.prod_subset (Finset.subset_univ Ω) fun x _ hx => by rw [hzero x hx, Nat.factorial_zero]).symm
    have h1 : ∀ x ∈ Ω, (M : ℝ) ^ kx x ≤ Real.exp M * (kx x).factorial := by
      intro x _
      have h := Real.pow_div_factorial_le_exp (M : ℝ) hM.le (kx x)
      rwa [div_le_iff₀ (by exact_mod_cast (kx x).factorial_pos)] at h
    have h2 := Finset.prod_le_prod₀ (fun x _ => pow_nonneg hM.le (kx x)) h1
    rw [Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_mul_distrib, Finset.prod_const,
      ← Real.exp_nat_mul, ← Nat.cast_prod, ← hfac, ← hcount] at h2
    rwa [hn, Nat.cast_mul, mul_comm (M : ℝ) (Ω.card : ℝ)]
  -- each permuted monomial
  set ms : Equiv.Perm I → (orbitalsOf M Ω × orbitalsOf M Ω →₀ ℕ) :=
    fun s => mono fun j => (s (β j) : orbitalsOf M Ω) with hms
  have hinj : Function.Injective ms := by
    intro s s' h
    refine Equiv.ext fun i => ?_
    obtain ⟨j, rfl⟩ := β.surjective i
    have h1 : ms s' ((s (β j) : orbitalsOf M Ω), (j : orbitalsOf M Ω)) ≠ 0 := by
      rw [← h]
      exact mono_apply_self (fun j => (s (β j) : orbitalsOf M Ω)) j
    obtain ⟨j', hj'⟩ := mono_apply_ne_zero _ _ h1
    have h2 : j' = j := Subtype.ext (Prod.mk.inj hj').2
    subst h2
    exact Subtype.ext (Prod.mk.inj hj').1.symm
  have hterm : ∀ s ∈ S, (cg / M) ^ k * Real.exp (-(C₀ * n)) ^ 2 ≤
      mfact (ms s) * ‖D.coeff (ms s)‖ ^ 2 := by
    intro s hs
    have hsite' : ∀ i, site (s i) = site i := fun i => congrFun (Finset.mem_filter.1 hs).2 i
    have hprod : ∏ p : orbitalsOf M Ω × orbitalsOf M Ω, (√(v p.1.1.1 p.2.1.1) : ℂ) ^ (ms s p) =
        ∏ j : J, (√(v (s (β j)).1.1.1 j.1.1.1) : ℂ) := by
      have h : ∀ p, (√(v p.1.1.1 p.2.1.1) : ℂ) ^ (ms s p) = ∏ j : J,
          (√(v p.1.1.1 p.2.1.1) : ℂ) ^ (Finsupp.single ((s (β j) : orbitalsOf M Ω), (j : orbitalsOf M Ω)) 1 p) := by
        intro p
        rw [Finset.prod_pow_eq_pow_sum]
        simp only [hms, mono, Finsupp.finsetSum_apply]
      rw [Finset.prod_congr rfl fun p _ => h p, Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_eq_single ((s (β j) : orbitalsOf M Ω), (j : orbitalsOf M Ω))]
      · rw [Finsupp.single_eq_same, pow_one]
      · intro p _ hp
        rw [Finsupp.single_eq_of_ne hp, pow_zero]
      · simp
    have hsd : ∀ j : J, cg / M ≤ v (s (β j)).1.1.1 j.1.1.1 := by
      intro j
      have h1 : (s (β j)).1.1.1 = (β j).1.1.1 := hsite' (β j)
      rw [h1]
      rcases hβ j with h | h
      · have h' : (β j).1.1.1 = j.1.1.1 := h
        rw [h']
        exact (hvd _).1
      · exact (hve _ _ h.symm).1
    have hsq : (cg / M) ^ k ≤ ‖∏ j : J, (√(v (s (β j)).1.1.1 j.1.1.1) : ℂ)‖ ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      have h : ∀ j : J, cg / M ≤ ‖(√(v (s (β j)).1.1.1 j.1.1.1) : ℂ)‖ ^ 2 := by
        intro j
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt ((div_pos hcg hM).le.trans (hsd j))]
        exact hsd j
      refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun _ _ => (div_pos hcg hM).le) fun j _ => h j)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJk]
    have hc : Real.exp (-(C₀ * n)) ≤ ‖P.coeff (ms s)‖ := by
      have h := norm_coeff_perm β hIk r c w s
      rw [← hPdef] at h
      rw [hms]
      exact hcoef.trans_eq h.symm
    rw [hD, coeff_aeval_scale', hprod, norm_mul, mul_pow]
    refine (mul_le_mul hsq (pow_le_pow_left₀ (Real.exp_pos _).le hc 2) (sq_nonneg _) (sq_nonneg _)).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (one_le_mfact _)
  have hsupp : S.image ms ⊆ D.support := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
    rw [mem_support_iff]
    intro h0
    have h := hterm s hs
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact absurd h (not_le.2 (mul_pos (pow_pos (div_pos hcg hM) _) (pow_pos (Real.exp_pos _) _)))
  have hbound : (S.card : ℝ) * ((cg / M) ^ k * Real.exp (-(C₀ * n)) ^ 2) ≤ fnorm D := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    refine h.trans ?_
    rw [fnorm_eq_sum D D.support subset_rfl, ← Finset.sum_image (f := fun m => mfact m * ‖D.coeff m‖ ^ 2) hinj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsupp fun m _ _ =>
      mul_nonneg (zero_le_one.trans (one_le_mfact m)) (sq_nonneg _)
  refine le_trans ?_ hbound
  have hcgk : Real.exp (-(|Real.log cg| * n)) ≤ cg ^ k := by
    have h1 : -(|Real.log cg| * n) ≤ k * Real.log cg := by
      have h2 : -|Real.log cg| ≤ Real.log cg := neg_abs_le _
      have h3 : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (Real.log cg))
      have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
      nlinarith only [h4, h5]
    refine (Real.exp_le_exp.2 h1).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log hcg]
  have hsplit : Real.exp (-((1 + 2 * C₀ + |Real.log cg|) * n)) =
      Real.exp (-(n : ℝ)) * Real.exp (-(C₀ * n)) ^ 2 * Real.exp (-(|Real.log cg| * n)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hS' : Real.exp (-(n : ℝ)) * (M : ℝ) ^ k ≤ S.card := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hMk
  have hfin : (S.card : ℝ) * ((cg / M) ^ k * Real.exp (-(C₀ * n)) ^ 2) =
      ((S.card : ℝ) / (M : ℝ) ^ k) * Real.exp (-(C₀ * n)) ^ 2 * cg ^ k := by
    rw [div_pow]
    ring
  have hS'' : Real.exp (-(n : ℝ)) ≤ (S.card : ℝ) / (M : ℝ) ^ k := (le_div_iff₀ (pow_pos hM _)).2 hS'
  rw [hsplit, hfin]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hS'' (sq_nonneg _)) hcgk (Real.exp_pos _).le
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hM.le _)) (sq_nonneg _))

end QD.M5Polynomial
