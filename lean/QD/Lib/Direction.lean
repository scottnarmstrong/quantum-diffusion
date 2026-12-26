module

public import QD.Defs.M2.Directions
public import QD.Defs.M1.Matrices

/-!
# Library: the Brownian directions `V_ι` and the root matrices `S_b` (§6)

The contraction `∑_{ι ∈ b} V_ι ⊗ V_ι` (`sum_direction_mul`), Hermiticity, orthogonality and size of the directions, and
`∑_b S_b = S`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.Direction

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

private lemma coordVec_add_ne_zero (i j : Fin 3) : coordVec i + coordVec j ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp only [coordVec, Pi.add_apply, Pi.single_apply, ite_true, Pi.zero_apply] at h1
  split_ifs at h1 <;> omega

private lemma coordVec_inj {i j : Fin 3} (h : coordVec i = coordVec j) : i = j := by
  have h1 := congrFun h i
  simp only [coordVec, Pi.single_apply, ite_true] at h1
  split_ifs at h1 with h2
  · exact h2
  · omega

private lemma add_coordVec_ne (x : Fin 3 → ℤ) (i : Fin 3) : x + coordVec i ≠ x := by
  intro h
  have h1 := congrFun (add_eq_left.mp h) i
  simp [coordVec] at h1

private lemma bond_ne_upper (β : BondIndex Λ) : β.1.1 ≠ β.upper := by
  intro h
  exact add_coordVec_ne β.1.1.1 β.1.2 (congrArg Subtype.val h).symm

private lemma bond_eq_of_endpoints {β γ : BondIndex Λ} (h1 : γ.1.1 = β.1.1) (h2 : γ.upper = β.upper) : γ = β := by
  have h3 := congrArg Subtype.val h2
  simp only [BondIndex.upper, h1] at h3
  exact Subtype.ext (Prod.ext h1 (coordVec_inj (add_left_cancel h3)))

private lemma bond_not_reverse {β γ : BondIndex Λ} (h1 : γ.1.1 = β.upper) (h2 : γ.upper = β.1.1) : False := by
  have h3 := congrArg Subtype.val h2
  have h4 := congrArg Subtype.val h1
  simp only [BondIndex.upper] at h3 h4
  rw [h4, add_assoc, add_eq_left] at h3
  exact coordVec_add_ne_zero _ _ h3

/-- The real and imaginary directions at an off-diagonal entry contract to the reversed pairs. -/
private lemma sum_hermPair_mul {ι : Type*} [DecidableEq ι] (p q r t u v : ι) (s : ℝ) :
    ∑ im : Bool, hermPair p q ((s : ℂ) * if im then Complex.I else 1) r t *
        hermPair p q ((s : ℂ) * if im then Complex.I else 1) u v =
      2 * (s : ℂ) ^ 2 * ((if (r = p ∧ t = q) ∧ u = q ∧ v = p then 1 else 0) +
        (if (r = q ∧ t = p) ∧ u = p ∧ v = q then 1 else 0)) := by
  simp only [Fintype.sum_bool, hermPair, ite_true, Bool.false_eq_true, ite_false, mul_one, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ite_and]
  split_ifs <;> (try ring_nf) <;> (try simp only [Complex.I_sq, map_one]) <;> (try ring)

private lemma sq_sqrt_cast {a : ℝ} (ha : 0 ≤ a) : ((√a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt ha]

private lemma sum_direction_mul_site (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (x : Λ) (r t u v : Λ × Fin M) :
    (∑ a : Fin M, direction S (.inl (x, a)) r t * direction S (.inl (x, a)) u v) +
      (∑ p : SiteOffIndex Λ M, if p.1.1 = x then
        ∑ im : Bool, direction S (.inr (.inl (p, im))) r t * direction S (.inr (.inl (p, im))) u v else 0) =
      if u = t ∧ v = r then (rootMatrix S (.inl x) r.1 t.1 : ℂ) / M else 0 := by
  set k : ℂ := (S x x : ℂ) / M with hk
  have hd : ∀ a : Fin M, direction S (.inl (x, a)) r t * direction S (.inl (x, a)) u v =
      if a = r.2 then (if r.1 = x ∧ t = r ∧ u = t ∧ v = r then k else 0) else 0 := by
    intro a
    have h0 : ((√(S x x / M) : ℝ) : ℂ) * ((√(S x x / M) : ℝ) : ℂ) = k := by
      rw [← sq, sq_sqrt_cast (div_nonneg (hS x x) (Nat.cast_nonneg M)), hk]
      push_cast
      rfl
    simp only [direction, ite_zero_mul_ite_zero, h0]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have ho : ∀ p : SiteOffIndex Λ M, (if p.1.1 = x then
        ∑ im : Bool, direction S (.inr (.inl (p, im))) r t * direction S (.inr (.inl (p, im))) u v else 0) =
      (if p.1 = (x, r.2, t.2) then (if r.1 = x ∧ t.1 = x ∧ u = t ∧ v = r then k else 0) else 0) +
      (if p.1 = (x, t.2, r.2) then (if r.1 = x ∧ t.1 = x ∧ u = t ∧ v = r then k else 0) else 0) := by
    rintro ⟨⟨y, a, a'⟩, hlt⟩
    simp only at hlt ⊢
    by_cases hy : y = x
    swap
    · simp [hy]
    subst y
    have h0 : 2 * ((√(S x x / (2 * M)) : ℝ) : ℂ) ^ 2 = k := by
      rw [sq_sqrt_cast (div_nonneg (hS x x) (by positivity)), hk]
      push_cast
      ring
    rw [ite_eq_left rfl]
    simp only [direction]
    rw [sum_hermPair_mul, h0, mul_add, mul_ite, mul_ite, mul_one, mul_zero, ← ite_and, ← ite_and]
    congr 1
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨h, h1, h2, rfl, rfl⟩
        simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        subst h1
        exact ⟨⟨rfl, by rw [← h2]⟩, by rw [← h2], rfl⟩
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨h, h1, h2, rfl, rfl⟩
        simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        subst h2
        exact ⟨⟨by rw [← h1], rfl⟩, rfl, by rw [← h1]⟩
  have hsub : ∀ (q : Λ × Fin M × Fin M) (c : ℂ),
      (∑ p : SiteOffIndex Λ M, if p.1 = q then c else 0) = if q.2.1 < q.2.2 then c else 0 := by
    intro q c
    by_cases hq : q.2.1 < q.2.2
    · rw [ite_eq_left hq, Finset.sum_eq_single (⟨q, hq⟩ : SiteOffIndex Λ M)]
      · simp
      · intro p _ hp
        exact ite_eq_right fun h => hp (Subtype.ext h)
      · simp
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hq ?_
      rw [← h]
      exact p.2
  simp only [hd, ho, Finset.sum_add_distrib, hsub, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨y, a⟩ := r
  obtain ⟨z, b⟩ := t
  simp only [rootMatrix]
  by_cases h : y = x ∧ z = x
  swap
  · have h1 : ¬ (y = x ∧ (z, b) = (y, a) ∧ u = (z, b) ∧ v = (y, a)) := by
      rintro ⟨rfl, h2, -⟩
      exact h ⟨rfl, (Prod.mk.inj h2).1⟩
    have h3 : ¬ (y = x ∧ z = x ∧ u = (z, b) ∧ v = (y, a)) := fun h4 => h ⟨h4.1, h4.2.1⟩
    simp [h, h3]
    intro e1 e2
    exact absurd ⟨e1, e2.trans e1⟩ h
  obtain ⟨rfl, rfl⟩ := h
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [hab, hab.not_gt, hab.ne', hk]
  · simp [hk]
  · simp [hab, hab.not_gt, hab.ne, hk]

private lemma sum_direction_mul_bond (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (β : BondIndex Λ) (r t u v : Λ × Fin M) :
    (∑ a : Fin M, ∑ a' : Fin M, ∑ im : Bool,
      direction S (.inr (.inr (β, a, a', im))) r t * direction S (.inr (.inr (β, a, a', im))) u v) =
      if u = t ∧ v = r then (rootMatrix S (.inr β) r.1 t.1 : ℂ) / M else 0 := by
  set x := β.1.1 with hx
  set y := β.upper with hy
  have hxy : x ≠ y := bond_ne_upper β
  set k : ℂ := (S x y : ℂ) / M with hk
  have h0 : 2 * ((√(S x y / (2 * M)) : ℝ) : ℂ) ^ 2 = k := by
    rw [sq_sqrt_cast (div_nonneg (hS x y) (by positivity)), hk]
    push_cast
    ring
  have ho : ∀ a a' : Fin M, (∑ im : Bool,
      direction S (.inr (.inr (β, a, a', im))) r t * direction S (.inr (.inr (β, a, a', im))) u v) =
      (if a = r.2 then if a' = t.2 then (if r.1 = x ∧ t.1 = y ∧ u = t ∧ v = r then k else 0) else 0 else 0) +
      (if a = t.2 then if a' = r.2 then (if r.1 = y ∧ t.1 = x ∧ u = t ∧ v = r then k else 0) else 0 else 0) := by
    intro a a'
    simp only [direction, ← hx, ← hy]
    rw [sum_hermPair_mul, h0, mul_add, mul_ite, mul_ite, mul_one, mul_zero, ← ite_and, ← ite_and, ← ite_and,
      ← ite_and]
    congr 1
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, h1, h2, rfl, rfl⟩
        rw [← h1, ← h2]
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, h1, h2, rfl, rfl⟩
        rw [← h1, ← h2]
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  simp only [ho, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [rootMatrix, ← hx, ← hy]
  by_cases h1 : r.1 = x ∧ t.1 = y
  · have h2 : ¬ (r.1 = y ∧ t.1 = x) := fun h => hxy (h1.1.symm.trans h.1)
    obtain ⟨h3, h4⟩ := h1
    simp [h3, h4, hxy, hxy.symm, hk]
  by_cases h2 : r.1 = y ∧ t.1 = x
  · obtain ⟨h3, h4⟩ := h2
    simp [h3, h4, hxy, hxy.symm, hk, hsymm y x]
  have h3 : ¬ (r.1 = x ∧ t.1 = y ∧ u = t ∧ v = r) := fun h => h1 ⟨h.1, h.2.1⟩
  have h4 : ¬ (r.1 = y ∧ t.1 = x ∧ u = t ∧ v = r) := fun h => h2 ⟨h.1, h.2.1⟩
  simp [h1, h2, h3, h4]

/-- The basic contraction: `∑_{ι ∈ b} (V_ι)_{rt} (V_ι)_{uv} = M⁻¹ (S_b)_{rt} 1[u = t, v = r]`. -/
lemma sum_direction_mul (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (b : Root Λ) (r t u v : Λ × Fin M) :
    (∑ ι : CubeDirection Λ M with ι.root = b, direction S ι r t * direction S ι u v) =
      if u = t ∧ v = r then (rootMatrix S b r.1 t.1 : ℂ) / M else 0 := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases b with
  | inl x =>
    rw [← sum_direction_mul_site S hS x r t u v]
    simp only [CubeDirection.root, Sum.inl.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
  | inr β =>
    rw [← sum_direction_mul_bond S hS hsymm β r t u v]
    simp only [CubeDirection.root, Sum.inr.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add]
    simp only [Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

/-- `S_b` is symmetric. -/
lemma rootMatrix_symm (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x) (b : Root Λ) (x y : Λ) :
    rootMatrix S b x y = rootMatrix S b y x := by
  cases b with
  | inl z => simp only [rootMatrix, and_comm, hsymm x y]
  | inr β => simp only [rootMatrix, hsymm x y, and_comm, or_comm]

/-- `hermPair p q w` is Hermitian. -/
lemma isHermitian_hermPair {ι : Type*} [DecidableEq ι] (p q : ι) (w : ℂ) : (hermPair p q w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [hermPair, star_add, apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def, Complex.conj_conj, and_comm]
  rw [add_comm]

/-- The directions `V_ι` are Hermitian. -/
lemma isHermitian_direction (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) : (direction S ι).IsHermitian := by
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [direction, apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def, Complex.conj_ofReal, and_comm]
  · exact isHermitian_hermPair _ _ _
  · exact isHermitian_hermPair _ _ _

/-- The trace of a product as a double sum. -/
lemma trace_mul_direction (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (Z * V).trace = ∑ u, ∑ v, Z u v * V v u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- The trace of a product of two elementary Hermitian matrices. -/
lemma trace_hermPair_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p q p' q' : ι) (w w' : ℂ) :
    (hermPair p q w * hermPair p' q' w').trace =
      (if p = q' ∧ q = p' then w * w' + conj w * conj w' else 0) +
      (if p = p' ∧ q = q' then w * conj w' + conj w * w' else 0) := by
  have h : ∀ (a b a' b' : ι) (z z' : ℂ),
      (∑ i, ∑ j, (if i = a ∧ j = b then z else 0) * (if j = a' ∧ i = b' then z' else 0)) =
        if a = b' ∧ b = a' then z * z' else 0 := by
    intro a b a' b' z z'
    simp only [ite_and, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> simp_all [eq_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hermPair, add_mul, mul_add,
    Finset.sum_add_distrib, h, and_comm (a := q = q'), and_comm (a := q = p'), ite_add_zero]
  ring

private lemma trace_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (w : ℂ) (B : Matrix ι ι ℂ) :
    (Matrix.of (fun r t => if r = p ∧ t = p then w else 0) * B).trace = w * B p p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma direction_inl (S : Matrix Λ Λ ℝ) (x : Λ) (a : Fin M) :
    direction S (.inl (x, a)) =
      Matrix.of (fun r t => if r = (x, a) ∧ t = (x, a) then ((√(S x x / M) : ℝ) : ℂ) else 0) :=
  rfl

private lemma hermPair_diag_zero {ι : Type*} [DecidableEq ι] {p q : ι} (h : p ≠ q) (w : ℂ) (s : ι) :
    hermPair p q w s s = 0 := by
  have h1 : ¬ (s = p ∧ s = q) := fun h2 => h (h2.1.symm.trans h2.2)
  have h3 : ¬ (s = q ∧ s = p) := fun h2 => h (h2.2.symm.trans h2.1)
  simp [hermPair, h1, h3]

private lemma siteOff_ne (p : SiteOffIndex Λ M) : ((p.1.1, p.1.2.1) : Λ × Fin M) ≠ (p.1.1, p.1.2.2) :=
  fun h => p.2.ne (Prod.mk.inj h).2

private lemma bondPair_ne (β : BondIndex Λ) (a a' : Fin M) : ((β.1.1, a) : Λ × Fin M) ≠ (β.upper, a') :=
  fun h => bond_ne_upper β (Prod.mk.inj h).1

private lemma cross_phase (a b : ℝ) {im jm : Bool} (h : im ≠ jm) :
    ((a : ℂ) * if im then Complex.I else 1) * conj ((b : ℂ) * if jm then Complex.I else 1) +
      conj ((a : ℂ) * if im then Complex.I else 1) * ((b : ℂ) * if jm then Complex.I else 1) = 0 := by
  cases im <;> cases jm <;> simp at h ⊢

private lemma trace_site_mul_site (S : Matrix Λ Λ ℝ) (p q : SiteOffIndex Λ M) (im jm : Bool)
    (h : p = q → im ≠ jm) :
    (direction S (.inr (.inl (p, im))) * direction S (.inr (.inl (q, jm)))).trace = 0 := by
  simp only [direction]
  rw [trace_hermPair_mul]
  have h1 : ¬ (((p.1.1, p.1.2.1) : Λ × Fin M) = (q.1.1, q.1.2.2) ∧
      ((p.1.1, p.1.2.2) : Λ × Fin M) = (q.1.1, q.1.2.1)) := by
    rintro ⟨h2, h3⟩
    have h4 := p.2
    rw [(Prod.mk.inj h2).2, (Prod.mk.inj h3).2] at h4
    exact lt_asymm h4 q.2
  rw [ite_eq_right h1, zero_add]
  refine ite_eq_right_iff.mpr fun h2 => ?_
  have h3 : p = q :=
    Subtype.ext (Prod.ext (Prod.mk.inj h2.1).1 (Prod.ext (Prod.mk.inj h2.1).2 (Prod.mk.inj h2.2).2))
  have h4 := h h3
  subst q
  exact cross_phase _ _ h4

private lemma trace_site_mul_bond (S : Matrix Λ Λ ℝ) (p : SiteOffIndex Λ M) (im : Bool) (β : BondIndex Λ)
    (a a' : Fin M) (jm : Bool) :
    (direction S (.inr (.inl (p, im))) * direction S (.inr (.inr (β, a, a', jm)))).trace = 0 := by
  simp only [direction]
  rw [trace_hermPair_mul]
  have h1 : ¬ (((p.1.1, p.1.2.1) : Λ × Fin M) = (β.upper, a') ∧ ((p.1.1, p.1.2.2) : Λ × Fin M) = (β.1.1, a)) := by
    rintro ⟨h2, h3⟩
    exact bond_ne_upper β ((Prod.mk.inj h3).1.symm.trans (Prod.mk.inj h2).1)
  have h2 : ¬ (((p.1.1, p.1.2.1) : Λ × Fin M) = (β.1.1, a) ∧ ((p.1.1, p.1.2.2) : Λ × Fin M) = (β.upper, a')) := by
    rintro ⟨h2, h3⟩
    exact bond_ne_upper β ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h3).1)
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

private lemma trace_bond_mul_bond (S : Matrix Λ Λ ℝ) (β γ : BondIndex Λ) (a a' c c' : Fin M) (im jm : Bool)
    (h : β = γ → a = c → a' = c' → im ≠ jm) :
    (direction S (.inr (.inr (β, a, a', im))) * direction S (.inr (.inr (γ, c, c', jm)))).trace = 0 := by
  simp only [direction]
  rw [trace_hermPair_mul]
  have h1 : ¬ (((β.1.1, a) : Λ × Fin M) = (γ.upper, c') ∧ ((β.upper, a') : Λ × Fin M) = (γ.1.1, c)) := by
    rintro ⟨h2, h3⟩
    exact bond_not_reverse (β := β) (γ := γ) (Prod.mk.inj h3).1.symm (Prod.mk.inj h2).1.symm
  rw [ite_eq_right h1, zero_add]
  refine ite_eq_right_iff.mpr fun h2 => ?_
  have h3 : γ = β := bond_eq_of_endpoints (Prod.mk.inj h2.1).1.symm (Prod.mk.inj h2.2).1.symm
  have h4 := h h3.symm (Prod.mk.inj h2.1).2 (Prod.mk.inj h2.2).2
  subst γ
  exact cross_phase _ _ h4

private lemma trace_diag_mul_direction (S : Matrix Λ Λ ℝ) (x : Λ) (a : Fin M) (κ : CubeDirection Λ M)
    (h : .inl (x, a) ≠ κ) : (direction S (.inl (x, a)) * direction S κ).trace = 0 := by
  rw [direction_inl, trace_diag_mul]
  rcases κ with ⟨y, c⟩ | ⟨p, im⟩ | ⟨β, c, c', im⟩
  · have h1 : ((x, a) : Λ × Fin M) ≠ (y, c) := fun h2 => h (by rw [h2])
    simp only [direction, and_self, ite_eq_right h1, mul_zero]
  · simp only [direction]
    rw [hermPair_diag_zero (siteOff_ne p), mul_zero]
  · simp only [direction]
    rw [hermPair_diag_zero (bondPair_ne β c c'), mul_zero]

/-- Different directions are orthogonal for the trace pairing. -/
lemma trace_direction_mul_direction (S : Matrix Λ Λ ℝ) (ι κ : CubeDirection Λ M) (h : ι ≠ κ) :
    (direction S ι * direction S κ).trace = 0 := by
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · exact trace_diag_mul_direction S x a κ h
  · rcases κ with ⟨y, c⟩ | ⟨q, jm⟩ | ⟨γ, c, c', jm⟩
    · rw [Matrix.trace_mul_comm]
      exact trace_diag_mul_direction S y c _ h.symm
    · exact trace_site_mul_site S p q im jm fun h1 h2 => h (by rw [h1, h2])
    · exact trace_site_mul_bond S p im γ c c' jm
  · rcases κ with ⟨y, c⟩ | ⟨q, jm⟩ | ⟨γ, c, c', jm⟩
    · rw [Matrix.trace_mul_comm]
      exact trace_diag_mul_direction S y c _ h.symm
    · rw [Matrix.trace_mul_comm]
      exact trace_site_mul_bond S q jm β a a' im
    · exact trace_bond_mul_bond S β γ a a' c c' im jm fun h1 h2 h3 h4 => h (by rw [h1, h2, h3, h4])

private lemma hsNorm_hermPair_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι} (h : p ≠ q) (w : ℂ) :
    hsNorm (hermPair p q w) ^ 2 = 2 * ‖w‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Complex.ofReal_injective
  have h1 : (∑ i, ∑ j, (‖hermPair p q w i j‖ : ℂ) ^ 2) = (hermPair p q w * hermPair p q w).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← (isHermitian_hermPair p q w).apply j i, Complex.star_def, Complex.mul_conj']
  push_cast
  rw [h1, trace_hermPair_mul]
  have h2 : q ≠ p := h.symm
  simp only [h, h2, and_self, ite_true, ite_false, zero_add]
  rw [mul_comm (conj w) w, Complex.mul_conj']
  ring

/-- `‖V_ι‖²_HS ≤ M⁻¹` for a matrix with entries in `[0, 1]`. -/
lemma hsNorm_direction_sq (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y ≤ 1)
    (ι : CubeDirection Λ M) : hsNorm (direction S ι) ^ 2 ≤ (M : ℝ)⁻¹ := by
  have hle : ∀ x y : Λ, S x y / M ≤ (M : ℝ)⁻¹ := by
    intro x y
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hS1 x y)
  have hoff : ∀ (x y : Λ) (im : Bool),
      2 * ‖((√(S x y / (2 * M)) : ℝ) : ℂ) * if im then Complex.I else 1‖ ^ 2 ≤ (M : ℝ)⁻¹ := by
    intro x y im
    have h1 : ‖(if im then Complex.I else 1 : ℂ)‖ = 1 := by cases im <;> simp
    rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (hS x y) (by positivity))]
    refine le_of_eq_of_le ?_ (hle x y)
    ring
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have h1 : ∀ r t : Λ × Fin M, ‖direction S (.inl (x, a)) r t‖ ^ 2 =
        if r = (x, a) then if t = (x, a) then S x x / M else 0 else 0 := by
      intro r t
      simp only [direction, ← ite_and]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hS x x) (Nat.cast_nonneg M))]
      · simp
    simp only [h1, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hle x x
  · simp only [direction]
    rw [hsNorm_hermPair_sq (siteOff_ne p)]
    exact hoff _ _ _
  · simp only [direction]
    rw [hsNorm_hermPair_sq (bondPair_ne β a a')]
    exact hoff _ _ _

/-- `∑_b S_b = S` when the off-diagonal entries of `S` are the conductances. -/
lemma sum_rootMatrix (c : Cond) (S : Matrix Λ Λ ℝ)
    (hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1) : ∑ b : Root Λ, rootMatrix S b = S := by
  ext x y
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  by_cases hxy : x = y
  · subst y
    have h1 : ∀ β : BondIndex Λ, rootMatrix S (.inr β) x x = 0 := by
      intro β
      refine ite_eq_right ?_
      rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
      · exact bond_ne_upper β (h2.symm.trans h3)
      · exact bond_ne_upper β (h3.symm.trans h2)
    simp only [h1, Finset.sum_const_zero, add_zero]
    simp only [rootMatrix, and_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∀ z : Λ, rootMatrix S (.inl z) x y = 0 := by
    intro z
    refine ite_eq_right ?_
    rintro ⟨h2, h3⟩
    exact hxy (h2.trans h3.symm)
  simp only [h1, Finset.sum_const_zero, zero_add]
  by_cases h0 : S x y = 0
  · rw [h0]
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [rootMatrix, h0, ite_self]
  have hb : ∃ β : BondIndex Λ, (x = β.1.1 ∧ y = β.upper) ∨ (x = β.upper ∧ y = β.1.1) := by
    rw [hbond x y hxy, Cond.bond] at h0
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    by_cases h2 : y.1 = x.1 + coordVec j
    · exact ⟨⟨(x, j), h2 ▸ y.2⟩, Or.inl ⟨rfl, Subtype.ext h2⟩⟩
    by_cases h3 : x.1 = y.1 + coordVec j
    · exact ⟨⟨(y, j), h3 ▸ x.2⟩, Or.inr ⟨Subtype.ext h3, rfl⟩⟩
    simp [h2, h3] at hj
  obtain ⟨β, hβ⟩ := hb
  rw [Finset.sum_eq_single β]
  · exact ite_eq_left hβ
  · intro γ _ hγ
    refine ite_eq_right fun hγ' => hγ ?_
    rcases hβ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hγ' with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact bond_eq_of_endpoints (b1.symm.trans a1) (b2.symm.trans a2)
    · exact (bond_not_reverse (β := β) (γ := γ) (b2.symm.trans a2) (b1.symm.trans a1)).elim
    · exact (bond_not_reverse (β := β) (γ := γ) (b1.symm.trans a1) (b2.symm.trans a2)).elim
    · exact bond_eq_of_endpoints (b2.symm.trans a2) (b1.symm.trans a1)
  · simp

end QD.Lib.Direction
