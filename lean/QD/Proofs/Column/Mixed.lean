module

public import QD.Defs.M1.Lattice
public import QD.Defs.M2.Displacement
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import QD.Lib.Box
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 8.19: the mixed splits

Source: (Steps 2 and 3): the pointwise cut of the two legs, the partition of the middle box,
and the factorization of the triple sum.
-/

public section

open scoped Matrix

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The squared displacement monomial divided by `r^{2|k|}`. -/
noncomputable abbrev leg (r : ℝ) (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) : ℝ :=
  (displacementMonomial k d : ℝ) ^ 2 / (r ^ multiIndexAbs k) ^ 2

lemma leg_nonneg (r : ℝ) (k : Fin 3 → ℕ) (d : Fin 3 → ℤ) : 0 ≤ leg r k d :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma leg_le (r : ℝ) (k : Fin 3 → ℕ) (x y : Fin 3 → ℤ) :
    leg r k (x - y) ≤ (((supDist x y : ℕ) : ℝ) / r) ^ (2 * multiIndexAbs k) := by
  have h : |(displacementMonomial k (x - y) : ℝ)| ≤ ((supDist x y : ℕ) : ℝ) ^ multiIndexAbs k := by
    unfold displacementMonomial multiIndexAbs
    push_cast
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow, Pi.sub_apply, Int.cast_sub]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    have h1 : (x i - y i).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have h2 : (((x i - y i).natAbs : ℕ) : ℝ) ≤ supDist x y := by exact_mod_cast h1
    rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at h2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  unfold leg
  rw [div_pow, pow_mul' (((supDist x y : ℕ) : ℝ)), pow_mul' r]
  exact div_le_div_of_nonneg_right h2 (sq_nonneg _)

/-- A far leg of order `|k| < q` is paid for by one coordinate at the full order `q`. -/
lemma leg_far {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) {k : Fin 3 → ℕ} {q m : ℕ} (hq : multiIndexAbs k + m = q)
    (hm : 1 ≤ m) (x y : Fin 3 → ℤ) (hfar : r / c < ((supDist x y : ℕ) : ℝ)) :
    leg r k (x - y) ≤ c ^ 2 * ∑ i : Fin 3, leg r (Pi.single i q) (x - y) := by
  set t : ℝ := ((supDist x y : ℕ) : ℝ) / r with ht
  have hct : 1 ≤ c * t := by
    rw [ht, mul_div_assoc', le_div_iff₀ hr, one_mul]
    rw [div_lt_iff₀ hc] at hfar
    linarith
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i - y i).natAbs
  have hsum : ∀ i : Fin 3, ∑ j, (Pi.single i q : Fin 3 → ℕ) j = q := fun i => by simp
  have hfull : leg r (Pi.single i q) (x - y) = t ^ (2 * q) := by
    have h1 : displacementMonomial (Pi.single i q) (x - y) = (x i - y i) ^ q := by
      unfold displacementMonomial
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have h2 : (((x i - y i : ℤ)) : ℝ) ^ 2 = ((supDist x y : ℕ) : ℝ) ^ 2 := by
      have h3 : supDist x y = (x i - y i).natAbs := hi
      rw [h3, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    unfold leg multiIndexAbs
    rw [h1, hsum, ht, div_pow, Int.cast_pow, ← pow_mul, pow_mul' _ q 2, h2, ← pow_mul, ← pow_mul, mul_comm q 2]
  refine (leg_le r k x y).trans ?_
  rw [← ht]
  have h1 : t ^ (2 * multiIndexAbs k) ≤ c ^ 2 * t ^ (2 * q) := by
    have e : c ^ 2 * t ^ (2 * q) = t ^ (2 * multiIndexAbs k) * ((c * t) ^ (2 * m) * (c ^ 2 / c ^ (2 * m))) := by
      rw [← hq, mul_pow, mul_add, pow_add]
      have := (pow_pos hc (2 * m)).ne'
      field_simp
    rw [e]
    refine le_mul_of_one_le_right (pow_nonneg ht0 _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hct) ?_)
    rw [one_le_div₀ (pow_pos hc _)]
    exact pow_le_pow_of_le_one hc.le hc1 (by omega)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← hfull]
  exact Finset.single_le_sum (f := fun i => leg r (Pi.single i q) (x - y)) (fun _ _ => leg_nonneg _ _ _)
    (Finset.mem_univ i)

/-- The three parts of one term of `Ψ(k₁, 0, k₃)`. -/
lemma legs_cut {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) {k₁ k₃ : Fin 3 → ℕ} {q : ℕ}
    (hq : multiIndexAbs k₁ + multiIndexAbs k₃ = q) (h1 : 1 ≤ multiIndexAbs k₁) (h3 : 1 ≤ multiIndexAbs k₃)
    (x y y' x₀ : Fin 3 → ℤ) (hyy : supDist y y' ≤ 1) :
    leg r k₁ (x - y) * leg r k₃ (y' - x₀) ≤
      c ^ 2 * (∑ i : Fin 3, leg r (Pi.single i q) (x - y) * leg r k₃ (y' - x₀)) +
      c ^ 2 * (∑ i : Fin 3, leg r k₁ (x - y) * leg r (Pi.single i q) (y' - x₀)) +
      c ^ 2 * leg r k₃ (y' - x₀) +
      (if (supDist x x₀ : ℝ) ≤ 2 * r / c + 1 ∧ (supDist y x₀ : ℝ) ≤ 2 * r / c + 1 ∧ c * r < (supDist x y : ℝ)
        then (c ^ (2 * q))⁻¹ else 0) := by
  have hA : 0 ≤ c ^ 2 * (∑ i : Fin 3, leg r (Pi.single i q) (x - y) * leg r k₃ (y' - x₀)) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (leg_nonneg _ _ _) (leg_nonneg _ _ _))
  have hB : 0 ≤ c ^ 2 * (∑ i : Fin 3, leg r k₁ (x - y) * leg r (Pi.single i q) (y' - x₀)) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (leg_nonneg _ _ _) (leg_nonneg _ _ _))
  have hC : 0 ≤ c ^ 2 * leg r k₃ (y' - x₀) := mul_nonneg (sq_nonneg _) (leg_nonneg _ _ _)
  have hD : (0 : ℝ) ≤ if (supDist x x₀ : ℝ) ≤ 2 * r / c + 1 ∧ (supDist y x₀ : ℝ) ≤ 2 * r / c + 1 ∧
      c * r < (supDist x y : ℝ) then (c ^ (2 * q))⁻¹ else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  rcases lt_or_ge (r / c) (supDist x y : ℝ) with hfar | hnear
  · have h := mul_le_mul_of_nonneg_right (leg_far hr hc hc1 hq h3 x y hfar) (leg_nonneg r k₃ (y' - x₀))
    rw [mul_assoc, Finset.sum_mul] at h
    linarith
  rcases lt_or_ge (r / c) (supDist y' x₀ : ℝ) with hfar' | hnear'
  · have h := mul_le_mul_of_nonneg_left (leg_far hr hc hc1 (by omega : multiIndexAbs k₃ + multiIndexAbs k₁ = q) h1
      y' x₀ hfar') (leg_nonneg r k₁ (x - y))
    rw [mul_left_comm, Finset.mul_sum] at h
    linarith
  rcases le_or_gt (supDist x y : ℝ) (c * r) with hsmall | hbig
  · have h : leg r k₁ (x - y) ≤ c ^ 2 := by
      refine (leg_le r k₁ x y).trans ?_
      have h4 : (supDist x y : ℝ) / r ≤ c := (div_le_iff₀ hr).2 hsmall
      exact (pow_le_pow_left₀ (by positivity) h4 _).trans (pow_le_pow_of_le_one hc.le hc1 (by omega))
    have := mul_le_mul_of_nonneg_right h (leg_nonneg r k₃ (y' - x₀))
    linarith
  · have hinv : 1 ≤ 1 / c := by rwa [one_le_div₀ hc]
    have hleg : ∀ (k : Fin 3 → ℕ) (a b : Fin 3 → ℤ), (supDist a b : ℝ) ≤ r / c →
        leg r k (a - b) ≤ (1 / c) ^ (2 * multiIndexAbs k) := by
      intro k a b hab
      refine (leg_le r k a b).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [div_le_iff₀ hr, one_div_mul_eq_div]
      exact hab
    have hprod := mul_le_mul (hleg k₁ x y hnear) (hleg k₃ y' x₀ hnear') (leg_nonneg _ _ _) (by positivity)
    rw [← pow_add, ← mul_add, hq, one_div, inv_pow] at hprod
    have hyx : (supDist y x₀ : ℝ) ≤ 1 + r / c := by
      have h5 : supDist y x₀ ≤ supDist y y' + supDist y' x₀ := QD.Lib.Walk.supDist_triangle y y' x₀
      have h6 : (supDist y x₀ : ℝ) ≤ supDist y y' + supDist y' x₀ := by exact_mod_cast h5
      have h7 : (supDist y y' : ℝ) ≤ 1 := by exact_mod_cast hyy
      linarith
    have hxx : (supDist x x₀ : ℝ) ≤ 2 * r / c + 1 := by
      have h5 : supDist x x₀ ≤ supDist x y + supDist y x₀ := QD.Lib.Walk.supDist_triangle x y x₀
      have h6 : (supDist x x₀ : ℝ) ≤ supDist x y + supDist y x₀ := by exact_mod_cast h5
      have e : 2 * r / c + 1 = r / c + (1 + r / c) := by ring
      rw [e]
      linarith
    have hyx' : (supDist y x₀ : ℝ) ≤ 2 * r / c + 1 := by
      have e : 2 * r / c + 1 = r / c + (1 + r / c) := by ring
      have : 0 ≤ r / c := by positivity
      rw [e]
      linarith
    rw [ite_eq_left ⟨hxx, hyx', hbig⟩]
    linarith

/-- The triple sum `∑ μ_x X_{xy} S_{yy'} p_{y'} F(x,y) G(y')` factored through the first leg and the last leg. -/
lemma sum_factor (S : Matrix Λ Λ ℝ) (hSsymm : ∀ x y, S x y = S y x) (hSnn : ∀ x y, 0 ≤ S x y)
    (X F : Λ → Λ → ℝ) (g p G : Λ → ℝ) (hp : ∀ x, 0 ≤ p x) (hG : ∀ x, 0 ≤ G x) {B₁ B₃ : ℝ} (hB₁ : 0 ≤ B₁)
    (hx : ∀ y, ∑ x, (S *ᵥ g) x * X x y * F x y ≤ B₁ * g y) (hlast : ∑ y, (S *ᵥ g) y * p y * G y ≤ B₃) :
    ∑ x, ∑ y, ∑ y', (S *ᵥ g) x * X x y * S y y' * p y' * F x y * G y' ≤ B₁ * B₃ := by
  have e : ∑ x, ∑ y, ∑ y', (S *ᵥ g) x * X x y * S y y' * p y' * F x y * G y' =
      ∑ y, (∑ x, (S *ᵥ g) x * X x y * F x y) * ∑ y', S y y' * (p y' * G y') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y' _ => by ring
  have e2 : ∑ y, g y * ∑ y', S y y' * (p y' * G y') = ∑ y, (S *ᵥ g) y * p y * G y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by rw [hSsymm y' y]; ring
  rw [e]
  have h1 : ∑ y, (∑ x, (S *ᵥ g) x * X x y * F x y) * ∑ y', S y y' * (p y' * G y') ≤
      ∑ y, B₁ * g y * ∑ y', S y y' * (p y' * G y') :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hx y)
      (Finset.sum_nonneg fun y' _ => mul_nonneg (hSnn _ _) (mul_nonneg (hp _) (hG _)))
  refine h1.trans ?_
  simp only [mul_assoc B₁]
  rw [← Finset.mul_sum, e2]
  exact mul_le_mul_of_nonneg_left hlast hB₁

/-- The middle part of Step 2: the sites near `x₀` are cut into boxes of side about `c r / 4`, and two sites further apart than
`c r` lie in boxes at distance at least `c r / 2`. -/
lemma sum_far_pairs_le (hΛ : IsBox Λ) (x₀ : Λ) {r c Mb : ℝ} (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) (hr1 : 1 ≤ r)
    (hMb : 0 ≤ Mb) (X : Λ → Λ → ℝ) (hX : ∀ x y, 0 ≤ X x y) (a b : Λ → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (A : Finset Λ) (hA : ∀ x : Λ, x ∈ A ↔ (supDist x.1 x₀.1 : ℝ) ≤ 2 * r / c + 1)
    (hbox : ∀ Q Q' : Finset (Fin 3 → ℤ), IsBox Q → IsBox Q' → Q ⊆ Λ → Q' ⊆ Λ →
      (∀ x ∈ Q, ∀ y ∈ Q', c * r / 2 ≤ (supDist x y : ℝ)) →
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q'),
          a x * X x y * b y ≤
        √(∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), a x ^ 2) * Mb *
          √(∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q'), b y ^ 2)) :
    ∑ x ∈ A, ∑ y ∈ A, (if c * r < (supDist x.1 y.1 : ℝ) then a x * X x y * b y else 0) ≤
      (25 / c ^ 2) ^ 6 * (√(∑ x ∈ A, a x ^ 2) * Mb * √(∑ y, b y ^ 2)) := by
  set R : ℤ := ⌊2 * r / c + 1⌋ with hR
  set s : ℕ := ⌊c * r / 4⌋₊ with hs
  set m : ℤ := (s : ℤ) + 1 with hm
  have hm0 : 0 < m := by omega
  have hsle : (s : ℝ) ≤ c * r / 4 := Nat.floor_le (by positivity)
  have hslt : c * r / 4 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrc : 1 ≤ r / c := by
    rw [one_le_div₀ hc]
    linarith
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 (by positivity)
  have hRle : (R : ℝ) ≤ 3 * (r / c) := by
    refine (Int.floor_le _).trans ?_
    have e : 2 * r / c + 1 = 2 * (r / c) + 1 := by ring
    rw [e]
    linarith
  have hmemA : ∀ x : Λ, x ∈ A ↔ ∀ i, (x.1 i - x₀.1 i).natAbs ≤ R := by
    intro x
    rw [hA]
    have h1 : (supDist x.1 x₀.1 : ℝ) ≤ 2 * r / c + 1 ↔ (supDist x.1 x₀.1 : ℤ) ≤ R := by
      rw [hR, Int.le_floor, Int.cast_natCast]
    rw [h1]
    constructor
    · intro h i
      have h2 : (x.1 i - x₀.1 i).natAbs ≤ supDist x.1 x₀.1 :=
        Finset.le_sup (f := fun i => (x.1 i - x₀.1 i).natAbs) (Finset.mem_univ i)
      omega
    · intro h
      have h2 : supDist x.1 x₀.1 ≤ R.toNat := Finset.sup_le fun i _ => by
        have := h i
        omega
      omega
  set cls : Λ → (Fin 3 → ℤ) := fun x i => (x.1 i - x₀.1 i + R) / m with hcls
  set J : Finset (Fin 3 → ℤ) := A.image cls with hJ
  set N : ℤ := 2 * R / m with hN
  have hN0 : 0 ≤ N := Int.ediv_nonneg (by omega) hm0.le
  have hJsub : J ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc 0 N := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := (hmemA x).1 hx i
    rw [Finset.mem_Icc]
    exact ⟨Int.ediv_nonneg (by omega) hm0.le, Int.ediv_le_ediv hm0 (by omega)⟩
  have hJcard : (J.card : ℝ) ≤ (25 / c ^ 2) ^ 3 := by
    have h1 := Finset.card_le_card hJsub
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, sub_zero] at h1
    have h2 : (((N + 1).toNat : ℕ) : ℝ) = (N : ℝ) + 1 := by
      have : ((N + 1).toNat : ℤ) = N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h3 : (N : ℝ) ≤ 24 / c ^ 2 := by
      have h4 : N * m ≤ 2 * R := Int.ediv_mul_le _ hm0.ne'
      have h5 : (N : ℝ) * ((s : ℝ) + 1) ≤ 2 * (R : ℝ) := by
        have h6 : ((N * m : ℤ) : ℝ) ≤ ((2 * R : ℤ) : ℝ) := Int.cast_le.2 h4
        rw [hm] at h6
        push_cast at h6
        exact h6
      have h7 : (N : ℝ) * (c * r / 4) ≤ 6 * (r / c) :=
        (mul_le_mul_of_nonneg_left hslt.le (by exact_mod_cast hN0)).trans (h5.trans (by linarith))
      rw [le_div_iff₀ (pow_pos hc 2)]
      have h8 : (N : ℝ) * c ^ 2 * (r / c) ≤ 24 * (r / c) := by
        have e : (N : ℝ) * c ^ 2 * (r / c) = 4 * ((N : ℝ) * (c * r / 4)) := by
          field_simp
        rw [e]
        linarith
      exact le_of_mul_le_mul_right h8 (by positivity)
    have h9 : (N : ℝ) + 1 ≤ 25 / c ^ 2 := by
      have h10 : 1 ≤ 1 / c ^ 2 := by
        rw [one_le_div₀ (pow_pos hc 2)]
        exact pow_le_one₀ hc.le hc1
      have e : (25 : ℝ) / c ^ 2 = 24 / c ^ 2 + 1 / c ^ 2 := by ring
      rw [e]
      linarith
    have h11 : (J.card : ℝ) ≤ (((N + 1).toNat : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
    rw [h2] at h11
    have h12 : (0 : ℝ) ≤ (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ N := by exact_mod_cast hN0
      linarith
    exact h11.trans (pow_le_pow_left₀ h12 h9 3)
  set B : ℝ := √(∑ x ∈ A, a x ^ 2) * Mb * √(∑ y, b y ^ 2) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMb) (Real.sqrt_nonneg _)
  have hpair : ∀ j ∈ J, ∀ l ∈ J,
      ∑ x ∈ A.filter (fun x => cls x = j), ∑ y ∈ A.filter (fun y => cls y = l),
        (if c * r < (supDist x.1 y.1 : ℝ) then a x * X x y * b y else 0) ≤ B := by
    intro j _ l _
    by_cases hex : ∃ x ∈ A.filter (fun x => cls x = j), ∃ y ∈ A.filter (fun y => cls y = l),
        c * r < (supDist x.1 y.1 : ℝ)
    swap
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_)) hB0
      rw [ite_eq_right]
      exact fun h => hex ⟨x, hx, y, hy, h⟩
    obtain ⟨x1, hx1, y1, hy1, hfar⟩ := hex
    obtain ⟨lo, hi, -, hΛbox⟩ := hΛ
    set blo : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun j i => x₀.1 i - R + j i * m with hblo
    set Qf : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) := fun j =>
      box (lo ⊔ ((fun i => x₀.1 i - R) ⊔ blo j)) (hi ⊓ ((fun i => x₀.1 i + R) ⊓ fun i => blo j i + s)) with hQf
    have hQmem : ∀ (j : Fin 3 → ℤ) (z : Fin 3 → ℤ), z ∈ Qf j ↔
        z ∈ Λ ∧ (∀ i, x₀.1 i - R ≤ z i ∧ z i ≤ x₀.1 i + R) ∧ ∀ i, blo j i ≤ z i ∧ z i ≤ blo j i + s := by
      intro j z
      have hmemΛ : z ∈ Λ ↔ ∀ i, lo i ≤ z i ∧ z i ≤ hi i := by rw [← QD.Lib.Box.mem_box_iff, ← hΛbox]
      rw [hQf, QD.Lib.Box.mem_box_iff, hmemΛ]
      simp only [Pi.sup_apply, Pi.inf_apply, sup_le_iff, le_inf_iff]
      constructor
      · intro h
        exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2.1, (h i).2.2.1⟩,
          fun i => ⟨(h i).1.2.2, (h i).2.2.2⟩⟩
      · rintro ⟨h1, h2, h3⟩ i
        exact ⟨⟨(h1 i).1, (h2 i).1, (h3 i).1⟩, (h1 i).2, (h2 i).2, (h3 i).2⟩
    have hQsub : ∀ j, Qf j ⊆ Λ := fun j z hz => ((hQmem j z).1 hz).1
    have hcl : ∀ (j : Fin 3 → ℤ) (x : Λ), x ∈ A.filter (fun x => cls x = j) ↔ x.1 ∈ Qf j := by
      intro j x
      rw [Finset.mem_filter, hQmem, hmemA]
      have key : cls x = j ↔ ∀ i, blo j i ≤ x.1 i ∧ x.1 i ≤ blo j i + s := by
        rw [funext_iff]
        refine forall_congr' fun i => ?_
        simp only [hcls, hblo]
        rw [Int.ediv_eq_iff_of_pos hm0]
        omega
      rw [key]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x.2, fun i => by have := h1 i; omega, h2⟩
      · rintro ⟨-, h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, h2⟩
    have hfil : ∀ j, A.filter (fun x => cls x = j) = Finset.univ.filter (fun x : Λ => x.1 ∈ Qf j) := by
      intro j
      ext x
      rw [hcl, Finset.mem_filter]
      simp
    have hQbox : ∀ j (z : Λ), z.1 ∈ Qf j → IsBox (Qf j) := by
      intro j z hz
      refine ⟨_, _, ?_, rfl⟩
      rw [hQf, QD.Lib.Box.mem_box_iff] at hz
      exact fun i => (hz i).1.trans (hz i).2
    have hdiam : ∀ j, ∀ u ∈ Qf j, ∀ v ∈ Qf j, supDist u v ≤ s := by
      intro j u hu v hv
      refine Finset.sup_le fun i _ => ?_
      have h1 := ((hQmem j u).1 hu).2.2 i
      have h2 := ((hQmem j v).1 hv).2.2 i
      omega
    have hx1' := (hcl j x1).1 hx1
    have hy1' := (hcl l y1).1 hy1
    have hsep : ∀ u ∈ Qf j, ∀ v ∈ Qf l, c * r / 2 ≤ (supDist u v : ℝ) := by
      intro u hu v hv
      have h1 := QD.Lib.Walk.supDist_triangle x1.1 u y1.1
      have h2 := QD.Lib.Walk.supDist_triangle u v y1.1
      have h3 := hdiam j _ hx1' u hu
      have h4 := hdiam l v hv _ hy1'
      have h5 : supDist x1.1 y1.1 ≤ s + supDist u v + s := by omega
      have h6 : (supDist x1.1 y1.1 : ℝ) ≤ s + supDist u v + s := by exact_mod_cast h5
      linarith
    have h := hbox (Qf j) (Qf l) (hQbox j x1 hx1') (hQbox l y1 hy1') (hQsub j) (hQsub l) hsep
    rw [← hfil j, ← hfil l] at h
    have h1 : ∑ x ∈ A.filter (fun x => cls x = j), ∑ y ∈ A.filter (fun y => cls y = l),
        (if c * r < (supDist x.1 y.1 : ℝ) then a x * X x y * b y else 0) ≤
        ∑ x ∈ A.filter (fun x => cls x = j), ∑ y ∈ A.filter (fun y => cls y = l), a x * X x y * b y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (ha _) (hX _ _)) (hb _)
    refine h1.trans (h.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hMb) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hMb)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hfib : ∀ f : Λ → ℝ, ∑ x ∈ A, f x = ∑ j ∈ J, ∑ x ∈ A.filter (fun x => cls x = j), f x := fun f =>
    (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem cls hx) f).symm
  have hsplit : ∑ x ∈ A, ∑ y ∈ A, (if c * r < (supDist x.1 y.1 : ℝ) then a x * X x y * b y else 0) =
      ∑ j ∈ J, ∑ l ∈ J, ∑ x ∈ A.filter (fun x => cls x = j), ∑ y ∈ A.filter (fun y => cls y = l),
        (if c * r < (supDist x.1 y.1 : ℝ) then a x * X x y * b y else 0) := by
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm (s := J)]
    exact Finset.sum_congr rfl fun x _ => hfib _
  rw [hsplit]
  refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hpair j hj l hl).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hB0
  have h := mul_le_mul hJcard hJcard (Nat.cast_nonneg _) (by positivity)
  rwa [← pow_add] at h

end QD.Column
