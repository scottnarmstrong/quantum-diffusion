module

public import QD.Defs.M1.Lattice
public import QD.Lib.Box
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Library: the Poincaré inequality on a box of sites, with unit weights

`box_poincare`: `∑_{x ∈ Q} ‖F x - F̄_Q‖² ≤ 3 N² ∑_k boxSq F lo hi k` for a box `Q = box lo hi` with sides at most `N`, where
`boxSq F lo hi k` is the sum of the squared increments of `F` over the bonds of `Q` in the direction `k`.
-/

@[expose] public section

namespace QD.Lib.BoxPoincare

open QD.Lib.Box

variable (F : (Fin 3 → ℤ) → ℂ) (lo hi : Fin 3 → ℤ)

/-- The square of the increment of `F` along the bond `{z, z + e_k}`. -/
noncomputable def bondSq (k : Fin 3) (z : Fin 3 → ℤ) : ℝ :=
  ‖F (z + Pi.single k 1) - F z‖ ^ 2

lemma bondSq_nonneg (k : Fin 3) (z : Fin 3 → ℤ) : 0 ≤ bondSq F k z :=
  sq_nonneg _

lemma update_add_one (x : Fin 3 → ℤ) (k : Fin 3) (t : ℤ) :
    Function.update x k (t + 1) = Function.update x k t + Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

lemma sq_sub_le_interval (φ : ℤ → ℂ) {l h a b : ℤ} {N : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h)
    (hN : (h : ℝ) - l ≤ N) :
    ‖φ b - φ a‖ ^ 2 ≤ N * ∑ t ∈ Finset.Ico l h, ‖φ (t + 1) - φ t‖ ^ 2 := by
  have tele : ∑ t ∈ Finset.Ico a b, (φ (t + 1) - φ t) = φ b - φ a := by
    induction b, hab using Int.leInduction with
    | base => simp
    | succ b hab ih =>
      have e : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [e, Finset.sum_insert (by simp), ih (by omega)]
      ring
  have hcard : ((Finset.Ico a b).card : ℝ) ≤ N := by
    have h1 : ((Finset.Ico a b).card : ℤ) ≤ h - l := by
      rw [Int.card_Ico]
      omega
    have h2 : (((Finset.Ico a b).card : ℤ) : ℝ) ≤ ((h - l : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at h2
    exact h2.trans hN
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hcard
  calc ‖φ b - φ a‖ ^ 2 = ‖∑ t ∈ Finset.Ico a b, (φ (t + 1) - φ t)‖ ^ 2 := by rw [tele]
    _ ≤ (∑ t ∈ Finset.Ico a b, ‖φ (t + 1) - φ t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.Ico a b).card * ∑ t ∈ Finset.Ico a b, ‖φ (t + 1) - φ t‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ t ∈ Finset.Ico l h, ‖φ (t + 1) - φ t‖ ^ 2 := by
      refine mul_le_mul hcard ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN0
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hla hbh) fun _ _ _ => sq_nonneg _

/-- The energy of the coordinate line through `x` in the direction `k`. -/
noncomputable def lineSq (k : Fin 3) (x : Fin 3 → ℤ) : ℝ :=
  ∑ t ∈ Finset.Ico (lo k) (hi k), bondSq F k (Function.update x k t)

lemma sq_sub_update_le {N : ℝ} (k : Fin 3) (x : Fin 3 → ℤ) (b : ℤ) (hx : lo k ≤ x k ∧ x k ≤ hi k)
    (hb : lo k ≤ b ∧ b ≤ hi k) (hN : (hi k : ℝ) - lo k ≤ N) :
    ‖F x - F (Function.update x k b)‖ ^ 2 ≤ N * lineSq F lo hi k x := by
  have hline : lineSq F lo hi k x = ∑ t ∈ Finset.Ico (lo k) (hi k),
      ‖F (Function.update x k (t + 1)) - F (Function.update x k t)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [bondSq, update_add_one]
  have hx' : F x = F (Function.update x k (x k)) := by rw [Function.update_eq_self]
  rw [hline, hx']
  rcases le_total (x k) b with h | h
  · rw [norm_sub_rev]
    exact sq_sub_le_interval (fun t => F (Function.update x k t)) hx.1 h hb.2 hN
  · exact sq_sub_le_interval (fun t => F (Function.update x k t)) hb.1 h hx.2 hN

/-- The energy of the bonds of the box in the direction `k`. -/
noncomputable def boxSq (k : Fin 3) : ℝ :=
  ∑ z ∈ box lo hi, if z k < hi k then bondSq F k z else 0

lemma update_mem_box {x : Fin 3 → ℤ} (hx : x ∈ box lo hi) (k : Fin 3) {t : ℤ} (ht : lo k ≤ t ∧ t ≤ hi k) :
    Function.update x k t ∈ box lo hi := by
  rw [mem_box_iff] at hx ⊢
  intro i
  by_cases h : i = k
  · subst h
    simpa using ht
  · simpa [h] using hx i

lemma sum_lineSq_le {N : ℝ} (k : Fin 3) (hN : (hi k : ℝ) - lo k + 1 ≤ N) (hle : lo k ≤ hi k) :
    ∑ x ∈ box lo hi, lineSq F lo hi k x ≤ N * boxSq F lo hi k := by
  set ψ : (Fin 3 → ℤ) → ℝ := fun z => if z k < hi k then bondSq F k z else 0 with hψ
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => by
    simp only [hψ]
    split_ifs
    exacts [bondSq_nonneg F k z, le_rfl]
  have hline : ∀ x, lineSq F lo hi k x = ∑ t ∈ Finset.Icc (lo k) (hi k), ψ (Function.update x k t) := by
    intro x
    have e : Finset.Ico (lo k) (hi k) = (Finset.Icc (lo k) (hi k)).filter (fun t => t < hi k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [lineSq, e, Finset.sum_filter]
    simp [hψ]
  have hswap : ∑ x ∈ box lo hi, ∑ t ∈ Finset.Icc (lo k) (hi k), ψ (Function.update x k t) =
      ∑ x ∈ box lo hi, ∑ _t ∈ Finset.Icc (lo k) (hi k), ψ x := by
    rw [← Finset.sum_product', ← Finset.sum_product' (f := fun x _ => ψ x)]
    have hmem : ∀ p ∈ box lo hi ×ˢ Finset.Icc (lo k) (hi k),
        (Function.update p.1 k p.2, p.1 k) ∈ box lo hi ×ˢ Finset.Icc (lo k) (hi k) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨update_mem_box lo hi hp.1 k hp.2, (mem_box_iff lo hi _).1 hp.1 k⟩
    have hinv : ∀ p : (Fin 3 → ℤ) × ℤ,
        (Function.update (Function.update p.1 k p.2) k (p.1 k), Function.update p.1 k p.2 k) = p := by
      intro p
      simp
    exact Finset.sum_nbij' (fun p => (Function.update p.1 k p.2, p.1 k))
      (fun p => (Function.update p.1 k p.2, p.1 k)) hmem hmem (fun p _ => hinv p) (fun p _ => hinv p)
      (fun _ _ => rfl)
  have hcard : ((Finset.Icc (lo k) (hi k)).card : ℝ) ≤ N := by
    have h1 : ((Finset.Icc (lo k) (hi k)).card : ℤ) = hi k - lo k + 1 := by
      rw [Int.card_Icc]
      omega
    have h2 : (((Finset.Icc (lo k) (hi k)).card : ℤ) : ℝ) = ((hi k - lo k + 1 : ℤ) : ℝ) := by rw [h1]
    push_cast at h2
    rw [h2]
    exact hN
  simp_rw [hline]
  rw [hswap]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun z _ => hψ0 z)

/-- Exchanging the coordinates in `s` of the two points of a pair preserves sums over pairs of points of a box. -/
lemma sum_pairs_swap (s : Finset (Fin 3)) (D : (Fin 3 → ℤ) → ℝ) :
    ∑ x ∈ box lo hi, ∑ y ∈ box lo hi, D (s.piecewise y x) =
      (box lo hi).card * ∑ x ∈ box lo hi, D x := by
  have h : ∑ p ∈ box lo hi ×ˢ box lo hi, D (s.piecewise p.2 p.1) = ∑ p ∈ box lo hi ×ˢ box lo hi, D p.1 := by
    have hmem : ∀ p ∈ box lo hi ×ˢ box lo hi,
        (s.piecewise p.2 p.1, s.piecewise p.1 p.2) ∈ box lo hi ×ˢ box lo hi := by
      intro p hp
      rw [Finset.mem_product, mem_box_iff, mem_box_iff] at hp
      rw [Finset.mem_product, mem_box_iff, mem_box_iff]
      constructor <;> intro i <;> by_cases hi' : i ∈ s <;> simp [hi', hp.1 i, hp.2 i]
    have hinv : ∀ p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        (s.piecewise (s.piecewise p.1 p.2) (s.piecewise p.2 p.1),
          s.piecewise (s.piecewise p.2 p.1) (s.piecewise p.1 p.2)) = p := by
      intro p
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi' : i ∈ s <;> simp [hi']
    exact Finset.sum_nbij' (fun p => (s.piecewise p.2 p.1, s.piecewise p.1 p.2))
      (fun p => (s.piecewise p.2 p.1, s.piecewise p.1 p.2)) hmem hmem (fun p _ => hinv p) (fun p _ => hinv p)
      (fun _ _ => rfl)
  rw [Finset.sum_product, Finset.sum_product] at h
  rw [h, Finset.mul_sum]
  simp

/-- The mean of `F` over the box. -/
noncomputable def boxAvg (Q : Finset (Fin 3 → ℤ)) : ℂ :=
  (∑ z ∈ Q, F z) / Q.card

theorem box_poincare {N : ℝ} (hle : lo ≤ hi) (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N) :
    ∑ x ∈ box lo hi, ‖F x - boxAvg F (box lo hi)‖ ^ 2 ≤ 3 * N ^ 2 * ∑ k, boxSq F lo hi k := by
  set B := box lo hi with hB
  have hne : B.Nonempty := ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩
  have hcard : (0 : ℝ) < B.card := Nat.cast_pos.2 hne.card_pos
  have hN1 : ∀ k, (hi k : ℝ) - lo k + 1 ≤ N := fun k => by
    have := hN k
    simpa [boxSide] using this
  have hN2 : ∀ k, (hi k : ℝ) - lo k ≤ N := fun k => by linarith [hN1 k]
  have hN0 : 0 ≤ N := by
    have h1 : (lo 0 : ℝ) ≤ hi 0 := Int.cast_le.2 (hle 0)
    linarith [hN2 0]
  -- Jensen
  have hJ : ∀ x, ‖F x - boxAvg F B‖ ^ 2 ≤ (∑ y ∈ B, ‖F x - F y‖ ^ 2) / B.card := by
    intro x
    have hc : (B.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have e : F x - boxAvg F B = (∑ y ∈ B, (F x - F y)) / (B.card : ℂ) := by
      rw [boxAvg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have h1 : ‖∑ y ∈ B, (F x - F y)‖ ^ 2 ≤ B.card * ∑ y ∈ B, ‖F x - F y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    rw [e, norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (by positivity) hcard]
    nlinarith [mul_le_mul_of_nonneg_right h1 hcard.le]
  -- three steps along coordinate lines
  have hpath : ∀ x ∈ B, ∀ y ∈ B, ‖F x - F y‖ ^ 2 ≤
      3 * N * (lineSq F lo hi 0 ((∅ : Finset (Fin 3)).piecewise y x) +
        lineSq F lo hi 1 (({0} : Finset (Fin 3)).piecewise y x) +
        lineSq F lo hi 2 (({0, 1} : Finset (Fin 3)).piecewise y x)) := by
    intro x hx y hy
    have hy' := (mem_box_iff lo hi y).1 hy
    rw [Finset.piecewise_empty]
    set z1 := ({0} : Finset (Fin 3)).piecewise y x with hz1
    set z2 := ({0, 1} : Finset (Fin 3)).piecewise y x with hz2
    have e1 : Function.update x 0 (y 0) = z1 := by
      funext i
      fin_cases i <;> simp [hz1]
    have e2 : Function.update z1 1 (y 1) = z2 := by
      funext i
      fin_cases i <;> simp [hz1, hz2]
    have e3 : Function.update z2 2 (y 2) = y := by
      funext i
      fin_cases i <;> simp [hz2]
    have m1 : z1 ∈ B := e1 ▸ update_mem_box lo hi hx 0 (hy' 0)
    have m2 : z2 ∈ B := e2 ▸ update_mem_box lo hi m1 1 (hy' 1)
    have s1 := sq_sub_update_le F lo hi 0 x (y 0) ((mem_box_iff lo hi x).1 hx 0) (hy' 0) (hN2 0)
    have s2 := sq_sub_update_le F lo hi 1 z1 (y 1) ((mem_box_iff lo hi z1).1 m1 1) (hy' 1) (hN2 1)
    have s3 := sq_sub_update_le F lo hi 2 z2 (y 2) ((mem_box_iff lo hi z2).1 m2 2) (hy' 2) (hN2 2)
    rw [e1] at s1
    rw [e2] at s2
    rw [e3] at s3
    have htri : ‖F x - F y‖ ≤ ‖F x - F z1‖ + ‖F z1 - F z2‖ + ‖F z2 - F y‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (F x) (F z1) (F y)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (F z1) (F z2) (F y)
      linarith
    have h3 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖F x - F z1‖ - ‖F z1 - F z2‖), sq_nonneg (‖F x - F z1‖ - ‖F z2 - F y‖),
      sq_nonneg (‖F z1 - F z2‖ - ‖F z2 - F y‖)]
  have hpairs : ∑ x ∈ B, ∑ y ∈ B, ‖F x - F y‖ ^ 2 ≤ B.card * (3 * N ^ 2 * ∑ k, boxSq F lo hi k) := by
    refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpath x hx y hy).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [sum_pairs_swap lo hi ∅, sum_pairs_swap lo hi {0}, sum_pairs_swap lo hi {0, 1}]
    have h := fun k => sum_lineSq_le F lo hi k (hN1 k) (hle k)
    have h' := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h 0) (h 1)) (h 2))
      (mul_nonneg (mul_nonneg zero_le_three hN0) hcard.le)
    rw [Fin.sum_univ_three]
    linear_combination h'
  calc ∑ x ∈ B, ‖F x - boxAvg F B‖ ^ 2
      ≤ ∑ x ∈ B, (∑ y ∈ B, ‖F x - F y‖ ^ 2) / B.card := Finset.sum_le_sum fun x _ => hJ x
    _ = (∑ x ∈ B, ∑ y ∈ B, ‖F x - F y‖ ^ 2) / B.card := by rw [Finset.sum_div]
    _ ≤ 3 * N ^ 2 * ∑ k, boxSq F lo hi k := by
      rw [div_le_iff₀ hcard, mul_comm _ (B.card : ℝ)]
      exact hpairs

end QD.Lib.BoxPoincare
