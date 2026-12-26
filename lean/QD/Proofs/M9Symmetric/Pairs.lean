module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QD.Lib.InvSqSum

/-!
# Sums over pairs of boxes with decaying blocks (§14.10, proof of Lemma 14.14)

A block pairing `⟨a_i, T b_i⟩` with `a_i ≈ t_i a`, `b_i ≈ t_i b` is close to `(∑_i t_i²)⟨a, T b⟩`; pairs of boxes are summed over the
offsets `k ∈ ℤ³` with the weight `(1 + |k|)^{-200}`.
-/

@[expose] public section

namespace QD.M9Symmetric

open Finset

/-! ### The offsets -/

/-- The maximum norm `|k|` of an offset. -/
def onorm (k : Fin 3 → ℤ) : ℕ :=
  univ.sup fun i => (k i).natAbs

/-- The weight `(1 + |k|)^{-200}`. -/
noncomputable def owt (k : Fin 3 → ℤ) : ℝ :=
  (1 + (onorm k : ℝ)) ^ (-200 : ℝ)

lemma owt_nonneg (k : Fin 3 → ℤ) : 0 ≤ owt k :=
  Real.rpow_nonneg (by positivity) _

lemma sum_int_le (s : Finset ℤ) : ∑ m ∈ s, ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ ≤ 4 := by
  set g : ℕ → ℝ := fun j => ((1 + (j : ℝ)) ^ 2)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  change ∑ m ∈ s, g m.natAbs ≤ 4
  rw [sum_comp g Int.natAbs]
  have h2 : ∀ j ∈ s.image Int.natAbs, (s.filter fun m => m.natAbs = j).card • g j ≤ 2 * g j := by
    intro j _
    have h3 : (s.filter fun m => m.natAbs = j) ⊆ {(j : ℤ), -(j : ℤ)} := fun m hm => by
      rw [mem_filter] at hm
      rw [mem_insert, mem_singleton]
      omega
    have h4 := (card_le_card h3).trans card_le_two
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (hg0 j)
  refine (sum_le_sum h2).trans ?_
  obtain ⟨N, hN⟩ := (s.image Int.natAbs).exists_nat_subset_range
  rw [← mul_sum]
  have h5 := (sum_le_sum_of_subset_of_nonneg hN fun j _ _ => hg0 j).trans (Lib.InvSqSum.sum_range_inv_sq_le N)
  linarith

lemma owt_mul_le (k : Fin 3 → ℤ) :
    owt k * (1 + (onorm k : ℝ)) ^ 4 ≤ ∏ i, ((1 + ((k i).natAbs : ℝ)) ^ 2)⁻¹ := by
  set o : ℝ := 1 + (onorm k : ℝ) with ho
  have ho1 : 1 ≤ o := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have ho0 : 0 < o := zero_lt_one.trans_le ho1
  have h1 : ∀ i, 1 + ((k i).natAbs : ℝ) ≤ o := fun i => by
    have : (k i).natAbs ≤ onorm k := le_sup (f := fun i => (k i).natAbs) (mem_univ i)
    have h : ((k i).natAbs : ℝ) ≤ (onorm k : ℝ) := by exact_mod_cast this
    linarith
  have h2 : ∏ i, (1 + ((k i).natAbs : ℝ)) ^ 2 ≤ o ^ 6 := by
    refine (prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
      pow_le_pow_left₀ (by positivity) (h1 i) 2).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have h3 : owt k = (o ^ 200)⁻¹ := by
    rw [owt, ← ho, Real.rpow_neg ho0.le, ← Real.rpow_natCast]
    norm_num
  rw [prod_inv_distrib, h3]
  have h4 : (o ^ 200)⁻¹ * o ^ 4 ≤ (o ^ 6)⁻¹ := by
    rw [inv_mul_le_iff₀ (pow_pos ho0 _), le_mul_inv_iff₀ (pow_pos ho0 _), ← pow_add]
    exact pow_le_pow_right₀ ho1 (by norm_num)
  refine h4.trans (inv_anti₀ (prod_pos fun i _ => by positivity) h2)

lemma sum_owt_le (s : Finset (Fin 3 → ℤ)) : ∑ k ∈ s, owt k * (1 + (onorm k : ℝ)) ^ 4 ≤ 64 := by
  set g : ℤ → ℝ := fun m => ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => by positivity
  have hsub : s ⊆ Fintype.piFinset fun i => s.image fun k => k i := fun k hk =>
    Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hk
  refine (sum_le_sum fun k _ => owt_mul_le k).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => prod_nonneg fun i _ => hg0 _).trans ?_
  rw [← prod_univ_sum (fun i => s.image fun k => k i) fun _ m => g m]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun m _ => hg0 m) fun i _ => sum_int_le _).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  norm_num

/-! ### Sums over pairs of boxes -/

section Pairs

variable {β : Type*} {B : Finset β} {off : β → β → Fin 3 → ℤ}

/-- A bound at each offset, of at most fourth order in the offset, gives a bound for the weighted sum over all pairs. -/
lemma wsum_le (G : β → β → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, G I I' ≤ K * (1 + (onorm k : ℝ)) ^ 4) :
    ∑ I ∈ B, ∑ I' ∈ B, owt (off I I') * G I I' ≤ 64 * K := by
  classical
  set O := (B ×ˢ B).image fun p => off p.1 p.2 with hO
  have h1 : ∀ I ∈ B, ∑ I' ∈ B, owt (off I I') * G I I' =
      ∑ k ∈ O, owt k * ∑ I' ∈ B with off I I' = k, G I I' := by
    intro I hI
    rw [← sum_fiberwise_of_maps_to (t := O) (g := fun I' => off I I')]
    · refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun I' hI' => ?_
      rw [(mem_filter.1 hI').2]
    · intro I' hI'
      exact mem_image.2 ⟨(I, I'), mem_product.2 ⟨hI, hI'⟩, rfl⟩
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (owt_nonneg k)).trans ?_
  have e : ∑ k ∈ O, owt k * (K * (1 + (onorm k : ℝ)) ^ 4) = K * ∑ k ∈ O, owt k * (1 + (onorm k : ℝ)) ^ 4 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e, mul_comm 64]
  exact mul_le_mul_of_nonneg_left (sum_owt_le O) hK

/-- At a fixed offset a function of the first box is met at most once. -/
lemma fiber_fst (h : ∀ I ∈ B, Set.InjOn (off I) B) {F : β → ℝ} (hF : ∀ I ∈ B, 0 ≤ F I) (k : Fin 3 → ℤ) :
    ∑ I ∈ B, ∑ _I' ∈ B with off I _I' = k, F I ≤ ∑ I ∈ B, F I := by
  refine sum_le_sum fun I hI => ?_
  have h1 : (B.filter fun I' => off I I' = k).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    rw [mem_filter] at hx hy
    exact h I hI hx.1 hy.1 (hx.2.trans hy.2.symm)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hF I hI) (by exact_mod_cast h1)

/-- At a fixed offset a function of the second box is met at most once. -/
lemma fiber_snd (h : ∀ I' ∈ B, Set.InjOn (fun I => off I I') B) {F : β → ℝ} (hF : ∀ I ∈ B, 0 ≤ F I)
    (k : Fin 3 → ℤ) : ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, F I' ≤ ∑ I ∈ B, F I := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun I' hI' => ?_
  rw [← sum_filter]
  have h1 : (B.filter fun I => off I I' = k).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    rw [mem_filter] at hx hy
    exact h I' hI' hx.1 hy.1 (hx.2.trans hy.2.symm)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hF I' hI') (by exact_mod_cast h1)

end Pairs

/-! ### One block -/

section Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma abs_inner_apply_le (T : E →L[ℝ] E) (a b : E) : |inner ℝ a (T b)| ≤ ‖T‖ * (‖a‖ * ‖b‖) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (T.le_opNorm b) (norm_nonneg _)).trans_eq ?_
  ring

lemma mul_le_weighted {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) : x * y ≤ (lam * x ^ 2 + lam⁻¹ * y ^ 2) / 2 := by
  have h : 0 ≤ lam⁻¹ * (lam * x - y) ^ 2 := mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg _)
  have e : lam⁻¹ * (lam * x - y) ^ 2 = lam * x ^ 2 - 2 * (x * y) + lam⁻¹ * y ^ 2 := by
    field_simp
    ring
  linarith

/-- The change of one block pairing when `a_i`, `b_i` are replaced by `t_i a`, `t_i b`. -/
lemma pair_err {ι : Type*} [Fintype ι] (T : E →L[ℝ] E) (a b : E) (ai bi : ι → E) (t : ι → ℝ)
    (ht : ∑ i, t i ^ 2 ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    |(∑ i, inner ℝ (ai i) (T (bi i))) - (∑ i, t i ^ 2) * inner ℝ a (T b)| ≤
      ‖T‖ * ((lam * (‖a‖ ^ 2 + ‖b‖ ^ 2) +
        (lam⁻¹ + 1) * (∑ i, ‖ai i - t i • a‖ ^ 2 + ∑ i, ‖bi i - t i • b‖ ^ 2)) / 2) := by
  set ea : ι → E := fun i => ai i - t i • a with hea
  set eb : ι → E := fun i => bi i - t i • b with heb
  have h1 : ∀ i, inner ℝ (ai i) (T (bi i)) - t i ^ 2 * inner ℝ a (T b) =
      t i * inner ℝ a (T (eb i)) + t i * inner ℝ (ea i) (T b) + inner ℝ (ea i) (T (eb i)) := by
    intro i
    have e1 : ai i = t i • a + ea i := by
      simp only [hea]
      abel
    have e2 : bi i = t i • b + eb i := by
      simp only [heb]
      abel
    rw [e1, e2, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  have h2 : ∀ i, |inner ℝ (ai i) (T (bi i)) - t i ^ 2 * inner ℝ a (T b)| ≤
      ‖T‖ * ((lam * (t i ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) + (lam⁻¹ + 1) * (‖ea i‖ ^ 2 + ‖eb i‖ ^ 2)) / 2) := by
    intro i
    rw [h1]
    have m1 := mul_le_weighted hlam (|t i| * ‖a‖) ‖eb i‖
    have m2 := mul_le_weighted hlam (|t i| * ‖b‖) ‖ea i‖
    have m3 := mul_le_weighted one_pos ‖ea i‖ ‖eb i‖
    rw [mul_pow, sq_abs] at m1 m2
    rw [inv_one, one_mul, one_mul] at m3
    have b1 : |t i * inner ℝ a (T (eb i))| ≤ ‖T‖ * (|t i| * ‖a‖ * ‖eb i‖) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_inner_apply_le T _ _) (abs_nonneg _)).trans_eq (by ring)
    have b2 : |t i * inner ℝ (ea i) (T b)| ≤ ‖T‖ * (|t i| * ‖b‖ * ‖ea i‖) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_inner_apply_le T _ _) (abs_nonneg _)).trans_eq (by ring)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2))
      (abs_inner_apply_le T _ _)).trans ?_)
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h2 i).trans ?_)
  rw [← mul_sum, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_ hlam.le) le_rfl) zero_le_two
  exact mul_le_of_le_one_left (by positivity) ht

end Block

/-! ### All blocks -/

section Glue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} {B : Finset β}
  {off : β → β → Fin 3 → ℤ} {T : β → β → E →L[ℝ] E} {a b : β → β → E} {Cd X : ℝ}

/-- The sum of the block pairings. -/
lemma glue_base (hCd : 0 ≤ Cd) (hX : 0 ≤ X) (hT : ∀ I ∈ B, ∀ I' ∈ B, ‖T I I'‖ ≤ Cd * owt (off I I'))
    (ha : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ‖a I I'‖ ^ 2 ≤ X * (1 + (onorm k : ℝ)) ^ 4)
    (hb : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ‖b I I'‖ ^ 2 ≤ X * (1 + (onorm k : ℝ)) ^ 4) :
    ∑ I ∈ B, ∑ I' ∈ B, |inner ℝ (a I I') (T I I' (b I I'))| ≤ 64 * Cd * X := by
  have h1 : ∀ I ∈ B, ∀ I' ∈ B, |inner ℝ (a I I') (T I I' (b I I'))| ≤
      Cd * (owt (off I I') * ((‖a I I'‖ ^ 2 + ‖b I I'‖ ^ 2) / 2)) := by
    intro I hI I' hI'
    refine (abs_inner_apply_le _ _ _).trans ?_
    rw [← mul_assoc Cd]
    refine mul_le_mul (hT I hI I' hI') ?_ (by positivity) (mul_nonneg hCd (owt_nonneg _))
    nlinarith [sq_nonneg (‖a I I'‖ - ‖b I I'‖)]
  refine (sum_le_sum fun I hI => sum_le_sum fun I' hI' => h1 I hI I' hI').trans ?_
  simp_rw [← mul_sum (a := Cd)]
  rw [mul_comm 64, mul_assoc]
  refine mul_le_mul_of_nonneg_left (wsum_le _ hX fun k => ?_) hCd
  simp_rw [← sum_div, sum_add_distrib]
  have := ha k
  have := hb k
  linarith

/-- The sum of the changes of the block pairings. -/
lemma glue_err {ι : Type*} [Fintype ι] {ai bi : ι → β → β → E} {t : ι → β → ℝ} {lam Z : ℝ} (hCd : 0 ≤ Cd)
    (hlam : 0 < lam) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hT : ∀ I ∈ B, ∀ I' ∈ B, ‖T I I'‖ ≤ Cd * owt (off I I'))
    (ht : ∀ I ∈ B, ∑ i, t i I ^ 2 ≤ 1)
    (ha : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ‖a I I'‖ ^ 2 ≤ X * (1 + (onorm k : ℝ)) ^ 4)
    (hb : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ‖b I I'‖ ^ 2 ≤ X * (1 + (onorm k : ℝ)) ^ 4)
    (hea : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ∑ i, ‖ai i I I' - t i I • a I I'‖ ^ 2 ≤
      Z * (1 + (onorm k : ℝ)) ^ 4)
    (heb : ∀ k, ∑ I ∈ B, ∑ I' ∈ B with off I I' = k, ∑ i, ‖bi i I I' - t i I • b I I'‖ ^ 2 ≤
      Z * (1 + (onorm k : ℝ)) ^ 4) :
    ∑ I ∈ B, ∑ I' ∈ B, |(∑ i, inner ℝ (ai i I I') (T I I' (bi i I I'))) -
        (∑ i, t i I ^ 2) * inner ℝ (a I I') (T I I' (b I I'))| ≤
      64 * Cd * (lam * X + (lam⁻¹ + 1) * Z) := by
  have hl : 0 ≤ lam⁻¹ + 1 := add_nonneg (inv_nonneg.2 hlam.le) zero_le_one
  have h1 : ∀ I ∈ B, ∀ I' ∈ B, |(∑ i, inner ℝ (ai i I I') (T I I' (bi i I I'))) -
        (∑ i, t i I ^ 2) * inner ℝ (a I I') (T I I' (b I I'))| ≤
      Cd * (owt (off I I') * ((lam * (‖a I I'‖ ^ 2 + ‖b I I'‖ ^ 2) + (lam⁻¹ + 1) *
        (∑ i, ‖ai i I I' - t i I • a I I'‖ ^ 2 + ∑ i, ‖bi i I I' - t i I • b I I'‖ ^ 2)) / 2)) := by
    intro I hI I' hI'
    refine (pair_err _ _ _ _ _ _ (ht I hI) hlam).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hT I hI I' hI') (div_nonneg (add_nonneg ?_ ?_) zero_le_two)
    · exact mul_nonneg hlam.le (by positivity)
    · exact mul_nonneg hl (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum fun I hI => sum_le_sum fun I' hI' => h1 I hI I' hI').trans ?_
  simp_rw [← mul_sum (a := Cd)]
  rw [mul_comm 64, mul_assoc]
  refine mul_le_mul_of_nonneg_left (wsum_le _ (add_nonneg (mul_nonneg hlam.le hX) (mul_nonneg hl hZ)) fun k => ?_) hCd
  simp_rw [← sum_div, sum_add_distrib, ← mul_sum (a := lam), ← mul_sum (a := lam⁻¹ + 1), sum_add_distrib]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (ha k) (hb k)) hlam.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (hea k) (heb k)) hl
  linarith

end Glue

end QD.M9Symmetric
