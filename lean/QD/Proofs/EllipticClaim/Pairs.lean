module

public import QD.Proofs.EllipticClaim.Terms
public import QD.Proofs.EllipticClaim.Bounds

/-!
# `EllipticClaim`: the sum over the pairs of boxes, split over the offsets (Lemma 16.6, §16.3)

For fields which only finitely many terms see, the sum over the pairs `Q, Q'` is the sum over the offsets `k` of the forms of
Lemma 16.6.
-/

public section

namespace QD.EllipticClaim

/-- The sum over the pairs of boxes of the terms of (16.13) with the blocks `blk`. -/
@[expose] noncomputable def pairSum (J : ℝ) (boxes : Site → Finset Site) (blk : Site → Site → Site → Site → ℝ)
    (q : EdgeScalarField Site) : ℝ :=
  ∑ᶠ mm' : Site × Site, meansTerm J boxes (blk mm'.1 mm'.2) q mm'.1 mm'.2

/-- The form of the offset `k` of Lemma 16.6. -/
@[expose] noncomputable def offsetForm (J : ℝ) (boxes : Site → Finset Site) (R : Site → Site → ℝ) (k : Site)
    (q : EdgeScalarField Site) : ℝ :=
  J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J boxes R q m (m + k)

variable {J : ℝ} {boxes : Site → Finset Site} {blk : Site → Site → Site → Site → ℝ} {R : Site → Site → ℝ}
  {q p p' : EdgeScalarField Site} {F K : Finset Site}

lemma pairSum_eq_sum
    (h : ∀ m m', m ∉ F ∨ m' - m ∉ K → meansTerm J boxes (blk m m') q m m' = 0) :
    pairSum J boxes blk q = ∑ k ∈ K, ∑ m ∈ F, meansTerm J boxes (blk m (m + k)) q m (m + k) := by
  have hinj : Set.InjOn (fun a : Site × Site => (a.1, a.1 + a.2)) (F ×ˢ K : Finset (Site × Site)) := by
    intro a _ b _ hab
    have h1 : a.1 = b.1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)
  unfold pairSum
  rw [finsum_eq_sum_of_support_subset _ (s := (F ×ˢ K).image fun a => (a.1, a.1 + a.2)), Finset.sum_image hinj,
    Finset.sum_product_right]
  intro mm hmm
  rw [Function.mem_support] at hmm
  have h1 : mm.1 ∈ F ∧ mm.2 - mm.1 ∈ K := by
    by_contra hc
    exact hmm (h _ _ (not_and_or.1 hc))
  rw [Finset.coe_image]
  exact ⟨(mm.1, mm.2 - mm.1), Finset.mem_coe.2 (Finset.mem_product.2 h1),
    Prod.ext rfl (add_sub_cancel _ _)⟩

private lemma pairSum_eq_offsets (hR : ∀ m m', ∀ x ∈ boxes m, ∀ y ∈ boxes m', R x y = blk m m' x y)
    (h : ∀ m m', m ∉ F ∨ m' - m ∉ K → meansTerm J boxes (blk m m') q m m' = 0) :
    J ^ (-2 : ℝ) * pairSum J boxes blk q = ∑ k ∈ K, offsetForm J boxes R k q := by
  have hterm : ∀ m m', meansTerm J boxes R q m m' = meansTerm J boxes (blk m m') q m m' := by
    intro m m'
    have e : ∀ f : Site → Site → ℝ → ℝ, ∑ x ∈ boxes m, ∑ y ∈ boxes m', f x y (R x y) =
        ∑ x ∈ boxes m, ∑ y ∈ boxes m', f x y (blk m m' x y) := fun f =>
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hR m m' x hx y hy]
    unfold meansTerm
    rw [e fun x y r => reconU J (boxes m) q x * r * reconU J (boxes m') q y, e fun x _ r => reconU J (boxes m) q x * r,
      e fun _ _ r => r]
  have hJ : J ^ (-2 : ℝ) = J ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  rw [pairSum_eq_sum h, Finset.mul_sum, hJ]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold offsetForm
  rw [finsum_eq_sum_of_support_subset _ (s := F)]
  · exact congrArg _ (Finset.sum_congr rfl fun m _ => (hterm _ _).symm)
  · intro m hm
    rw [Function.mem_support, hterm] at hm
    by_contra hc
    exact hm (h _ _ (Or.inl hc))

/-- The polarization of the sum over the pairs is bounded by the sum over the offsets of the bounds of the offset forms. -/
lemma pair_polar_le (hR : ∀ m m', ∀ x ∈ boxes m, ∀ y ∈ boxes m', R x y = blk m m' x y)
    (h : ∀ q, q = p + p' ∨ q = p - p' → ∀ m m', m ∉ F ∨ m' - m ∉ K → meansTerm J boxes (blk m m') q m m' = 0)
    (B : Site → ℝ) (hB : ∀ k ∈ K, |polarize (offsetForm J boxes R k) p p'| ≤ B k) :
    |J ^ (-2 : ℝ) * ((pairSum J boxes blk (p + p') - pairSum J boxes blk (p - p')) / 4)| ≤ ∑ k ∈ K, B k := by
  have e : J ^ (-2 : ℝ) * ((pairSum J boxes blk (p + p') - pairSum J boxes blk (p - p')) / 4) =
      ∑ k ∈ K, polarize (offsetForm J boxes R k) p p' := by
    rw [mul_div_assoc', mul_sub, pairSum_eq_offsets hR (h _ (Or.inl rfl)), pairSum_eq_offsets hR (h _ (Or.inr rfl)),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    rfl
  rw [e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hB)

/-- The sum over the offsets with the clipping bounds (§16.3). -/
lemma sum_clip_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ (M : ℕ), 1 ≤ M → ∀ K : Finset Site,
    ∑ k ∈ K, (1 + Site.norm k) ^ 2 * blockClipBound M k ≤ S * (M : ℝ) ^ (-(0.389 : ℝ)) := by
  obtain ⟨S, hS0, hS⟩ := sum_offsets_le
  refine ⟨S * 1668, mul_nonneg hS0 (by norm_num), fun M hM K => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * M) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hM1)
  have hlog : Real.log (Real.exp 1 * M) ≤ 1668 * (M : ℝ) ^ (0.0006 : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
    have h1 := Real.log_le_rpow_div hM0.le (ε := 0.0006) (by norm_num)
    have h2 : 1 ≤ (M : ℝ) ^ (0.0006 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have h3 : (M : ℝ) ^ (0.0006 : ℝ) / 0.0006 ≤ 1667 * (M : ℝ) ^ (0.0006 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [h2]
    linarith only [h1, h2, h3]
  have e : ∑ k ∈ K, (1 + Site.norm k) ^ 2 * blockClipBound M k = Real.log (Real.exp 1 * M) *
      ∑ k ∈ K, (1 + Site.norm k) ^ 2 * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold blockClipBound
    ring
  rw [e]
  refine (mul_le_mul hlog (hS K _ (Real.rpow_nonneg hM0.le _))
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (le_min (Real.rpow_nonneg hM0.le _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (QD.Lib.ResponseWeight.site_norm_nonneg k)) _)))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hM0.le _))).trans_eq ?_
  have e2 : (M : ℝ) ^ (0.0006 : ℝ) * ((M : ℝ) ^ (-(0.40 : ℝ))) ^ (487 / 500 : ℝ) = (M : ℝ) ^ (-(0.389 : ℝ)) := by
    rw [← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
    norm_num
  rw [← e2]
  ring

end QD.EllipticClaim
