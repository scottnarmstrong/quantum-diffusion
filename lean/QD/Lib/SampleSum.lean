module

public import QD.Defs.M11.Response
public import QD.Defs.M1.Lattice

/-!
# Library: sums of a sampled test over a finite set of sites

The number of sites of norm at most `R` (moved from `QD.Proofs.PResponse.RespLines`), the `ℓ²` size of a sampled test function
(proof of Proposition 17.1, the general form of the sum inside `QD.PResponse.scaledNorm_sample_le`), and `|x| ≤ 2|x|_∞` on
`ℤ³` (moved from `QD.Proofs.IncrementsColumns.Estimates`).
-/

@[expose] public section

namespace QD.Lib.SampleSum

/-- The number of sites of norm at most `R` in a finite set. -/
lemma card_filter_norm_le (S : Finset Site) {R : ℝ} (hR : 0 ≤ R) :
    ((S.filter fun x => Site.norm x ≤ R).card : ℝ) ≤ (2 * R + 1) ^ 3 := by
  set N : ℤ := ⌊R⌋ with hN
  set box : Finset Site := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N with hbox
  have hsub : S.filter (fun x => Site.norm x ≤ R) ⊆ box := fun x hx => by
    rw [Finset.mem_filter] at hx
    rw [hbox, Fintype.mem_piFinset]
    intro i
    have h1 : |(x i : ℝ)| ≤ R := by
      have h := PiLp.norm_apply_le (Site.toE x) i
      have h2 : ‖(Site.toE x) i‖ = |(x i : ℝ)| := by simp [Site.toE]
      rw [h2] at h
      exact h.trans hx.2
    rw [Finset.mem_Icc]
    constructor
    · have : (-(x i) : ℝ) ≤ R := by linarith [neg_abs_le (x i : ℝ)]
      have h3 : -(x i) ≤ N := Int.le_floor.2 (by exact_mod_cast this)
      linarith
    · exact Int.le_floor.2 (by exact_mod_cast (le_abs_self (x i : ℝ)).trans h1)
  have hcard : (box.card : ℝ) = (2 * (N : ℝ) + 1) ^ 3 := by
    rw [hbox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have hN0 : 0 ≤ N := Int.floor_nonneg.2 hR
    have : (N + 1 - -N).toNat = 2 * N.toNat + 1 := by omega
    rw [this]
    have h' : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN0
    push_cast
    rw [h']
  have hNR : (N : ℝ) ≤ R := Int.floor_le R
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast Int.floor_nonneg.2 hR
  calc ((S.filter fun x => Site.norm x ≤ R).card : ℝ) ≤ box.card := by exact_mod_cast Finset.card_le_card hsub
    _ = (2 * (N : ℝ) + 1) ^ 3 := hcard
    _ ≤ (2 * R + 1) ^ 3 := by gcongr

/-- **The `ℓ²` size of a sampled test**: `∑_{x∈Λ} |f(x/r)|² ≤ K²(2rK + 1)³`. -/
lemma sum_norm_sq_sample_le (Λ : Finset Site) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsTestFunctionWithin K f) :
    ∑ x : Λ, ‖sampleScaled r f x.1‖ ^ 2 ≤ K ^ 2 * (2 * (r * K) + 1) ^ 3 := by
  have hsup : ∀ y, ‖f y‖ ≤ K := fun y => by
    have h := hf.2.2 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero] at h
  have hzero : ∀ x : Λ, r * K < Site.norm x.1 → sampleScaled r f x.1 = 0 := fun x hx => by
    by_contra hne
    have h1 : r⁻¹ • Site.toE x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) K :=
      hf.2.1 (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at h1
    have h2 : Site.norm x.1 ≤ r * K := by
      unfold Site.norm
      rw [inv_mul_le_iff₀ hr] at h1
      exact h1
    linarith
  have h1 : ∑ x : Λ, ‖sampleScaled r f x.1‖ ^ 2 ≤
      ∑ x : Λ, if Site.norm x.1 ≤ r * K then K ^ 2 else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · exact pow_le_pow_left₀ (norm_nonneg _) (hsup _) 2
    · rw [hzero x (lt_of_not_ge h), norm_zero]
      norm_num
  refine h1.trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  have h2 := card_filter_norm_le Λ (mul_nonneg hr.le hK)
  have h3 : (Finset.univ.filter fun x : Λ => Site.norm x.1 ≤ r * K).card =
      (Λ.filter fun x => Site.norm x ≤ r * K).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext y
    simp [and_comm]
  rw [h3]
  exact h2

/-- `|x| ≤ 2 |x|_∞` on `ℤ³`. -/
lemma siteNorm_sub_le (x y : Site) : Site.norm (x - y) ≤ 2 * (supDist x y : ℝ) := by
  have h : ∀ i, ‖(Site.toE (x - y)) i‖ ≤ (supDist x y : ℝ) := by
    intro i
    have h1 : (x i - y i).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have h2 : ‖(Site.toE (x - y)) i‖ = ((x i - y i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rfl
    rw [h2]
    exact_mod_cast h1
  have hsq : Site.norm (x - y) ^ 2 ≤ (2 * (supDist x y : ℝ)) ^ 2 := by
    rw [Site.norm, EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end QD.Lib.SampleSum
