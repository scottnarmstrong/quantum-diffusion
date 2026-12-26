module

public import QD.Lib.SmoothForm
public import QD.Lib.BoxPoincare

/-!
# Library: local `ℓ²` norms, means and Poincaré's inequality on boxes of the cube

proof of Lemma 14.11.
-/

public section

open scoped Matrix

namespace QD.Lib.Smooth

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The `ℓ²` norm of a site vector on a set of sites. -/
@[expose] noncomputable def nrm (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : ℝ := √(siteNormSqOn Q u)

/-- The mean of a site vector over a set of sites. -/
@[expose] noncomputable def av (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : ℂ :=
  (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), u x) / Q.card

lemma siteNormSqOn_nonneg (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : 0 ≤ siteNormSqOn Q u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradNormSqOn_nonneg (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : 0 ≤ gradNormSqOn Q u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nrm_nonneg (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : 0 ≤ nrm Q u := Real.sqrt_nonneg _

lemma nrm_sq (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) : nrm Q u ^ 2 = siteNormSqOn Q u :=
  Real.sq_sqrt (siteNormSqOn_nonneg Q u)

lemma siteNormSqOn_mono {Q Q' : Finset (Fin 3 → ℤ)} (h : Q ⊆ Q') (u : Λ → ℂ) : siteNormSqOn Q u ≤ siteNormSqOn Q' u := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma nrm_mono {Q Q' : Finset (Fin 3 → ℤ)} (h : Q ⊆ Q') (u : Λ → ℂ) : nrm Q u ≤ nrm Q' u :=
  Real.sqrt_le_sqrt (siteNormSqOn_mono h u)

lemma siteNormSqOn_all (u : Λ → ℂ) : siteNormSqOn Λ u = sq u := by
  rw [siteNormSqOn, Finset.filter_true_of_mem fun x _ => x.2]
  rfl

lemma nrm_eq_norm (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) :
    nrm Q u = ‖(WithLp.toLp 2 fun x : Λ => if x.1 ∈ Q then u x else 0 : EuclideanSpace ℂ Λ)‖ := by
  rw [EuclideanSpace.norm_eq, nrm, siteNormSqOn, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h <;> simp [h]

lemma nrm_add_le (Q : Finset (Fin 3 → ℤ)) (u v : Λ → ℂ) : nrm Q (u + v) ≤ nrm Q u + nrm Q v := by
  simp only [nrm_eq_norm]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [← WithLp.toLp_add]
  congr 2
  funext x
  simp only [Pi.add_apply]
  split_ifs <;> simp

lemma nrm_sub_le (Q : Finset (Fin 3 → ℤ)) (u v : Λ → ℂ) : nrm Q (u - v) ≤ nrm Q u + nrm Q v := by
  have h : nrm Q (-v) = nrm Q v := by
    rw [nrm, nrm, siteNormSqOn, siteNormSqOn]
    simp
  rw [sub_eq_add_neg, ← h]
  exact nrm_add_le Q u (-v)

lemma sum_filter_sites {Q : Finset (Fin 3 → ℤ)} (h : Q ⊆ Λ) {β : Type*} [AddCommMonoid β] (f : (Fin 3 → ℤ) → β) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x.1 = ∑ z ∈ Q, f z := by
  rw [Finset.sum_filter, Finset.sum_coe_sort Λ (fun z => if z ∈ Q then f z else 0), Finset.sum_ite_mem,
    Finset.inter_eq_right.2 h]

lemma nrm_const {Q : Finset (Fin 3 → ℤ)} (h : Q ⊆ Λ) (c : ℂ) : nrm Q (fun _ : Λ => c) = √Q.card * ‖c‖ := by
  have e : siteNormSqOn Q (fun _ : Λ => c) = Q.card * ‖c‖ ^ 2 := by
    rw [siteNormSqOn, sum_filter_sites h (fun _ => ‖c‖ ^ 2), Finset.sum_const, nsmul_eq_mul]
  rw [nrm, e, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The mean is bounded by the norm. -/
lemma norm_av_le {Q : Finset (Fin 3 → ℤ)} (h : Q ⊆ Λ) (u : Λ → ℂ) : √Q.card * ‖av Q u‖ ≤ nrm Q u := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp [nrm_nonneg]
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hne.card_pos
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hF
  have hFc : (F.card : ℝ) = Q.card := by
    have h1 := sum_filter_sites h (fun _ => (1 : ℝ))
    rwa [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ← hF] at h1
  have h2 : ‖∑ x ∈ F, u x‖ ^ 2 ≤ Q.card * siteNormSqOn Q u := by
    rw [siteNormSqOn, ← hF, ← hFc]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  refine le_of_sq_le_sq ?_ (nrm_nonneg _ _)
  rw [nrm_sq, mul_pow, Real.sq_sqrt hc.le, av, ← hF, norm_div, Complex.norm_natCast, div_pow]
  rw [show (Q.card : ℝ) * (‖∑ x ∈ F, u x‖ ^ 2 / (Q.card : ℝ) ^ 2) = ‖∑ x ∈ F, u x‖ ^ 2 / Q.card by
    field_simp, div_le_iff₀ hc, mul_comm (siteNormSqOn Q u)]
  exact h2

/-- Two approximations by constants on two overlapping sets. -/
lemma nrm_sub_const_le {B B' : Finset (Fin 3 → ℤ)} (hB : B ⊆ Λ) (u : Λ → ℂ) (a a' : ℂ) {P P' K : ℝ} (hK : 0 ≤ K)
    (h : nrm B (u - fun _ => a) ≤ P) (h' : nrm B' (u - fun _ => a') ≤ P')
    (hcard : (B.card : ℝ) ≤ K ^ 2 * (B ∩ B').card) : nrm B (u - fun _ => a') ≤ P + K * (P + P') := by
  have hI : B ∩ B' ⊆ Λ := Finset.inter_subset_left.trans hB
  have h1 : √(B ∩ B').card * ‖a - a'‖ ≤ P + P' := by
    rw [← nrm_const hI]
    have e : (fun _ : Λ => a - a') = (u - fun _ => a') - (u - fun _ => a) := by
      funext x
      simp
    rw [e]
    refine (nrm_sub_le _ _ _).trans ?_
    rw [add_comm P]
    exact add_le_add ((nrm_mono Finset.inter_subset_right _).trans h') ((nrm_mono Finset.inter_subset_left _).trans h)
  have h2 : √B.card ≤ K * √(B ∩ B').card := by
    refine (Real.sqrt_le_sqrt hcard).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  have e : (u - fun _ => a') = (u - fun _ => a) + fun _ => a - a' := by
    funext x
    simp
  rw [e]
  refine (nrm_add_le _ _ _).trans (add_le_add h ?_)
  rw [nrm_const hB]
  refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hK

/-- The gradient sum over bonds. -/
lemma gradNormSqOn_eq_bonds (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) :
    gradNormSqOn Q u = ∑ p ∈ (bonds Λ).filter (fun p => p.1.1 ∈ Q ∧ p.2.1 ∈ Q), ‖u p.2 - u p.1‖ ^ 2 := by
  rw [gradNormSqOn, bonds, Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact ite_cond_congr (propext ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)

lemma gradNormSqOn_mono {Q Q' : Finset (Fin 3 → ℤ)} (h : Q ⊆ Q') (u : Λ → ℂ) : gradNormSqOn Q u ≤ gradNormSqOn Q' u := by
  simp only [gradNormSqOn_eq_bonds]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩

lemma mem_box_add_single {lo hi z : Fin 3 → ℤ} (hz : z ∈ box lo hi) (k : Fin 3) :
    z + Pi.single k 1 ∈ box lo hi ↔ z k < hi k := by
  rw [box, Finset.mem_Icc] at hz ⊢
  constructor
  · intro h
    have h1 := h.2 k
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    exact Int.add_one_le_iff.1 h1
  · intro h
    have h0 : (0 : Fin 3 → ℤ) ≤ Pi.single k 1 := Pi.single_nonneg.2 zero_le_one
    refine ⟨hz.1.trans (le_add_of_nonneg_right h0), fun i => ?_⟩
    rcases eq_or_ne i k with hik | hik
    · rw [hik, Pi.add_apply, Pi.single_eq_same]
      exact Int.add_one_le_iff.2 h
    · rw [Pi.add_apply, Pi.single_eq_of_ne hik, add_zero]
      exact hz.2 i

/-- The gradient sum inside a set, site by site and direction by direction. -/
lemma gradNormSqOn_eq_dirs {Q : Finset (Fin 3 → ℤ)} (hsub : Q ⊆ Λ) (u : Λ → ℂ) (F : (Fin 3 → ℤ) → ℂ)
    (hF : ∀ x : Λ, F x.1 = u x) : gradNormSqOn Q u = ∑ z ∈ Q, ∑ k : Fin 3,
      if z + Pi.single k 1 ∈ Q then ‖F (z + Pi.single k 1) - F z‖ ^ 2 else 0 := by
  refine Eq.trans ?_ (sum_filter_sites hsub (fun z => ∑ k : Fin 3,
    if z + Pi.single k 1 ∈ Q then ‖F (z + Pi.single k 1) - F z‖ ^ 2 else 0))
  rw [gradNormSqOn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ∈ Q
  swap
  · rw [ite_eq_right hx, Finset.filter_false_of_mem (fun y _ h => hx h.1), Finset.sum_empty]
  rw [ite_eq_left hx, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k hk => (⟨x.1 + Pi.single k 1, hsub (Finset.mem_filter.1 hk).2⟩ : Λ))
    (fun k hk => ?_) (fun k _ l _ h => ?_) (fun y hy => ?_) (fun k hk => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, (Finset.mem_filter.1 hk).2, k, rfl⟩
  · have h' := congrFun (add_left_cancel (Subtype.ext_iff.1 h)) k
    rw [Pi.single_eq_same, Pi.single_apply] at h'
    split_ifs at h' with hkl
    · exact hkl
    · exact absurd h' one_ne_zero
  · obtain ⟨-, -, hy2, i, hi'⟩ := Finset.mem_filter.1 hy
    have e : y.1 = x.1 + Pi.single i 1 := hi'
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ hy2⟩, Subtype.ext e.symm⟩
  · rw [← hF x, ← hF ⟨_, hsub (Finset.mem_filter.1 hk).2⟩]

/-- The sum over the bonds inside a box, direction by direction. -/
lemma sum_boxSq_eq {lo hi : Fin 3 → ℤ} (hsub : box lo hi ⊆ Λ) (u : Λ → ℂ) (F : (Fin 3 → ℤ) → ℂ)
    (hF : ∀ x : Λ, F x.1 = u x) : ∑ k, QD.Lib.BoxPoincare.boxSq F lo hi k = gradNormSqOn (box lo hi) u := by
  rw [gradNormSqOn_eq_dirs hsub u F hF, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z hz => ?_
  exact ite_cond_congr (propext (mem_box_add_single hz k).symm)

/-- Poincaré's inequality on a box of the cube. -/
lemma nrm_sub_av_le {lo hi : Fin 3 → ℤ} (hsub : box lo hi ⊆ Λ) (u : Λ → ℂ) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ i, ((hi i + 1 - lo i).toNat : ℝ) ≤ N) :
    nrm (box lo hi) (u - fun _ => av (box lo hi) u) ≤ 2 * N * √(gradNormSqOn (box lo hi) u) := by
  have hR : 0 ≤ 2 * N * √(gradNormSqOn (box lo hi) u) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  by_cases hle : lo ≤ hi
  swap
  · have h0 : box lo hi = ∅ := Finset.Icc_eq_empty hle
    refine le_of_eq_of_le ?_ hR
    simp [h0, nrm, siteNormSqOn]
  set F : (Fin 3 → ℤ) → ℂ := fun z => if h : z ∈ Λ then u ⟨z, h⟩ else 0 with hF
  have hFu : ∀ x : Λ, F x.1 = u x := fun x => by simp [hF]
  have hN' : ∀ i, (boxSide lo hi i : ℝ) ≤ N := by
    intro i
    have h1 := hN i
    have h2 : ((hi i + 1 - lo i).toNat : ℤ) = boxSide lo hi i := by
      have h3 : lo i ≤ hi i := hle i
      rw [boxSide]
      omega
    rw [← h2]
    exact_mod_cast h1
  have h := QD.Lib.BoxPoincare.box_poincare F lo hi hle hN'
  have hav : QD.Lib.BoxPoincare.boxAvg F (box lo hi) = av (box lo hi) u := by
    rw [QD.Lib.BoxPoincare.boxAvg, av, ← sum_filter_sites hsub F]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hFu x
  rw [hav, sum_boxSq_eq hsub u F hFu, ← sum_filter_sites hsub (fun z => ‖F z - av (box lo hi) u‖ ^ 2)] at h
  simp only [hFu] at h
  refine le_of_sq_le_sq ?_ hR
  rw [nrm_sq, mul_pow, Real.sq_sqrt (gradNormSqOn_nonneg _ _)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (gradNormSqOn_nonneg _ _))
  nlinarith [sq_nonneg N]

end QD.Lib.Smooth
