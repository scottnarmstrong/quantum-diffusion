module

public import QD.Lib.ResolventLimit
public import QD.Lib.CubeOffsets
public import QD.Lib.SampleSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Library: under the conditional law (H) almost every matrix is good, from the Gaussians alone

proof of Proposition 15.1: the entries of `H` have logarithmic growth almost surely. Here this is read directly off the
definition of `hamLaw`: for Gaussians `g_p` and summable weights `w_p`, `∑_p w_p e^{C g_p²}` has a finite integral (Fernique),
so almost surely every term is bounded. No Brownian realization and no use of Proposition 15.1: the only hypothesis on the
field is that
the entries of the walk matrix are bounded above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QD.Lib.GoodGaussian

open QD.Lib.LatticeSupport QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The walk matrix vanishes outside the star of a site. -/
lemma walk_eq_zero_of_notMem (c : Cond) {x y : Site} (h : x ∉ starSites y) : walk c x y = 0 := by
  simp only [starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [walk, ite_eq_right h0, Cond.bond]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hf : ¬ y = x + coordVec j := fun e => h2 j (by rw [e, add_sub_cancel_right])
  have hg : ¬ x = y + coordVec j := fun e => h1 j e.symm
  rw [ite_eq_right hf, ite_eq_right hg, add_zero]

/-- The weight of a pair of orbitals: summable over the pairs of neighbouring sites. -/
noncomputable def pairWeight (p : (Site × Fin M) × (Site × Fin M)) : ℝ :=
  if p.1.1 ∈ starSites p.2.1 then (1 + Site.norm p.1.1) ^ (-(16 / 5 : ℝ)) else 0

lemma pairWeight_nonneg (p : (Site × Fin M) × (Site × Fin M)) : 0 ≤ pairWeight p := by
  unfold pairWeight
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  · exact le_rfl

lemma summable_pairWeight : Summable (pairWeight (M := M)) := by
  have hs : Summable fun a : Site × Fin M => (1 + Site.norm a.1) ^ (-(16 / 5 : ℝ)) := by
    have h0 : Summable fun x : Site => (1 + Site.norm x) ^ (-(16 / 5 : ℝ)) := by
      obtain ⟨S, -, hS⟩ := QD.Lib.CubeOffsets.sum_decay_le
      exact summable_of_sum_le (fun x => Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) hS
    have h1 := h0.mul_of_nonneg (g := fun _ : Fin M => (1 : ℝ)) (Summable.of_finite)
      (fun x => Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) fun _ => zero_le_one
    simpa only [mul_one] using h1
  have hfin : ∀ a : Site × Fin M, ∀ b ∉ QD.Lib.LatticeSelfAdjoint.nbhd a, pairWeight (a, b) = 0 := by
    intro a b hb
    refine ite_eq_right fun h => hb ?_
    exact QD.Lib.LatticeSelfAdjoint.mem_nbhd.2 (mem_near_of_mem_starSites h)
  refine (summable_prod_of_nonneg pairWeight_nonneg).2
    ⟨fun a => summable_of_ne_finset_zero (hfin a), ?_⟩
  have hc : ∀ a : Site × Fin M, ∑' b, pairWeight (a, b) ≤
      ((QD.Lib.LatticeSelfAdjoint.nbhd a).card : ℝ) * (1 + Site.norm a.1) ^ (-(16 / 5 : ℝ)) := by
    intro a
    rw [tsum_eq_sum (hfin a), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
    unfold pairWeight
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  refine Summable.of_nonneg_of_le (fun a => tsum_nonneg fun b => pairWeight_nonneg _) (fun a => ?_)
    (hs.mul_left ((27 * M : ℕ) : ℝ))
  have h := hc a
  rwa [QD.Lib.LatticeSelfAdjoint.card_nbhd] at h

/-- **Almost every matrix under the conditional law is good**, for a field whose walk matrix is bounded above. -/
theorem ae_good_hamLaw_of_walk_le (c : Cond) {B : ℝ} (hB : ∀ x y, walk c x y ≤ B) :
    ∀ᵐ h ∂hamLaw M c, QD.Lib.ResolventLimit.Good (M := M) h := by
  obtain ⟨C, hC0, hC⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  set γ := Measure.infinitePi fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1 with hγ
  set e : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (C * ‖t‖ ^ 2)) with he
  have hem : Measurable e := by
    refine Measurable.ennreal_ofReal ?_
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
  set I : ℝ≥0∞ := ∫⁻ t, e t ∂gaussianReal 0 1 with hI
  have hIf : I ≠ ∞ := hC.lintegral_lt_top.ne
  have hcoord : ∀ q : (Site × Fin M) × (Site × Fin M), ∫⁻ g, e (g q) ∂γ = I := fun q =>
    (measurePreserving_eval_infinitePi (fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1) q).lintegral_comp
      hem
  set F : ((Site × Fin M) × (Site × Fin M) → ℝ) → ℝ≥0∞ := fun g =>
    ∑' p, ENNReal.ofReal (pairWeight p) * (e (g p) + e (g p.swap)) with hF
  have hterm : ∀ p : (Site × Fin M) × (Site × Fin M),
      Measurable fun g : (Site × Fin M) × (Site × Fin M) → ℝ => ENNReal.ofReal (pairWeight p) * (e (g p) + e (g p.swap)) :=
    fun p => ((hem.comp (measurable_pi_apply p)).add (hem.comp (measurable_pi_apply p.swap))).const_mul _
  have hFm : Measurable F := Measurable.tsum hterm
  have hFfin : ∫⁻ g, F g ∂γ ≠ ∞ := by
    have e1 : ∫⁻ g, F g ∂γ = (∑' p : (Site × Fin M) × (Site × Fin M), ENNReal.ofReal (pairWeight p)) * (I + I) := by
      rw [hF, lintegral_tsum fun p => (hterm p).aemeasurable, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      have h1 : Measurable fun g : (Site × Fin M) × (Site × Fin M) → ℝ => e (g p) := hem.comp (measurable_pi_apply p)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h1, hcoord, hcoord]
    rw [e1]
    exact ENNReal.mul_ne_top summable_pairWeight.tsum_ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hIf, hIf⟩)
  have hm : Measurable (hamOfNoise M c) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    unfold hamOfNoise
    fun_prop
  rw [hamLaw, ae_map_iff hm.aemeasurable measurableSet_good]
  filter_upwards [ae_lt_top hFm hFfin] with g hg
  set S : ℝ := max (F g).toReal 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  set K : ℝ := √((Real.log S + 7) / C) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨n, hn⟩ := exists_nat_ge (√(max B 0) * (2 * K))
  have hsymm : ∀ x y : Site, x ∈ starSites y → y ∈ starSites x := by
    intro x y h
    simp only [starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
    rcases h with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, add_sub_cancel_right _ _⟩)
    · exact Or.inr (Or.inl ⟨j, sub_add_cancel _ _⟩)
  have hfar : ∀ a b : Site × Fin M, a.1 ∉ starSites b.1 → hamOfNoise M c g a b = 0 := fun a b hab => by
    simp [hamOfNoise, entrySd, walk_eq_zero_of_notMem c hab]
  refine ⟨fun a b => (QD.Lib.LatticeNoise.hamOfNoise_conj c g b a).symm, hfar, n, fun a b => ?_⟩
  set L : ℝ := Real.log (2 + max 1 (supDist a.1 0 : ℝ)) with hL
  by_cases hab : a.1 ∈ starSites b.1
  swap
  · rw [hfar a b hab, norm_zero]
    positivity
  set m : ℝ := max 1 (supDist a.1 0 : ℝ) with hm'
  have hm1 : 1 ≤ m := le_max_left _ _
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith only [hm1])]
    exact Real.exp_one_lt_d9.le.trans (by norm_num; linarith only [hm1])
  have hnorm : Site.norm a.1 ≤ 2 * m := by
    have h1 := QD.Lib.SampleSum.siteNorm_sub_le a.1 0
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have hn0 : 0 ≤ Site.norm a.1 := norm_nonneg _
  have hlog : Real.log (1 + Site.norm a.1) ≤ 2 * L := by
    have h1 : 1 + Site.norm a.1 ≤ (2 + m) ^ 2 := by nlinarith only [hnorm, hm1]
    refine (Real.log_le_log (by linarith only [hn0]) h1).trans_eq ?_
    rw [Real.log_pow, Nat.cast_ofNat]
  have hbound : ∀ q : (Site × Fin M) × (Site × Fin M), q = (a, b) ∨ q = (b, a) → |g q| ≤ K * √L := by
    intro q hq
    have hw : pairWeight (a, b) = (1 + Site.norm a.1) ^ (-(16 / 5 : ℝ)) := ite_eq_left hab
    have h1 : ENNReal.ofReal (pairWeight (a, b)) * e (g q) ≤ F g := by
      refine le_trans ?_ (ENNReal.le_tsum (a, b))
      refine mul_le_mul_right ?_ _
      rcases hq with rfl | rfl
      · exact le_self_add
      · exact le_add_self
    have h2 : (1 + Site.norm a.1) ^ (-(16 / 5 : ℝ)) * Real.exp (C * ‖g q‖ ^ 2) ≤ S := by
      have h3 := ENNReal.toReal_mono hg.ne h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pairWeight_nonneg _), he, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        hw] at h3
      exact h3.trans (le_max_left _ _)
    have hp : 0 < 1 + Site.norm a.1 := by linarith only [hn0]
    have h4 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _)) h2
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.exp_pos _).ne', Real.log_rpow hp, Real.log_exp] at h4
    have hlS : 0 ≤ Real.log S := Real.log_nonneg hS1
    have h5 : C * ‖g q‖ ^ 2 ≤ (Real.log S + 7) * L := by
      have h6 : Real.log S ≤ Real.log S * L := le_mul_of_one_le_right hlS hL1
      linarith only [h4, hlog, h6, hL1]
    have h7 : ‖g q‖ ^ 2 ≤ (Real.log S + 7) / C * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC0, mul_comm]
      exact h5
    have h8 := Real.sqrt_le_sqrt h7
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg (by linarith only [hlS]) hC0.le), Real.norm_eq_abs] at h8
    exact h8
  have hsd : entrySd M c a b ≤ √(max B 0) := by
    refine Real.sqrt_le_sqrt ?_
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast a.2.pos
    refine (div_le_iff₀ (zero_lt_one.trans_le hM)).2 ?_
    exact ((hB _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _) hM)
  have hsd0 : 0 ≤ entrySd M c a b := Real.sqrt_nonneg _
  have hz : ‖((g (a, b) + g (b, a) : ℝ) : ℂ) + Complex.I * ((g (a, b) - g (b, a) : ℝ) : ℂ)‖ ≤
      2 * (|g (a, b)| + |g (b, a)|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, two_mul]
    exact add_le_add (abs_add_le _ _) (abs_sub _ _)
  have hH : ‖hamOfNoise M c g a b‖ ≤ entrySd M c a b * (|g (a, b)| + |g (b, a)|) := by
    rw [hamOfNoise, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsd0 zero_le_two)]
    refine (mul_le_mul_of_nonneg_left hz (div_nonneg hsd0 zero_le_two)).trans_eq ?_
    ring
  have h9 : |g (a, b)| + |g (b, a)| ≤ 2 * K * √L := by
    have h10 := add_le_add (hbound (a, b) (Or.inl rfl)) (hbound (b, a) (Or.inr rfl))
    exact h10.trans_eq (by ring)
  refine hH.trans ((mul_le_mul hsd h9 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)

end QD.Lib.GoodGaussian
