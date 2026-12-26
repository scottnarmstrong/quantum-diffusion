module

public import QD.Lib.L1Shells
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proposition 19.3: the Gram matrix of the monomials for the weight `χ²`

The least eigenvalue of `(∫ θ^{i+j} χ(θ)² dθ)_{0 ≤ i, j ≤ l}` is positive, here for vector
coefficients.
-/

public section

open MeasureTheory

namespace QD.Shells

open QD.Lib.L1Shells

variable {χ : ℝ → ℝ} {l : ℕ}

/-- The scalar form of the Gram bound. -/
lemma exists_gram_scalar (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hne : χ ≠ 0) (l : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ c : Fin (l + 1) → ℂ,
      g * ∑ i, ‖c i‖ ^ 2 ≤ ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i‖ ^ 2 := by
  set F : (Fin (l + 1) → ℂ) → ℝ := fun c =>
    ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i‖ ^ 2 with hF
  have hint : Continuous (Function.uncurry fun (c : Fin (l + 1) → ℂ) (θ : ℝ) =>
      χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i‖ ^ 2) := by
    refine ((hχ.comp continuous_snd).pow 2).mul ((continuous_finsetSum _ fun i _ => ?_).norm.pow 2)
    exact ((Complex.continuous_ofReal.comp continuous_snd).pow _).mul ((continuous_apply i).comp continuous_fst)
  have hFc : Continuous F := continuous_parametric_integral_of_continuous hint isCompact_Icc
  have hpos : ∀ c : Fin (l + 1) → ℂ, c ≠ 0 → 0 < F c := by
    intro c hc
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    have ht1 : t ∈ Set.Ioo (-1 : ℝ) 1 := hsupp (subset_tsupport χ ht)
    set P : Polynomial ℂ := ∑ i : Fin (l + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hP
    have hPe : ∀ θ : ℝ, P.eval (θ : ℂ) = ∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i := by
      intro θ
      rw [hP, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
    have hP0 : P ≠ 0 := by
      intro h
      refine hc (funext fun i => ?_)
      have k := congrArg (fun Q : Polynomial ℂ => Q.coeff (i : ℕ)) h
      simpa [hP, Polynomial.finsetSum_coeff, Fin.val_inj] using k
    have hopen : IsOpen ({θ : ℝ | χ θ ≠ 0} ∩ Set.Ioo (-1) 1) := (isOpen_ne.preimage hχ).inter isOpen_Ioo
    have hinf : ({θ : ℝ | χ θ ≠ 0} ∩ Set.Ioo (-1) 1).Infinite := infinite_of_mem_nhds t (hopen.mem_nhds ⟨ht, ht1⟩)
    obtain ⟨s, hs, hsroot⟩ : ∃ s ∈ {θ : ℝ | χ θ ≠ 0} ∩ Set.Ioo (-1) 1, P.eval (s : ℂ) ≠ 0 := by
      by_contra h
      push Not at h
      refine hP0 (Polynomial.eq_zero_of_infinite_isRoot P ?_)
      refine (hinf.image (f := fun θ : ℝ => (θ : ℂ)) Complex.ofReal_injective.injOn).mono ?_
      rintro z ⟨θ, hθ, rfl⟩
      exact h θ hθ
    have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hs.2
    have hfs : Continuous fun θ : ℝ => χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i‖ ^ 2 :=
      hint.comp (continuous_const.prodMk continuous_id)
    rw [hF]
    change 0 < ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i‖ ^ 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_pos (by norm_num) hfs.continuousOn
      (fun θ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨s, hsI, ?_⟩
    rw [← hPe]
    exact mul_pos (sq_pos_of_ne_zero hs.1) (pow_pos (norm_pos_iff.2 hsroot) 2)
  have hhom : ∀ (r : ℝ) (c : Fin (l + 1) → ℂ), F ((r : ℂ) • c) = r ^ 2 * F c := by
    intro r c
    rw [hF]
    change ∫ θ in Set.Icc (-1 : ℝ) 1, _ = r ^ 2 * ∫ θ in Set.Icc (-1 : ℝ) 1, _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have e : ∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * ((r : ℂ) • c) i =
        (r : ℂ) * ∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * c i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    change χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * ((r : ℂ) • c) i‖ ^ 2 = r ^ 2 * (χ θ ^ 2 * _)
    rw [e, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm]
  set S : Set (Fin (l + 1) → ℂ) := Metric.sphere 0 1 with hS
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : Fin (l + 1) → ℂ) 1).exists_isMinOn hSne hFc.continuousOn
  have hc₀0 : c₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨c₀, hc₀⟩
  refine ⟨F c₀ / (l + 1), div_pos (hpos c₀ hc₀0) (by positivity), fun c => ?_⟩
  change _ ≤ F c
  rcases eq_or_ne c 0 with h | h
  · subst h
    have h0 := hhom 0 0
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at h0
    simp [h0]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 h
  have hmem : ((‖c‖⁻¹ : ℝ) : ℂ) • c ∈ S := by
    rw [hS, mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : F c₀ ≤ F (((‖c‖⁻¹ : ℝ) : ℂ) • c) := hmin hmem
  rw [hhom, inv_pow, le_inv_mul_iff₀ (pow_pos hn 2)] at h1
  have h2 : ∑ i, ‖c i‖ ^ 2 ≤ (l + 1) * ‖c‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (‖c‖ ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c i) 2).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hl : (0 : ℝ) < l + 1 := by positivity
  have h3 : 0 ≤ F c₀ := (hpos c₀ hc₀0).le
  rw [div_mul_eq_mul_div, div_le_iff₀ hl]
  calc F c₀ * ∑ i, ‖c i‖ ^ 2 ≤ F c₀ * ((l + 1) * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left h2 h3
    _ = (‖c‖ ^ 2 * F c₀) * (l + 1) := by ring
    _ ≤ F c * (l + 1) := mul_le_mul_of_nonneg_right h1 hl.le

/-- **The Gram bound** for vector coefficients. -/
lemma exists_gram (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hne : χ ≠ 0) (l : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ (ι : Type) [Fintype ι] (u : ℕ → ι → ℂ),
      g * ∑ k ∈ Finset.range (l + 1), vecNorm2 (u k) ^ 2 ≤
        ∫ θ in Set.Icc (-1 : ℝ) 1, χ θ ^ 2 * vecNorm2 (∑ k ∈ Finset.range (l + 1), (θ : ℂ) ^ k • u k) ^ 2 := by
  obtain ⟨g, hg, h⟩ := exists_gram_scalar hχ hsupp hne l
  refine ⟨g, hg, fun ι _ u => ?_⟩
  have e1 : ∀ θ : ℝ, χ θ ^ 2 * vecNorm2 (∑ k ∈ Finset.range (l + 1), (θ : ℂ) ^ k • u k) ^ 2 =
      ∑ b, χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * u i b‖ ^ 2 := by
    intro θ
    rw [vecNorm2_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun i => (θ : ℂ) ^ i * u i b)]
    rfl
  have e2 : ∑ k ∈ Finset.range (l + 1), vecNorm2 (u k) ^ 2 = ∑ b, ∑ i : Fin (l + 1), ‖u i b‖ ^ 2 := by
    simp only [vecNorm2_sq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Fin.sum_univ_eq_sum_range (fun i => ‖u i b‖ ^ 2) (l + 1)).symm
  have hi : ∀ b, IntegrableOn (fun θ : ℝ => χ θ ^ 2 * ‖∑ i : Fin (l + 1), (θ : ℂ) ^ (i : ℕ) * u i b‖ ^ 2)
      (Set.Icc (-1) 1) := fun b => by
    refine Continuous.integrableOn_Icc ((hχ.pow 2).mul ((continuous_finsetSum _ fun i _ => ?_).norm.pow 2))
    exact (Complex.continuous_ofReal.pow _).mul continuous_const
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_finsetSum _ fun b _ => hi b, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h fun i => u i b

end QD.Shells
