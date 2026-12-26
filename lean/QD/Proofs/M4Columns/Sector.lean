module

public import QD.Defs.M2.Displacement
public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.MeanInequalities

/-!
# Lemma 8.13: Hölder's inequality on the sectors `𝒜ᵢ`

 .
-/

public section

namespace QD.M4Columns

/-- The sector `𝒜ᵢ` of the sites `x` at which the `i`-th coordinate of `x - x₀` has the largest modulus. -/
@[expose] def sector {Λ : Finset (Fin 3 → ℤ)} (x₀ : Λ) (i : Fin 3) : Finset Λ :=
  Finset.univ.filter fun x : Λ => (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1

lemma sum_le_sum_sector {Λ : Finset (Fin 3 → ℤ)} (x₀ : Λ) (F : Λ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ x, F x ≤ ∑ i, ∑ x ∈ sector x₀ i, F x := by
  have h : ∀ x : Λ, F x ≤ ∑ i, if x ∈ sector x₀ i then F x else 0 := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => (x.1 i - x₀.1 i).natAbs
    have hx : x ∈ sector x₀ i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.symm⟩
    refine le_trans (le_of_eq (by simp [hx] : F x = if x ∈ sector x₀ i then F x else 0))
      (Finset.single_le_sum (f := fun j => if x ∈ sector x₀ j then F x else 0) (fun j _ => ?_)
        (Finset.mem_univ i))
    split_ifs
    exacts [hF x, le_rfl]
  refine le_trans (Finset.sum_le_sum fun x _ => h x) (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Hölder's inequality for the measure `μ`: `∑ μ f^ϑ ≤ (∑ μ)^{1-ϑ} (∑ μ f)^ϑ`. -/
lemma sum_mul_rpow_le {ι : Type*} (s : Finset ι) (μ f : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x)
    (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) :
    ∑ x ∈ s, μ x * f x ^ ϑ ≤ (∑ x ∈ s, μ x) ^ (1 - ϑ) * (∑ x ∈ s, μ x * f x) ^ ϑ := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s (p := ϑ⁻¹) ((one_le_inv₀ h0).2 h1) μ
    (fun x => f x ^ ϑ) hμ fun x => Real.rpow_nonneg (hf x) _
  have e : ∀ x, (f x ^ ϑ) ^ ϑ⁻¹ = f x := fun x => Real.rpow_rpow_inv (hf x) h0.ne'
  simpa only [inv_inv, e] using h

/-- On `𝒜ᵢ`, `|(x - x₀)^k|²/γ_{|k|}² ≤ ((xᵢ - x₀ᵢ)^{2q}/γ_q²)^ϑ`, `ϑ = |k|/q`. -/
lemma monomial_sq_le {Λ : Finset (Fin 3 → ℤ)} (x₀ x : Λ) (i : Fin 3) (hx : x ∈ sector x₀ i) (γ : ℕ → ℝ) (q : ℕ)
    (k : Fin 3 → ℕ) (hγ : 0 < γ 1) (hpow : ∀ j ≤ q, γ j = γ 1 ^ j) (hkq : multiIndexAbs k ≤ q) (hq : 0 < q) :
    (displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2 ≤
      (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2) ^ ((multiIndexAbs k : ℝ) / q) := by
  set d : ℝ := |((x.1 i - x₀.1 i : ℤ) : ℝ)| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hmono : |(displacementMonomial k (x.1 - x₀.1) : ℝ)| ≤ d ^ multiIndexAbs k := by
    rw [displacementMonomial, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum, Int.cast_prod, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
    rw [Int.cast_pow, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    have h1 : (x.1 j - x₀.1 j).natAbs ≤ (x.1 i - x₀.1 i).natAbs := by
      rw [(Finset.mem_filter.1 hx).2]
      exact Finset.le_sup (f := fun j => (x.1 j - x₀.1 j).natAbs) (Finset.mem_univ j)
    have h2 : |x.1 j - x₀.1 j| ≤ |x.1 i - x₀.1 i| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast h1
    rw [hd, Pi.sub_apply]
    exact_mod_cast h2
  have hbase : ((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2 = ((d / γ 1) ^ 2) ^ q := by
    rw [hpow q le_rfl, hd, div_pow, div_pow, sq_abs, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm q 2]
  have hrpow : (((d / γ 1) ^ 2) ^ q) ^ ((multiIndexAbs k : ℝ) / q) = ((d / γ 1) ^ 2) ^ multiIndexAbs k := by
    rw [← Real.rpow_natCast ((d / γ 1) ^ 2) q, ← Real.rpow_mul (sq_nonneg _),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne'), Real.rpow_natCast]
  rw [hbase, hrpow, hpow _ hkq, ← pow_mul (γ 1), ← pow_mul (d / γ 1), mul_comm 2, div_pow]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hγ.le _)
  rw [← sq_abs, pow_mul d]
  exact pow_le_pow_left₀ (abs_nonneg _) hmono 2

end QD.M4Columns
