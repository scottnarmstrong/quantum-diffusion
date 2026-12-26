module

public import QD.Proofs.PHomresp.SigPart

/-!
# Proposition 16.3: the mass part of the residual

"`ϖ` is replaced by `ϖ_J` up to `CJ^{-3}` (`QD.M11Interior.Stmt`), and `ϖ_J - ρ_J = ∂*Σ₀ + Y₀` (16.26); summing by parts
puts the difference on `conj(u') h_r`."

For a site function `h` decaying like the weight, with differences `2^{10}P wt/r`, vanishing off the inner far sites of `Λ`, a mass
`ϖ` within `εI` of `m` at the far sites, and `m - ρ = ∑_k ∂*_k S₀,_k + Y₀`:
`∑_x conj(u'(x))(ϖ(x) - ρ)h(x)` is the sum of the four pieces of `massSplit` (`mass_eq`), each bounded in `norm_mass_le`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {Λ : Finset Site}

lemma siteValue_coe (u : Λ → ℂ) (x : Λ) : siteValue u x.1 = u x := by
  simp [siteValue, x.2]

/-- **The mass part, split.** -/
theorem mass_eq (u : Λ → ℂ) (ϖ : Λ → ℂ) (ρ : ℝ) (m : Site → ℝ) (S0 : Site → Fin 3 → ℝ) (Y0 : Site → ℝ)
    (hm : ∀ x, m x - ρ = ∑ k, (S0 (x - coordVec k) k - S0 x k) + Y0 x) (h : Site → ℂ)
    (hvan : ∀ x, h x ≠ 0 → IsInner Λ x) :
    ∑ x : Λ, conj (u x) * ((ϖ x - ρ) * h x.1) =
      (∑ x : Λ, conj (u x) * ((ϖ x - m x.1) * h x.1)) +
      (∑ k, ∑ x ∈ Λ, (S0 x k : ℂ) * (conj (siteValue u (x + coordVec k) - siteValue u x) * h (x + coordVec k) +
          conj (siteValue u x) * (h (x + coordVec k) - h x))) +
      ∑ x : Λ, conj (u x) * ((Y0 x.1 : ℂ) * h x.1) := by
  set U := siteValue u with hU
  have hz : ∀ x k, x ∉ Λ → h x = 0 ∧ h (x + coordVec k) = 0 := fun x k hx => by
    constructor
    · by_contra hh
      exact hx (hvan x hh).1
    · by_contra hh
      have := ((hvan _ hh).2 k k).2.2
      rw [add_sub_cancel_right] at this
      exact hx this
  set H : Site → ℂ := fun x => conj (U x) * h x with hH
  have hHfin : (Function.support H).Finite := support_finite_of (S := Λ) fun x hx => by
    simp [hH, (hz x 0 hx).1]
  have hfin1 : ∀ k, (Function.support fun x => H x * (S0 x k : ℂ)).Finite := fun k =>
    hHfin.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have hfin2 : ∀ k, (Function.support fun x => H x * (S0 (x - coordVec k) k : ℂ)).Finite := fun k =>
    hHfin.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have hfin3 : ∀ k, (Function.support fun x => H (x + coordVec k) * (S0 x k : ℂ)).Finite := fun k =>
    (hHfin.preimage (Function.Injective.injOn (add_left_injective (coordVec k)))).subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  -- summation by parts of the divergence
  have hsbp : ∀ k, ∑ᶠ x, H x * ((S0 (x - coordVec k) k : ℂ) - S0 x k) =
      ∑ x ∈ Λ, (S0 x k : ℂ) * (conj (U (x + coordVec k) - U x) * h (x + coordVec k) +
        conj (U x) * (h (x + coordVec k) - h x)) := fun k => by
    simp only [mul_sub]
    rw [finsum_sub_distrib (hfin2 k) (hfin1 k)]
    rw [← finsum_add_right (fun x => H x * (S0 (x - coordVec k) k : ℂ)) (coordVec k)]
    simp only [add_sub_cancel_right]
    rw [← finsum_sub_distrib (hfin3 k) (hfin1 k)]
    refine (sum_eq_finsum Λ (F := fun x => H (x + coordVec k) * (S0 x k : ℂ) - H x * (S0 x k : ℂ))
      fun x hx => ?_).symm.trans ?_
    · simp [hH, (hz x k hx).1, (hz x k hx).2]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hH, map_sub]
      ring
  set dv : Site → ℝ := fun x => ∑ k, (S0 (x - coordVec k) k - S0 x k) with hdv
  have hdiv : ∑ x : Λ, conj (u x) * ((dv x.1 : ℂ) * h x.1) =
      ∑ k, ∑ᶠ x, H x * ((S0 (x - coordVec k) k : ℂ) - S0 x k) := by
    have h1 : ∑ x : Λ, conj (u x) * ((dv x.1 : ℂ) * h x.1) = ∑ x ∈ Λ, conj (U x) * ((dv x : ℂ) * h x) := by
      rw [← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun x _ => by rw [hU, siteValue_coe]
    have h2 : ∀ k, ∑ᶠ x, H x * ((S0 (x - coordVec k) k : ℂ) - S0 x k) =
        ∑ x ∈ Λ, H x * ((S0 (x - coordVec k) k : ℂ) - S0 x k) := fun k =>
      (sum_eq_finsum Λ fun x hx => by simp [hH, (hz x 0 hx).1]).symm
    rw [h1, Finset.sum_congr rfl fun k _ => h2 k]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hH, hdv]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← Finset.sum_congr rfl fun k _ => hsbp k, ← hdiv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hm x.1
  have e : (ϖ x - ρ) = (ϖ x - m x.1) + ((dv x.1 : ℂ) + (Y0 x.1 : ℂ)) := by
    rw [← Complex.ofReal_add, hdv, ← this]
    push_cast
    ring
  rw [e]
  ring

/-- The summed-by-parts mass piece, bounded termwise. -/
theorem norm_massT2_le {P r : ℝ} (hr : 1 ≤ r) (U h : Site → ℂ) (S0 : Site → Fin 3 → ℝ) (Dk : Site → Fin 3 → ℝ)
    (hh0 : ∀ x, ‖h x‖ ≤ P * wt r x) (hh1 : ∀ x k, ‖h (x + coordVec k) - h x‖ ≤ 2 ^ 10 * P * wt r x / r)
    (hU1 : ∀ x k, h (x + coordVec k) ≠ 0 → ‖U (x + coordVec k) - U x‖ ≤ Dk x k) (hDk : ∀ x k, 0 ≤ Dk x k) :
    ‖∑ k, ∑ x ∈ Λ, (S0 x k : ℂ) * (conj (U (x + coordVec k) - U x) * h (x + coordVec k) +
        conj (U x) * (h (x + coordVec k) - h x))‖ ≤
      2 ^ 10 * P * ∑ k, ∑ x ∈ Λ, |S0 x k| * wt r x * (Dk x k + ‖U x‖ / r) := by
  have hr0 : 0 < r := by linarith
  have hP : 0 ≤ P := by
    have h1 := hh0 0
    have hw := wt_pos hr0 0
    by_contra hneg
    push Not at hneg
    have : P * wt r 0 < 0 := mul_neg_of_neg_of_pos hneg hw
    linarith [norm_nonneg (h 0)]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hw := (wt_pos hr0 x).le
  have hnext : ‖h (x + coordVec k)‖ ≤ 2 ^ 10 * P * wt r x := by
    refine (hh0 _).trans ?_
    have := wt_le_mul hr0 (x := x + coordVec k) (y := x) (by rw [add_sub_cancel_left, site_norm_coordVec]; exact hr)
    nlinarith
  have hA : ‖conj (U (x + coordVec k) - U x) * h (x + coordVec k)‖ ≤ Dk x k * (2 ^ 10 * P * wt r x) := by
    rw [norm_mul, Complex.norm_conj]
    by_cases h0 : h (x + coordVec k) = 0
    · rw [h0, norm_zero, mul_zero]
      have := hDk x k
      positivity
    · exact mul_le_mul (hU1 x k h0) hnext (norm_nonneg _) (hDk x k)
  have hB : ‖conj (U x) * (h (x + coordVec k) - h x)‖ ≤ ‖U x‖ * (2 ^ 10 * P * wt r x / r) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hh1 x k) (norm_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |S0 x k| * ‖conj (U (x + coordVec k) - U x) * h (x + coordVec k) + conj (U x) * (h (x + coordVec k) - h x)‖
      ≤ |S0 x k| * (Dk x k * (2 ^ 10 * P * wt r x) + ‖U x‖ * (2 ^ 10 * P * wt r x / r)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) (abs_nonneg _)
    _ = 2 ^ 10 * P * (|S0 x k| * wt r x * (Dk x k + ‖U x‖ / r)) := by ring

end QD.PHomresp
