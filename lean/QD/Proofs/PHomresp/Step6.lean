module

public import QD.Proofs.PHomresp.ErrU
public import QD.Proofs.PHomresp.Riemann

/-!
# Proposition 16.3: Step 6, the averages of the masses

"Finally `r^{-3}∑_x ϖ_x(f_2ū)_r(x) - ρ_J∫f_2ū` … Replace `ϖ` by `ϖ_J` (Lemma 16.7), write `ϖ_J - ρ_J = div Σ₀ + Y₀`,
sum by parts against the smooth `(f_2ū)_r`, and compare the Riemann sum with the integral. … The same holds with `υ`."

* `mass_avg_le`: `|r^{-3}∑(ϖ - ρ)h| ≤ 27εM Ph + 3·2^{15}·27 Ph K₅/r + 2^5·27 Ph K₆` for `h` decaying like `Ph wt`, by `mass_eq` with
  `u' = 1` and the weighted `ℓ¹` estimate `sum_wt_abs_le`.
* `avg_mass_le`: with the Riemann sum `riemann_sum_le`, the bound on `r^{-3}∑ϖh - ρ∫F` for `h = F_r`.
* `avg_upsilon_le`: the same with `υ` in place of `ϖ` (`norm_mass_sub_le`).
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

lemma rpow_neg_three_cube_le {r : ℝ} (hr : 1 ≤ r) : r ^ (-3 : ℤ) * (1 + 2 * r) ^ 3 ≤ 27 := by
  have hr0 : 0 < r := by linarith
  have h := one_add_two_mul_cube_le hr
  rw [zpow_neg, zpow_ofNat, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **The mass part with `u' = 1`.** -/
theorem mass_avg_le {r Ph εM K₅ K₆ ρ : ℝ} (hr : 1 ≤ r) (hPh : 0 ≤ Ph) (hεM0 : 0 ≤ εM) (hK₅ : 0 ≤ K₅) (hK₆ : 0 ≤ K₆)
    (ϖ : Λ → ℂ) (m : Site → ℝ) (S0 : Site → Fin 3 → ℝ) (Y0 : Site → ℝ)
    (hm : ∀ x, m x - ρ = ∑ k, (S0 (x - coordVec k) k - S0 x k) + Y0 x) (h : Site → ℂ)
    (hh0 : ∀ x, ‖h x‖ ≤ Ph * wt r x) (hh1 : ∀ x k, ‖h (x + coordVec k) - h x‖ ≤ 2 ^ 10 * Ph * wt r x / r)
    (hvan : ∀ x, h x ≠ 0 → IsInner Λ x) (hεM : ∀ x : Λ, h x.1 ≠ 0 → ‖ϖ x - m x.1‖ ≤ εM)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (hS0 : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => S0 x k) ≤ K₅)
    (hY0 : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y0 x) ≤ K₆) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (ϖ x - ρ) * h x.1‖ ≤
      27 * (εM * Ph) + 27 * (3 * 2 ^ 15 * Ph * K₅ / r) + 27 * (2 ^ 5 * Ph * K₆) := by
  have hr0 : 0 < r := by linarith
  have e := mass_eq (fun _ => (1 : ℂ)) ϖ ρ m S0 Y0 hm h hvan
  simp only [map_one, one_mul] at e
  have hsw : ∑ x : Λ, wt r x.1 ≤ (1 + 2 * r) ^ 3 := by
    rw [Finset.sum_coe_sort Λ (fun x => wt r x)]
    exact sum_wt_le hr0 Λ
  -- the three terms
  have b1 : ‖∑ x : Λ, (ϖ x - m x.1) * h x.1‖ ≤ εM * Ph * (1 + 2 * r) ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x : Λ, ‖(ϖ x - m x.1) * h x.1‖ ≤ ∑ x : Λ, εM * Ph * wt r x.1 := Finset.sum_le_sum fun x _ => by
          by_cases hx : h x.1 = 0
          · rw [hx, mul_zero, norm_zero]
            have := (wt_pos hr0 x.1).le
            positivity
          · rw [norm_mul, mul_assoc]
            exact mul_le_mul (hεM x hx) (hh0 x.1) (norm_nonneg _) hεM0
      _ = εM * Ph * ∑ x : Λ, wt r x.1 := by rw [Finset.mul_sum]
      _ ≤ εM * Ph * (1 + 2 * r) ^ 3 := mul_le_mul_of_nonneg_left hsw (by positivity)
  have b2 : ‖∑ k, ∑ x ∈ Λ, (S0 x k : ℂ) * (conj (siteValue (fun _ : Λ => (1 : ℂ)) (x + coordVec k) -
      siteValue (fun _ : Λ => (1 : ℂ)) x) * h (x + coordVec k) +
        conj (siteValue (fun _ : Λ => (1 : ℂ)) x) * (h (x + coordVec k) - h x))‖ ≤
      3 * 2 ^ 15 * Ph * K₅ / r * (1 + 2 * r) ^ 3 := by
    have hpt : ∀ k, ∀ x ∈ Λ, ‖(S0 x k : ℂ) * (conj (siteValue (fun _ : Λ => (1 : ℂ)) (x + coordVec k) -
        siteValue (fun _ : Λ => (1 : ℂ)) x) * h (x + coordVec k) +
          conj (siteValue (fun _ : Λ => (1 : ℂ)) x) * (h (x + coordVec k) - h x))‖ ≤
        2 ^ 10 * Ph / r * (wt r x * |S0 x k|) := by
      intro k x hx
      have hsx : siteValue (fun _ : Λ => (1 : ℂ)) x = 1 := siteValue_coe (fun _ : Λ => (1 : ℂ)) ⟨x, hx⟩
      have h1 : conj (siteValue (fun _ : Λ => (1 : ℂ)) (x + coordVec k) - siteValue (fun _ : Λ => (1 : ℂ)) x) *
          h (x + coordVec k) = 0 := by
        by_cases hz : h (x + coordVec k) = 0
        · rw [hz, mul_zero]
        · have hin := (hvan _ hz).1
          rw [siteValue_coe (fun _ : Λ => (1 : ℂ)) ⟨_, hin⟩, hsx, sub_self, map_zero, zero_mul]
      rw [h1, zero_add, hsx, map_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |S0 x k| * ‖h (x + coordVec k) - h x‖ ≤ |S0 x k| * (2 ^ 10 * Ph * wt r x / r) :=
            mul_le_mul_of_nonneg_left (hh1 x k) (abs_nonneg _)
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖∑ x ∈ Λ, _‖ ≤ ∑ k : Fin 3, 2 ^ 10 * Ph / r * (2 ^ 5 * K₅ * (1 + 2 * r) ^ 3) :=
          Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun x hx => hpt k x hx).trans <| by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_wt_abs_le hr0 hK₅ Pt (fun x => S0 x k) hdiam (hS0 k)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have b3 : ‖∑ x : Λ, (Y0 x.1 : ℂ) * h x.1‖ ≤ 2 ^ 5 * Ph * K₆ * (1 + 2 * r) ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x : Λ, ‖(Y0 x.1 : ℂ) * h x.1‖ ≤ ∑ x : Λ, Ph * (wt r x.1 * |Y0 x.1|) := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |Y0 x.1| * ‖h x.1‖ ≤ |Y0 x.1| * (Ph * wt r x.1) := mul_le_mul_of_nonneg_left (hh0 x.1) (abs_nonneg _)
            _ = _ := by ring
      _ = Ph * ∑ x ∈ Λ, wt r x * |Y0 x| := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun x => wt r x * |Y0 x|)]
      _ ≤ Ph * (2 ^ 5 * K₆ * (1 + 2 * r) ^ 3) :=
          mul_le_mul_of_nonneg_left (sum_wt_abs_le hr0 hK₆ Pt Y0 hdiam hY0) hPh
      _ = _ := by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc := rpow_neg_three_cube_le hr
  have hrp : 0 ≤ r ^ (-3 : ℤ) := by positivity
  have hsum := add_le_add (add_le_add b1 b2) b3
  have htri := norm_add₃_le (a := ∑ x : Λ, (ϖ x - m x.1) * h x.1) (b := ∑ k, ∑ x ∈ Λ, (S0 x k : ℂ) *
      (conj (siteValue (fun _ : Λ => (1 : ℂ)) (x + coordVec k) - siteValue (fun _ : Λ => (1 : ℂ)) x) *
        h (x + coordVec k) + conj (siteValue (fun _ : Λ => (1 : ℂ)) x) * (h (x + coordVec k) - h x)))
    (c := ∑ x : Λ, (Y0 x.1 : ℂ) * h x.1)
  have hX : 0 ≤ εM * Ph + 3 * 2 ^ 15 * Ph * K₅ / r + 2 ^ 5 * Ph * K₆ := by positivity
  calc r ^ (-3 : ℤ) * ‖_‖ ≤ r ^ (-3 : ℤ) * ((εM * Ph + 3 * 2 ^ 15 * Ph * K₅ / r + 2 ^ 5 * Ph * K₆) * (1 + 2 * r) ^ 3) :=
        mul_le_mul_of_nonneg_left (htri.trans (hsum.trans_eq (by ring))) hrp
    _ = (r ^ (-3 : ℤ) * (1 + 2 * r) ^ 3) * (εM * Ph + 3 * 2 ^ 15 * Ph * K₅ / r + 2 ^ 5 * Ph * K₆) := by ring
    _ ≤ 27 * (εM * Ph + 3 * 2 ^ 15 * Ph * K₅ / r + 2 ^ 5 * Ph * K₆) := mul_le_mul_of_nonneg_right hc hX
    _ = _ := by ring

/-- **Step 6 for `ϖ`**: the mass part and the Riemann sum. -/
theorem avg_mass_le {r Ph εM K₅ K₆ ρ L K : ℝ} (hr : 1 ≤ r) (hPh : 0 ≤ Ph) (hεM0 : 0 ≤ εM) (hK₅ : 0 ≤ K₅) (hK₆ : 0 ≤ K₆)
    (ϖ : Λ → ℂ) (m : Site → ℝ) (S0 : Site → Fin 3 → ℝ) (Y0 : Site → ℝ)
    (hm : ∀ x, m x - ρ = ∑ k, (S0 (x - coordVec k) k - S0 x k) + Y0 x) {F : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hFd : Differentiable ℝ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L) (hK0 : 0 ≤ K) (hK : ∀ y, K < ‖y‖ → F y = 0)
    (hS : ∀ x, Site.norm x ≤ r * (K + 2) → x ∈ Λ)
    (hh0 : ∀ x, ‖F (samplePt r x)‖ ≤ Ph * wt r x)
    (hh1 : ∀ x k, ‖F (samplePt r (x + coordVec k)) - F (samplePt r x)‖ ≤ 2 ^ 10 * Ph * wt r x / r)
    (hvan : ∀ x, F (samplePt r x) ≠ 0 → IsInner Λ x) (hεM : ∀ x : Λ, F (samplePt r x.1) ≠ 0 → ‖ϖ x - m x.1‖ ≤ εM)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (hS0 : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => S0 x k) ≤ K₅)
    (hY0 : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y0 x) ≤ K₆) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, ϖ x * F (samplePt r x.1) - (ρ : ℂ) * ∫ y, F y‖ ≤
      27 * (εM * Ph) + 27 * (3 * 2 ^ 15 * Ph * K₅ / r) + 27 * (2 ^ 5 * Ph * K₆) + |ρ| * (2 * (2 * K + 5) ^ 3 * L / r) := by
  have h1 := mass_avg_le hr hPh hεM0 hK₅ hK₆ ϖ m S0 Y0 hm (fun x => F (samplePt r x)) hh0 hh1 hvan hεM Pt hdiam hS0 hY0
  have h2 := riemann_sum_le hFd hL hK0 hK hr Λ hS
  have e : ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, ϖ x * F (samplePt r x.1) - (ρ : ℂ) * ∫ y, F y =
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (ϖ x - ρ) * F (samplePt r x.1) +
        (ρ : ℂ) * ((((r ^ 3)⁻¹ : ℝ) : ℂ) * ∑ x ∈ Λ, F (samplePt r x) - ∫ y, F y) := by
    rw [zpow_neg, zpow_ofNat, ← Finset.sum_coe_sort Λ (fun x => F (samplePt r x))]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- **Step 6 for `υ`**: the masses `ϖ` and `υ` have the same averages against smooth fields. -/
theorem avg_upsilon_le {c₀ : Site} {n ℓ : ℕ} {r κ D X : ℝ} (hr : 1 ≤ r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ)
    (hD : 0 ≤ D) (υ : cube c₀ n → ℝ)
    (hκ : ∀ x : cube c₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube c₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist x y ≤ ℓ → ‖F x - F y‖ ≤ D * wt r y) (Z : ℂ)
    (hϖ : ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube c₀ n,
      transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x * F x.1 - Z‖ ≤ X) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube c₀ n, (υ x : ℂ) * F x.1 - Z‖ ≤ X + 27 * (D * √(2 ^ 10 * κ)) := by
  have hr0 : 0 < r := by linarith
  have h := norm_mass_sub_le hr0 hℓ hκ0 hD υ hκ F hF
  have e : ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube c₀ n, (υ x : ℂ) * F x.1 - Z =
      (((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : cube c₀ n,
        transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x * F x.1 - Z) -
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * (∑ x : cube c₀ n, transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x *
        F x.1 - ∑ x : cube c₀ n, (υ x : ℂ) * F x.1) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add hϖ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc := rpow_neg_three_cube_le hr
  have e2 : √(2 ^ 10 * κ * (1 + 2 * r) ^ 3) * √((1 + 2 * r) ^ 3) = √(2 ^ 10 * κ) * (1 + 2 * r) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [e2] at h
  calc r ^ (-3 : ℤ) * ‖_‖ ≤ r ^ (-3 : ℤ) * (D * (√(2 ^ 10 * κ) * (1 + 2 * r) ^ 3)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (r ^ (-3 : ℤ) * (1 + 2 * r) ^ 3) * (D * √(2 ^ 10 * κ)) := by ring
    _ ≤ 27 * (D * √(2 ^ 10 * κ)) := mul_le_mul_of_nonneg_right hc (by positivity)

end QD.PHomresp
