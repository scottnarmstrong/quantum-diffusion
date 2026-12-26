module

public import QD.Proofs.PHomresp.MassPart
public import QD.Proofs.PHomresp.FormNum

/-!
# Proposition 16.3: the mass part of the residual as a number

"Both smooth factors are supported in the interior and (16.19) replaces `ϖ` by `ϖ_J` with error at most `PJ^{-3}`. …
`|⟨u', (ϖ_J - ρ_J)(ζΨ̃_r - f_r)⟩_{(r)}| ≤ P(R/r + J^{-c_av})`. The part tested against `Jw'` is at most `PJ/r` … Against `v'` use
the second equation of (16.26). The residual `Y_0` contributes at most `PJ^{-c_av}` by (16.31). Sum the divergence
by parts. A difference on `v'` has norm at most `1/r` and is paired with `Σ_0` times the smooth factor. A difference on the smooth
factor is bounded by `(P/r)(1 + |x|/r)^{-10}` and leaves a translate of `v'`. Each term is at most `PR/r` by (16.30) and
(16.36)."

`mass_numeric`: with `|h| ≤ P_h wt`, `|ϖ - m| ≤ ε_M` where `h ≠ 0`, the cell bounds `K₅` of `Σ_0` and `K₆` of `Y_0`,
`|r^{-3}∑ conj(u')(ϖ - ρ)h| ≤ 2^{21} P_h (ε_M + K₅(1 + J)/r + K₆) t`. `pair_wt_le` is the pairing with a field bounded by `B wt`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {Λ : Finset Site}

/-- Pairing with a field bounded by `B wt`. -/
lemma pair_wt_le {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (φ ψ : Λ → ℂ) (hψ : ∀ x : Λ, ‖ψ x‖ ≤ B * wt r x.1) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (φ x) * ψ x‖ ≤ 6 * B * scaledNorm r φ := by
  have hr0 : 0 < r := by linarith
  refine (norm_scaled_pair_le hr0 φ ψ).trans ?_
  have h1 : √(∑ x, ‖ψ x‖ ^ 2) ≤ B * √((1 + 2 * r) ^ 3) := by
    refine le_mul_sqrt_of_sq_le hB ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ x, ‖ψ x‖ ^ 2 ≤ ∑ x : Λ, B ^ 2 * wt r x.1 := Finset.sum_le_sum fun x _ => by
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hψ x) 2
          rw [mul_pow] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith [wt_pos hr0 x.1, wt_le_one hr0 x.1]) (sq_nonneg _))
      _ = B ^ 2 * ∑ x ∈ Λ, wt r x := by rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun x => wt r x)]
      _ ≤ B ^ 2 * (1 + 2 * r) ^ 3 := mul_le_mul_of_nonneg_left (sum_wt_le hr0 _) (sq_nonneg _)
  have h6 := geom_le' hr
  have hs := scaledNorm_nonneg hr0 φ
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  calc scaledNorm r φ * ((r * √r)⁻¹ * √(∑ x, ‖ψ x‖ ^ 2)) ≤ scaledNorm r φ * ((r * √r)⁻¹ * (B * √((1 + 2 * r) ^ 3))) := by
        gcongr
    _ = scaledNorm r φ * B * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
    _ ≤ scaledNorm r φ * B * 6 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hs hB)
    _ = 6 * B * scaledNorm r φ := by ring

lemma sqrt_sum_add_le_real (s : Finset Site) (f g : Site → ℝ) :
    √(∑ x ∈ s, (f x + g x) ^ 2) ≤ √(∑ x ∈ s, f x ^ 2) + √(∑ x ∈ s, g x ^ 2) := by
  have hf := Real.sqrt_nonneg (∑ x ∈ s, f x ^ 2)
  have hg := Real.sqrt_nonneg (∑ x ∈ s, g x ^ 2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have e : ∑ x ∈ s, (f x + g x) ^ 2 = ∑ x ∈ s, f x ^ 2 + 2 * ∑ x ∈ s, f x * g x + ∑ x ∈ s, g x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

lemma siteValue_add_smul (v w : Λ → ℂ) (J : ℂ) (x : Site) :
    siteValue (v + J • w) x = siteValue v x + J * siteValue w x := by
  unfold siteValue
  split_ifs <;> simp

lemma sum_norm_pOf_sq_le (v' w' : Λ → ℂ) (e : Site) (c : Option (Fin 3)) :
    √(∑ x ∈ Λ, ‖pOf Λ v' w' (x + e) c‖ ^ 2) ≤ cn Λ (pOf Λ v' w') :=
  Real.sqrt_le_iff.2 ⟨cn_nonneg _, sum_shift_norm_sq_le _ (pOf_supp v' w') e c⟩

lemma massT1_le {r Ph εM : ℝ} (hr : 1 ≤ r) (hPh : 0 ≤ Ph) (hεM0 : 0 ≤ εM) (u ϖ : Λ → ℂ) (m : Site → ℝ) (h : Site → ℂ)
    (hh0 : ∀ x, ‖h x‖ ≤ Ph * wt r x) (hεM : ∀ x : Λ, h x.1 ≠ 0 → ‖ϖ x - m x.1‖ ≤ εM) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (u x) * ((ϖ x - m x.1) * h x.1)‖ ≤ 6 * (εM * Ph) * scaledNorm r u := by
  refine pair_wt_le hr (mul_nonneg hεM0 hPh) u _ fun x => ?_
  by_cases hx : h x.1 = 0
  · rw [hx, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hεM0 hPh) (wt_pos (by linarith) _).le
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hεM x hx) (hh0 x.1) (norm_nonneg _) hεM0

lemma massT3_le {r Ph K₆ : ℝ} (hr : 1 ≤ r) (hPh : 0 ≤ Ph) (hK₆ : 0 ≤ K₆) (u : Λ → ℂ) (Y0 : Site → ℝ) (h : Site → ℂ)
    (hh0 : ∀ x, ‖h x‖ ≤ Ph * wt r x) (Pt : Finpartition Λ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (hY0 : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y0 x) ≤ K₆) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (u x) * ((Y0 x.1 : ℂ) * h x.1)‖ ≤ 6 * (Ph * (2 ^ 5 * K₆)) * scaledNorm r u := by
  have hr0 : 0 < r := by linarith
  refine (norm_scaled_pair_le hr0 u _).trans ?_
  have h1 : √(∑ x : Λ, ‖(Y0 x.1 : ℂ) * h x.1‖ ^ 2) ≤ Ph * √(∑ x ∈ Λ, (wt r x * Y0 x) ^ 2) := by
    rw [← Real.sqrt_sq hPh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort Λ (fun x => Ph ^ 2 * (wt r x * Y0 x) ^ 2)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hh0 x.1) 2
    calc |Y0 x.1| ^ 2 * ‖h x.1‖ ^ 2 ≤ |Y0 x.1| ^ 2 * (Ph * wt r x.1) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = Ph ^ 2 * (wt r x.1 * Y0 x.1) ^ 2 := by rw [sq_abs]; ring
  have h3 := sqrt_sum_wt_sq_le hr0 Pt hdiam Y0 hK₆ hY0
  have h6 := geom_le' hr
  have hs := scaledNorm_nonneg hr0 u
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  calc scaledNorm r u * ((r * √r)⁻¹ * √(∑ x : Λ, ‖(Y0 x.1 : ℂ) * h x.1‖ ^ 2))
      ≤ scaledNorm r u * ((r * √r)⁻¹ * (Ph * (2 ^ 5 * K₆ * √((1 + 2 * r) ^ 3)))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hPh)
    _ = scaledNorm r u * (Ph * (2 ^ 5 * K₆)) * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
    _ ≤ scaledNorm r u * (Ph * (2 ^ 5 * K₆)) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

lemma massT2_le {r J Ph K₅ : ℝ} (hr : 1 ≤ r) (hJ : 0 ≤ J) (hPh : 0 ≤ Ph) (hK₅ : 0 ≤ K₅) (v' w' : Λ → ℂ)
    (S0 : Site → Fin 3 → ℝ) (h : Site → ℂ) (hh0 : ∀ x, ‖h x‖ ≤ Ph * wt r x)
    (hh1 : ∀ x k, ‖h (x + coordVec k) - h x‖ ≤ 2 ^ 10 * Ph * wt r x / r) (hvan : ∀ x, h x ≠ 0 → IsInner Λ x)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (hS0 : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => S0 x k) ≤ K₅) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ k, ∑ x ∈ Λ, (S0 x k : ℂ) *
        (conj (siteValue (v' + (J : ℂ) • w') (x + coordVec k) - siteValue (v' + (J : ℂ) • w') x) * h (x + coordVec k) +
          conj (siteValue (v' + (J : ℂ) • w') x) * (h (x + coordVec k) - h x))‖ ≤
      2 ^ 21 * Ph * (K₅ * (1 + J) / r) * tnorm r J (v', w') := by
  have hr0 : 0 < r := by linarith
  set U := siteValue (v' + (J : ℂ) • w') with hU
  set p' := pOf Λ v' w' with hp'
  set t := tnorm r J (v', w') with ht
  set N : ℝ := (1 + 2 * r) ^ 3 with hN
  have ht0 : 0 ≤ t := tnorm_nonneg hr0 J (v', w')
  have hcn : cn Λ p' ≤ √r * t := cn_le_tnorm hr0 J v' w'
  set Dk : Site → Fin 3 → ℝ := fun x k => ‖p' x (some k)‖ + J * ‖p' (x + coordVec k) none‖ + J * ‖p' x none‖ with hDk
  have hU1 : ∀ x k, h (x + coordVec k) ≠ 0 → ‖U (x + coordVec k) - U x‖ ≤ Dk x k := by
    intro x k hk
    have hin := hvan _ hk
    have hx1 : x + coordVec k ∈ Λ := hin.1
    have hx0 : x ∈ Λ := by
      have := (hin.2 k k).2.2
      rwa [add_sub_cancel_right] at this
    have e : U (x + coordVec k) - U x = p' x (some k) + (J : ℂ) * (p' (x + coordVec k) none - p' x none) := by
      rw [hU, siteValue_add_smul, siteValue_add_smul, hp', pOf_some_of v' w' hx0 hx1]
      simp only [pOf]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ, hDk]
    have := norm_sub_le (p' (x + coordVec k) none) (p' x none)
    nlinarith
  have hDk0 : ∀ x k, 0 ≤ Dk x k := fun x k => by positivity
  have hT := norm_massT2_le (Λ := Λ) hr U h S0 Dk hh0 hh1 hU1 hDk0
  -- the sums
  have hsumU : √(∑ x ∈ Λ, ‖U x‖ ^ 2) ≤ r * √r * t := by
    have e : ∑ x ∈ Λ, ‖U x‖ ^ 2 = ∑ x : Λ, ‖(v' + (J : ℂ) • w') x‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hU, siteValue_coe]
    rw [e, sqrt_sum_le_of hr0]
    exact mul_le_mul_of_nonneg_left (scaledNorm_le_tnorm hr0 J (v', w')) (by positivity)
  have hsqJ : ∀ (f : Site → ℝ), √(∑ x ∈ Λ, (J * f x) ^ 2) = J * √(∑ x ∈ Λ, f x ^ 2) := fun f => by
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]
  have hk : ∀ k, ∑ x ∈ Λ, |S0 x k| * wt r x * (Dk x k + ‖U x‖ / r) ≤
      2 ^ 5 * K₅ * √N * ((1 + 2 * J) * cn Λ p' + √r * t) := by
    intro k
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Λ (fun x => wt r x * |S0 x k|) (fun x => Dk x k + ‖U x‖ / r)
    have e1 : ∑ x ∈ Λ, |S0 x k| * wt r x * (Dk x k + ‖U x‖ / r) =
        ∑ x ∈ Λ, (wt r x * |S0 x k|) * (Dk x k + ‖U x‖ / r) := Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x ∈ Λ, (wt r x * |S0 x k|) ^ 2 = ∑ x ∈ Λ, (wt r x * S0 x k) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, mul_pow, sq_abs]
    rw [e1]
    refine hcs.trans ?_
    rw [e2]
    have hA := sqrt_sum_wt_sq_le hr0 Pt hdiam (fun x => S0 x k) hK₅ (hS0 k)
    have hB1 := sqrt_sum_add_le_real Λ (fun x => Dk x k) (fun x => ‖U x‖ / r)
    have hB2 : √(∑ x ∈ Λ, Dk x k ^ 2) ≤ (1 + 2 * J) * cn Λ p' := by
      have h1 := sqrt_sum_add_le_real Λ (fun x => ‖p' x (some k)‖ + J * ‖p' (x + coordVec k) none‖)
        (fun x => J * ‖p' x none‖)
      have h2 := sqrt_sum_add_le_real Λ (fun x => ‖p' x (some k)‖) (fun x => J * ‖p' (x + coordVec k) none‖)
      rw [hsqJ] at h1 h2
      have h3 := sum_norm_pOf_sq_le v' w' 0 (some k)
      have h4 := sum_norm_pOf_sq_le v' w' (coordVec k) none
      have h5 := sum_norm_pOf_sq_le v' w' 0 none
      simp only [add_zero] at h3 h5
      have h6 : √(∑ x ∈ Λ, ‖p' x (some k)‖ ^ 2) = √(∑ x ∈ Λ, (fun x => ‖p' x (some k)‖) x ^ 2) := rfl
      calc √(∑ x ∈ Λ, Dk x k ^ 2) ≤ √(∑ x ∈ Λ, ‖p' x (some k)‖ ^ 2) + J * √(∑ x ∈ Λ, ‖p' (x + coordVec k) none‖ ^ 2) +
            J * √(∑ x ∈ Λ, ‖p' x none‖ ^ 2) := h1.trans (add_le_add_left h2 _)
        _ ≤ cn Λ p' + J * cn Λ p' + J * cn Λ p' := by gcongr
        _ = (1 + 2 * J) * cn Λ p' := by ring
    have hB3 : √(∑ x ∈ Λ, (‖U x‖ / r) ^ 2) ≤ √r * t := by
      have e : ∑ x ∈ Λ, (‖U x‖ / r) ^ 2 = (r⁻¹) ^ 2 * ∑ x ∈ Λ, ‖U x‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hr0.le)]
      calc r⁻¹ * √(∑ x ∈ Λ, ‖U x‖ ^ 2) ≤ r⁻¹ * (r * √r * t) := mul_le_mul_of_nonneg_left hsumU (inv_nonneg.2 hr0.le)
        _ = √r * t := by field_simp
    have hB : √(∑ x ∈ Λ, (Dk x k + ‖U x‖ / r) ^ 2) ≤ (1 + 2 * J) * cn Λ p' + √r * t :=
      hB1.trans (add_le_add hB2 hB3)
    exact mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)
  have hsum3 : ∑ k, ∑ x ∈ Λ, |S0 x k| * wt r x * (Dk x k + ‖U x‖ / r) ≤
      3 * (2 ^ 5 * K₅ * √N * ((1 + 2 * J) * (√r * t) + √r * t)) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    gcongr
  have hG := geom_le hr
  have hsr : 0 ≤ √r := Real.sqrt_nonneg _
  have hsN : 0 ≤ √N := Real.sqrt_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zpow_pos hr0 _)]
  have hr3 : r ^ (-3 : ℤ) = r⁻¹ * (r ^ 2)⁻¹ := by
    rw [zpow_neg, ← mul_inv]
    norm_cast
    ring
  rw [hr3]
  calc r⁻¹ * (r ^ 2)⁻¹ * ‖_‖ ≤ r⁻¹ * (r ^ 2)⁻¹ * (2 ^ 10 * Ph * (3 * (2 ^ 5 * K₅ * √N * ((1 + 2 * J) * (√r * t) +
        √r * t)))) := by
        gcongr
        exact hT.trans (mul_le_mul_of_nonneg_left hsum3 (by positivity))
    _ = r⁻¹ * (3 * 2 ^ 15 * Ph * K₅ * (2 + 2 * J) * t) * ((r ^ 2)⁻¹ * (√r * √N)) := by ring
    _ ≤ r⁻¹ * (3 * 2 ^ 15 * Ph * K₅ * (2 + 2 * J) * t) * 6 := by
        gcongr
    _ = 36 * 2 ^ 15 * Ph * (K₅ * (1 + J) / r) * t := by ring
    _ ≤ 2 ^ 21 * Ph * (K₅ * (1 + J) / r) * t := by
        gcongr
        norm_num

/-- **The mass part as a number.** -/
theorem mass_numeric {r J Ph εM K₅ K₆ ρ : ℝ} (hr : 1 ≤ r) (hJ : 0 ≤ J) (v' w' : Λ → ℂ) (ϖ : Λ → ℂ) (m : Site → ℝ)
    (S0 : Site → Fin 3 → ℝ) (Y0 : Site → ℝ) (hm : ∀ x, m x - ρ = ∑ k, (S0 (x - coordVec k) k - S0 x k) + Y0 x)
    (h : Site → ℂ) (hh0 : ∀ x, ‖h x‖ ≤ Ph * wt r x) (hh1 : ∀ x k, ‖h (x + coordVec k) - h x‖ ≤ 2 ^ 10 * Ph * wt r x / r)
    (hvan : ∀ x, h x ≠ 0 → IsInner Λ x) (hεM0 : 0 ≤ εM) (hεM : ∀ x : Λ, h x.1 ≠ 0 → ‖ϖ x - m x.1‖ ≤ εM)
    (Pt : Finpartition Λ) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (hK₅ : 0 ≤ K₅) (hK₆ : 0 ≤ K₆)
    (hS0 : ∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => S0 x k) ≤ K₅)
    (hY0 : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y0 x) ≤ K₆) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj ((v' + (J : ℂ) • w') x) * ((ϖ x - ρ) * h x.1)‖ ≤
      2 ^ 21 * Ph * (εM + K₅ * (1 + J) / r + K₆) * tnorm r J (v', w') := by
  have hr0 : 0 < r := by linarith
  have hPh : 0 ≤ Ph := by
    have := (norm_nonneg (h 0)).trans (hh0 0)
    exact nonneg_of_mul_nonneg_left this (wt_pos hr0 0)
  set u' := v' + (J : ℂ) • w' with hu'
  set t := tnorm r J (v', w') with ht
  have ht0 : 0 ≤ t := tnorm_nonneg hr0 J (v', w')
  have hsu : scaledNorm r u' ≤ t := scaledNorm_le_tnorm hr0 J (v', w')
  have hcn : cn Λ (pOf Λ v' w') ≤ √r * t := cn_le_tnorm hr0 J v' w'
  set N : ℝ := (1 + 2 * r) ^ 3 with hN
  have hN0 : 0 ≤ N := by positivity
  rw [mass_eq u' ϖ ρ m S0 Y0 hm h hvan, mul_add, mul_add]
  have h1 := massT1_le hr hPh hεM0 u' ϖ m h hh0 hεM
  have h2 := massT2_le hr hJ hPh hK₅ v' w' S0 h hh0 hh1 hvan Pt hdiam hS0
  have h3 := massT3_le hr hPh hK₆ u' Y0 h hh0 Pt hdiam hY0
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3) |>.trans ?_
  have hK : 0 ≤ K₅ * (1 + J) / r := by positivity
  calc 6 * (εM * Ph) * scaledNorm r u' + 2 ^ 21 * Ph * (K₅ * (1 + J) / r) * t + 6 * (Ph * (2 ^ 5 * K₆)) * scaledNorm r u'
      ≤ 6 * (εM * Ph) * t + 2 ^ 21 * Ph * (K₅ * (1 + J) / r) * t + 6 * (Ph * (2 ^ 5 * K₆)) * t := by gcongr
    _ ≤ 2 ^ 21 * Ph * (εM + K₅ * (1 + J) / r + K₆) * t := by
        have a1 : 0 ≤ εM * Ph * t := by positivity
        have a2 : 0 ≤ Ph * K₆ * t := by positivity
        nlinarith

end QD.PHomresp
