module

public import QD.Proofs.M9Tails.Setup
public import Mathlib.Analysis.MeanInequalities
public import QD.Lib.SmoothBoxes
public import QD.Lib.OrbitalNorms

/-!
# Lemma 14.18, third conclusion: (G2) on one box

"The boxes have volume at least `J^{1.8}`, so (14.28) gives a root mean square change at most `J^{-0.4+γ₁}` for their
diagonal blocks. Taking reciprocals of imaginary traces loses at most `J^{4γ₁}`. Interpolate with the sup bound … raising the
root mean square bound to the power `2/1000`. The positive part is a contraction."

With `d_x = ‖G_{xx} - G̃_{xx}‖`, `‖G_{xx}‖ ≤ D` and `Im G_{xx} ⪰ D⁻¹`, both functions of the excesses satisfy
`(f - C)_+ ≤ (f̃ - C)_+ + t_x` with `t_x = min(D, 2D² d_x)`: either `f ≤ D`, or `d_x < 1/(2D)`, and then `Im g̃_x ≥ 1/(2D)` and
`|1/Im g_x - 1/Im g̃_x| ≤ 2D² d_x`. Minkowski's inequality in `L^{1000}` and `t^{1000} ≤ D^{998} t²` give the excesses; Minkowski in
`L²` the root mean square. No lower bound on `Im g̃` is needed.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A box with sides at least `ℓ ≥ 0` has at least `ℓ³` sites. -/
lemma pow_three_le_card_of_isBox {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {Q : Finset (Fin 3 → ℤ)} (hQ : IsBoxWithSidesAtLeast ℓ Q) :
    ℓ ^ 3 ≤ (Q.card : ℝ) := by
  obtain ⟨lo, hi, -, rfl, hs⟩ := hQ
  rw [QD.Lib.Smooth.card_box_eq, Fin.prod_univ_three]
  have h : ∀ i, ℓ ≤ (((hi i + 1 - lo i).toNat : ℕ) : ℝ) := fun i => by
    have h1 := hs i
    have h2 : (0 : ℤ) ≤ hi i + 1 - lo i := by
      have : (0 : ℝ) ≤ (boxSide lo hi i : ℝ) := hℓ.trans h1
      unfold boxSide at this
      have : (0 : ℤ) ≤ hi i - lo i + 1 := by exact_mod_cast this
      linarith
    have e : (((hi i + 1 - lo i).toNat : ℕ) : ℝ) = (boxSide lo hi i : ℝ) := by
      rw [boxSide, show hi i - lo i + 1 = hi i + 1 - lo i by ring]
      exact_mod_cast Int.toNat_of_nonneg h2
    rw [e]
    exact h1
  have e3 : ℓ ^ 3 = ℓ * ℓ * ℓ := by ring
  rw [e3]
  exact mul_le_mul (mul_le_mul (h 0) (h 1) hℓ (hℓ.trans (h 0))) (h 2) hℓ
    (mul_nonneg (hℓ.trans (h 0)) (hℓ.trans (h 1)))

/-- A lower bound on the imaginary part of a block gives one on its normalized trace. -/
lemma le_im_trace_of_posSemidef (hM : 1 ≤ M) {c : ℝ} (B : Matrix (Fin M) (Fin M) ℂ)
    (h : (matImPart B - ((c : ℝ) : ℂ) • 1).PosSemidef) : c ≤ ((M : ℂ)⁻¹ * ∑ a, B a a).im := by
  have hd : ∀ a, c ≤ (B a a).im := by
    intro a
    have e1 := h.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, QD.Lib.matImPart_diag, smul_eq_mul,
      mul_one] at e1
    rw [← Complex.ofReal_sub, Complex.zero_le_real] at e1
    linarith
  have e : ((M : ℂ)⁻¹ * ∑ a, B a a).im = (M : ℝ)⁻¹ * ∑ a, (B a a).im := by
    rw [show (M : ℂ)⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [e, le_inv_mul_iff₀ hM']
  calc (M : ℝ) * c = ∑ _a : Fin M, c := by simp
    _ ≤ _ := Finset.sum_le_sum fun a _ => hd a

/-- The positive part with a contraction: `f ≤ t` or `f - f' ≤ t` gives `(f - C)_+ ≤ (f' - C)_+ + t`. -/
lemma max_sub_le_add {f f' C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (h : f ≤ t ∨ f - f' ≤ t) :
    max (f - C) 0 ≤ max (f' - C) 0 + t := by
  have h0 := le_max_right (f' - C) 0
  have h1 := le_max_left (f' - C) 0
  refine max_le ?_ (by linarith only [h0, ht])
  rcases h with h | h
  · linarith only [h, hC, h0]
  · linarith only [h, h1]

/-- The normalized `L^k` norm `(|Q|⁻¹ ∑_{x ∈ Λ ∩ Q} u(x)^k)^{1/k}`, the form of `QD.excessNorm` (`k = 1000`) and of
`QD.rmsDeviation` (`k = 2`). -/
noncomputable def lpMean (k : ℕ) (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℝ) : ℝ :=
  ((∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), u x ^ k) / Q.card) ^ (1 / (k : ℝ))

lemma excessNorm_eq_lpMean (Q : Finset (Fin 3 → ℤ)) (C : ℝ) (f : Λ → ℝ) :
    excessNorm Q C f = lpMean Numbers.excessExp Q (fun x => max (f x - C) 0) := rfl

lemma rmsDeviation_eq_lpMean (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) :
    rmsDeviation Q g m = lpMean 2 Q (fun x => ‖g x - m‖) := by
  rw [rmsDeviation, lpMean, boxMean, Real.sqrt_eq_rpow, Nat.cast_ofNat]

/-- Minkowski's inequality for the normalized `L^k` norm with a variable error. -/
lemma lpMean_le_add {k : ℕ} (hk : 1 ≤ k) (Q : Finset (Fin 3 → ℤ)) {u w t : Λ → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, 0 ≤ t x) (h : ∀ x, u x ≤ w x + t x) :
    lpMean k Q u ≤ lpMean k Q w + lpMean k Q t := by
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hF
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 0 < 1 / (k : ℝ) := by positivity
  have hsum : ∀ v : Λ → ℝ, (∀ x, 0 ≤ v x) → 0 ≤ ∑ x ∈ F, v x ^ k := fun v hv =>
    Finset.sum_nonneg fun x _ => pow_nonneg (hv x) _
  have habs : ∀ v : Λ → ℝ, (∀ x, 0 ≤ v x) → ∑ x ∈ F, |v x| ^ (k : ℝ) = ∑ x ∈ F, v x ^ k := fun v hv =>
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hv x), Real.rpow_natCast]
  have h1 : (∑ x ∈ F, u x ^ k) ^ (1 / (k : ℝ)) ≤ (∑ x ∈ F, |w x + t x| ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
    refine Real.rpow_le_rpow (hsum u hu) (Finset.sum_le_sum fun x _ => ?_) hq.le
    rw [abs_of_nonneg (add_nonneg (hw x) (ht x)), Real.rpow_natCast]
    exact pow_le_pow_left₀ (hu x) (h x) k
  have h2 := Real.Lp_add_le F w t hp
  rw [habs w hw, habs t ht] at h2
  have hc : 0 ≤ ((Q.card : ℝ)⁻¹) ^ (1 / (k : ℝ)) := Real.rpow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have hmul : ∀ v : Λ → ℝ, (∀ x, 0 ≤ v x) →
      lpMean k Q v = (∑ x ∈ F, v x ^ k) ^ (1 / (k : ℝ)) * ((Q.card : ℝ)⁻¹) ^ (1 / (k : ℝ)) := fun v hv => by
    rw [lpMean, ← hF, div_eq_mul_inv, Real.mul_rpow (hsum v hv) (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [hmul u hu, hmul w hw, hmul t ht, ← add_mul]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hc

/-- The normalized `L^{k+2}` norm of `t ≤ D` with `t ≤ K d` is at most `(D^k K² ∑ d² / |Q|)^{1/(k+2)}`. -/
lemma lpMean_le_of_sq {k : ℕ} (Q : Finset (Fin 3 → ℤ)) {t d : Λ → ℝ} {D K Ω : ℝ} (hD : 0 ≤ D ^ k)
    (ht : ∀ x, 0 ≤ t x) (htD : ∀ x, t x ^ k ≤ D ^ k) (htd : ∀ x, t x ≤ K * d x) (hd : ∑ x, d x ^ 2 ≤ Ω ^ 2) :
    lpMean (k + 2) Q t ≤ (D ^ k * K ^ 2 * Ω ^ 2 / Q.card) ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
  rw [lpMean]
  refine Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg (ht x) _)
    (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity)
  have hpt : ∀ x, t x ^ (k + 2) ≤ D ^ k * K ^ 2 * d x ^ 2 := fun x => by
    rw [pow_add]
    have h1 : t x ^ k ≤ D ^ k := htD x
    have h2 : t x ^ 2 ≤ K ^ 2 * d x ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (ht x) (htd x) 2
    rw [mul_assoc]
    exact mul_le_mul h1 h2 (pow_nonneg (ht x) _) hD
  calc ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), t x ^ (k + 2)
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), D ^ k * K ^ 2 * d x ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ ≤ ∑ x, D ^ k * K ^ 2 * d x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by
          have := sq_nonneg (d x)
          positivity
    _ = D ^ k * K ^ 2 * ∑ x, d x ^ 2 := by rw [Finset.mul_sum]
    _ ≤ D ^ k * K ^ 2 * Ω ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)

/-- The pointwise error of the excesses: `t = min(D, 2D² d)` dominates both changes. -/
lemma excess_pointwise {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) {f f' d : ℝ} {z zt : ℂ} (hd : ‖z - zt‖ ≤ d)
    (hf : f = (z.im)⁻¹) (hf' : f' = (zt.im)⁻¹) (hz : D⁻¹ ≤ z.im) :
    max (f - C) 0 ≤ max (f' - C) 0 + min D (2 * D ^ 2 * d) := by
  have hD0 : 0 < D := by linarith
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hzpos : 0 < z.im := (inv_pos.2 hD0).trans_le hz
  have hfD : f ≤ D := by
    rw [hf]
    exact (inv_le_comm₀ hzpos hD0).2 hz
  refine max_sub_le_add hC (le_min hD0.le (by positivity)) ?_
  rcases le_total D (2 * D ^ 2 * d) with h | h
  · left
    rw [min_eq_left h]
    exact hfD
  · right
    rw [min_eq_right h]
    have him : |z.im - zt.im| ≤ d := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans hd
    have h2 : 2 * D * d ≤ 1 := by
      have : D * (2 * D * d) ≤ D * 1 := by linarith only [h]
      exact le_of_mul_le_mul_left this hD0
    have hzt : (2 * D)⁻¹ ≤ zt.im := by
      have hdD : d ≤ (2 * D)⁻¹ :=
        calc d = 2 * D * d * (2 * D)⁻¹ := by field_simp
          _ ≤ 1 * (2 * D)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (2 * D)⁻¹ := one_mul _
      have e : D⁻¹ = 2 * (2 * D)⁻¹ := by field_simp
      linarith only [(abs_le.1 him).2, hz, hdD, e]
    have hztpos : 0 < zt.im := (inv_pos.2 (by positivity)).trans_le hzt
    have hprod : 1 ≤ 2 * D ^ 2 * (z.im * zt.im) := by
      have h3 : D⁻¹ * (2 * D)⁻¹ ≤ z.im * zt.im := mul_le_mul hz hzt (by positivity) hzpos.le
      have e : 2 * D ^ 2 * (D⁻¹ * (2 * D)⁻¹) = 1 := by field_simp
      calc (1 : ℝ) = 2 * D ^ 2 * (D⁻¹ * (2 * D)⁻¹) := e.symm
        _ ≤ 2 * D ^ 2 * (z.im * zt.im) := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [hf, hf', inv_sub_inv hzpos.ne' hztpos.ne', div_le_iff₀ (mul_pos hzpos hztpos)]
    have h4 : zt.im - z.im ≤ d := (abs_le.1 him).1 |> fun h5 => by linarith only [h5]
    calc zt.im - z.im ≤ d := h4
      _ = d * 1 := (mul_one d).symm
      _ ≤ d * (2 * D ^ 2 * (z.im * zt.im)) := mul_le_mul_of_nonneg_left hprod hd0
      _ = 2 * D ^ 2 * d * (z.im * zt.im) := by ring

/-- **(G2) on one box**: the root mean square and the excesses of `G` exceed those of `G̃` by at most `e`. -/
theorem g2_box (hM : 1 ≤ M) {Cemp D Ω a e : ℝ} (hC : 0 ≤ Cemp) (hD : 1 ≤ D) (Q : Finset (Fin 3 → ℤ))
    {G Gt : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gt : Λ → ℂ} {m : ℂ}
    (hg : ∀ x, g x = siteTrace G x) (hgt : ∀ x, gt x = siteTrace Gt x)
    (hGb : ∀ x, matOpNorm (block G x x) ≤ D)
    (hIm : ∀ x, (matImPart (block G x x) - ((D⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hd : ∑ x, matOpNorm (block G x x - block Gt x x) ^ 2 ≤ Ω ^ 2)
    (he1 : (1 ^ 0 * 1 ^ 2 * Ω ^ 2 / Q.card) ^ (1 / ((0 + 2 : ℕ) : ℝ)) ≤ e)
    (he2 : (D ^ 998 * (2 * D ^ 2) ^ 2 * Ω ^ 2 / Q.card) ^ (1 / ((998 + 2 : ℕ) : ℝ)) ≤ e)
    (ha : rmsDeviation Q gt m ≤ a ∧ ExcessesAtMost Cemp a Q Gt gt) :
    rmsDeviation Q g m ≤ a + e ∧ ExcessesAtMost Cemp (a + e) Q G g := by
  obtain ⟨har, hae1, hae2⟩ := ha
  set d : Λ → ℝ := fun x => matOpNorm (block G x x - block Gt x x) with hddef
  set t : Λ → ℝ := fun x => min D (2 * D ^ 2 * d x) with htdef
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hd0 : ∀ x, 0 ≤ d x := fun x => norm_nonneg _
  have ht0 : ∀ x, 0 ≤ t x := fun x => le_min hD0 (by have := hd0 x; positivity)
  have hgd : ∀ x, ‖g x - gt x‖ ≤ d x := norm_sub_le_block hg hgt
  have hK : 1 ≤ 2 * D ^ 2 := by nlinarith only [hD]
  have hlpt : lpMean (998 + 2) Q t ≤ e :=
    (lpMean_le_of_sq (k := 998) Q (pow_nonneg hD0 _) ht0
      (fun x => pow_le_pow_left₀ (ht0 x) (min_le_left _ _) _) (fun x => min_le_right _ _) hd).trans he2
  have hexp : Numbers.excessExp = 998 + 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [rmsDeviation_eq_lpMean] at har ⊢
    have h1 := lpMean_le_add (k := 2) one_le_two Q (u := fun x => ‖g x - m‖) (w := fun x => ‖gt x - m‖) (t := d)
      (fun x => norm_nonneg _) (fun x => norm_nonneg _) hd0 fun x => by
        calc ‖g x - m‖ = ‖(gt x - m) + (g x - gt x)‖ := by ring_nf
          _ ≤ ‖gt x - m‖ + ‖g x - gt x‖ := norm_add_le _ _
          _ ≤ ‖gt x - m‖ + d x := by linarith only [hgd x]
    have h2 : lpMean (0 + 2) Q d ≤ e :=
      (lpMean_le_of_sq (k := 0) (D := 1) (K := 1) Q (by norm_num) hd0 (fun x => by simp)
        (fun x => (one_mul (d x)).symm.le) hd).trans he1
    linarith only [h1, h2, har]
  · rw [excessNorm_eq_lpMean, hexp] at hae1 ⊢
    have h1 := lpMean_le_add (k := 998 + 2) (by norm_num) Q
      (u := fun x => max (matOpNorm (block G x x) - Cemp) 0) (w := fun x => max (matOpNorm (block Gt x x) - Cemp) 0)
      (t := t) (fun x => le_max_right _ _) (fun x => le_max_right _ _) ht0 fun x => by
        refine max_sub_le_add hC (ht0 x) ?_
        rcases le_total D (2 * D ^ 2 * d x) with h | h
        · left
          change matOpNorm (block G x x) ≤ min D (2 * D ^ 2 * d x)
          rw [min_eq_left h]
          exact hGb x
        · right
          change matOpNorm (block G x x) - matOpNorm (block Gt x x) ≤ min D (2 * D ^ 2 * d x)
          rw [min_eq_right h]
          have h3 : matOpNorm (block G x x) - matOpNorm (block Gt x x) ≤ d x :=
            norm_sub_norm_le (block G x x) (block Gt x x)
          nlinarith only [h3, hK, hd0 x]
    linarith only [h1, hlpt, hae1]
  · rw [excessNorm_eq_lpMean, hexp] at hae2 ⊢
    have h1 := lpMean_le_add (k := 998 + 2) (by norm_num) Q
      (u := fun x => max ((g x).im⁻¹ - Cemp) 0) (w := fun x => max ((gt x).im⁻¹ - Cemp) 0)
      (t := t) (fun x => le_max_right _ _) (fun x => le_max_right _ _) ht0 fun x =>
        excess_pointwise hD hC (hgd x) rfl rfl (by
          rw [hg x]
          exact le_im_trace_of_posSemidef hM _ (hIm x))
    linarith only [h1, hlpt, hae2]

end QD.M9Tails
