module

public import QD.Lib.ColumnParseval
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lemma 20.5: the elementary inequalities of Step 3

The column of `ψ₂` is bounded by the orbital basis at its site; the dyadic sum
`∑_j 2^j min(1, s²/4^j) ≤ 4s`; and the triangle inequality in `L^p` for the annuli, in the form of convexity of `x^p` with
weights.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace QD.IncrementsCharacter

variable {M : ℕ}

/-- **The dyadic sum**: `∑_{j<n} 2^j min(1, s²/4^j) ≤ 4s` for `s ≥ 1`. -/
lemma sum_two_pow_min_le {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * min 1 (s ^ 2 / 4 ^ j) ≤ 4 * s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hex : ∃ N : ℕ, s < 2 ^ N := pow_unbounded_of_one_lt s one_lt_two
  classical
  set N := Nat.find hex with hN
  have hNs : s < 2 ^ N := Nat.find_spec hex
  have hN2 : (2 : ℝ) ^ N ≤ 2 * s := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero]
      linarith only [hs]
    have h1 : ¬ s < 2 ^ (N - 1) := Nat.find_min hex (by omega)
    have e : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (not_lt.1 h1) zero_le_two
  have hlow : ∀ m, ∑ j ∈ Finset.range m, (2 : ℝ) ^ j ≤ 2 ^ m := fun m => by
    have h := geom_sum_mul (2 : ℝ) m
    norm_num at h
    linarith only [h]
  have hhigh : ∀ m, ∑ j ∈ Finset.range m, (2 : ℝ) ^ (N + j) * min 1 (s ^ 2 / 4 ^ (N + j)) ≤
      s ^ 2 / 2 ^ N * (2 - 2 * (1 / 2) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : (2 : ℝ) ^ (N + m) * min 1 (s ^ 2 / 4 ^ (N + m)) ≤ s ^ 2 / 2 ^ N * (1 / 2) ^ m := by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg zero_le_two _)).trans_eq ?_
        have e : (4 : ℝ) ^ (N + m) = 2 ^ (N + m) * 2 ^ (N + m) := by
          rw [← mul_pow]
          norm_num
        rw [e, div_pow, one_pow, pow_add]
        field_simp
      refine (add_le_add ih h1).trans_eq ?_
      rw [pow_succ]
      ring
  have hb : ∀ m, ∑ j ∈ Finset.range m, (2 : ℝ) ^ (N + j) * min 1 (s ^ 2 / 4 ^ (N + j)) ≤ 2 * s := by
    intro m
    refine (hhigh m).trans ?_
    have h1 : s ^ 2 / 2 ^ N ≤ s := by
      rw [div_le_iff₀ (pow_pos two_pos _), sq]
      exact mul_le_mul_of_nonneg_left hNs.le hs0.le
    have h2 : 2 - 2 * (1 / 2 : ℝ) ^ m ≤ 2 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
      linarith only [this]
    have h3 : 0 ≤ 2 - 2 * (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [this]
    exact (mul_le_mul h1 h2 h3 hs0.le).trans_eq (mul_comm _ _)
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ 2 ^ j * min 1 (s ^ 2 / 4 ^ j) := fun j =>
    mul_nonneg (pow_nonneg zero_le_two _) (le_min zero_le_one (div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n ≤ N + n by omega)) fun j _ _ => hnn j).trans ?_
  rw [Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * min 1 (s ^ 2 / 4 ^ j) ≤ 2 * s :=
    (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (pow_nonneg zero_le_two _) (min_le_left _ _)).trans
      ((hlow N).trans hN2)
  linarith only [h1, hb n]

/-- Convexity of `x^p` with positive weights: `(∑ y_j)^p ≤ (∑ b)^{p-1} ∑ b_j (y_j/b_j)^p`. -/
lemma pow_sum_le_weighted {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (b y : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i)
    (hy : ∀ i ∈ s, 0 ≤ y i) (p : ℕ) :
    (∑ i ∈ s, y i) ^ (p + 1) ≤ (∑ i ∈ s, b i) ^ p * ∑ i ∈ s, b i * (y i / b i) ^ (p + 1) := by
  set B := ∑ i ∈ s, b i with hB
  have hB0 : 0 < B := Finset.sum_pos hb hs
  have h := Real.pow_arith_mean_le_arith_mean_pow s (fun i => b i / B) (fun i => y i * B / b i)
    (fun i hi => div_nonneg (hb i hi).le hB0.le) (by rw [← Finset.sum_div, div_self hB0.ne'])
    (fun i hi => div_nonneg (mul_nonneg (hy i hi) hB0.le) (hb i hi).le) (p + 1)
  have e1 : ∑ i ∈ s, b i / B * (y i * B / b i) = ∑ i ∈ s, y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hb i hi).ne'
    field_simp
  have e2 : ∑ i ∈ s, b i / B * (y i * B / b i) ^ (p + 1) = B ^ p * ∑ i ∈ s, b i * (y i / b i) ^ (p + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show y i * B / b i = y i / b i * B by ring, mul_pow, pow_succ B p]
    field_simp
  rwa [e1, e2] at h

/-- **The triangle inequality in `L^p`** for a finite family: if `E y_j^p ≤ (a b_j)^p` then `E (∑ y_j)^p ≤ (a ∑ b_j)^p`. -/
lemma integral_pow_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (b : ι → ℝ) (y : ι → Ω → ℝ) (hb : ∀ i ∈ s, 0 < b i) (hy : ∀ i ∈ s, ∀ w, 0 ≤ y i w) (p : ℕ)
    (hint : ∀ i ∈ s, Integrable (fun w => y i w ^ (p + 1)) μ) (a : ℝ)
    (h : ∀ i ∈ s, ∫ w, y i w ^ (p + 1) ∂μ ≤ (a * b i) ^ (p + 1)) :
    ∫ w, (∑ i ∈ s, y i w) ^ (p + 1) ∂μ ≤ (a * ∑ i ∈ s, b i) ^ (p + 1) := by
  set B := ∑ i ∈ s, b i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i hi => (hb i hi).le
  have hI : ∀ i ∈ s, Integrable (fun w => b i * (y i w / b i) ^ (p + 1)) μ := by
    intro i hi
    refine ((hint i hi).const_mul (b i / b i ^ (p + 1))).congr (ae_of_all _ fun w => ?_)
    dsimp only
    rw [div_pow]
    ring
  have hS : Integrable (fun w => B ^ p * ∑ i ∈ s, b i * (y i w / b i) ^ (p + 1)) μ :=
    (integrable_finsetSum _ hI).const_mul _
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun w => pow_nonneg (Finset.sum_nonneg fun i hi => hy i hi w) _) hS
    (ae_of_all _ fun w => pow_sum_le_weighted s hs b (fun i => y i w) hb (fun i hi => hy i hi w) p)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hI]
  have h1 : ∀ i ∈ s, ∫ w, b i * (y i w / b i) ^ (p + 1) ∂μ ≤ b i * a ^ (p + 1) := by
    intro i hi
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hb i hi).le
    have e : (fun w => (y i w / b i) ^ (p + 1)) = fun w => (b i ^ (p + 1))⁻¹ * y i w ^ (p + 1) := by
      funext w
      rw [div_pow, div_eq_inv_mul]
    rw [e, integral_const_mul, inv_mul_le_iff₀ (pow_pos (hb i hi) _), ← mul_pow, mul_comm (b i)]
    exact h i hi
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (pow_nonneg hB0 _)).trans_eq ?_
  rw [← Finset.sum_mul, ← hB, mul_pow, pow_succ B p]
  ring

/-- **The column of a unit vector supported at one site** is bounded by the orbital basis at that site
(proof of Lemma 20.5). -/
lemma norm_sq_apply_le_of_site (X : Hil M →L[ℂ] Hil M) (y : Site) {ψ : Hil M} (hψ : ‖ψ‖ = 1)
    (hs : ∀ a, ψ a ≠ 0 → a.1 = y) : ‖X ψ‖ ^ 2 ≤ ∑ o : Fin M, ‖X (basisVec y o)‖ ^ 2 := by
  have hsum : HasSum (fun o : Fin M => (ψ : Site × Fin M → ℂ) (y, o) • (basisVec y o : Hil M)) ψ := by
    have h := lp.hasSum_single (p := 2) (by norm_num) ψ
    have hinj : Function.Injective (fun o : Fin M => ((y, o) : Site × Fin M)) := fun a b h => (Prod.mk.inj h).2
    have h2 := (hinj.hasSum_iff (f := fun c : Site × Fin M => lp.single 2 c ((ψ : Site × Fin M → ℂ) c)) (a := ψ)
      (fun c hc => by
        have h0 : (ψ : Site × Fin M → ℂ) c = 0 := by
          by_contra k
          exact hc ⟨c.2, Prod.ext (hs c k).symm rfl⟩
        rw [h0, lp.single_zero])).2 h
    refine h2.congr_fun fun o => ?_
    have e2 : (basisVec y o : Hil M) = lp.single (E := fun _ : Site × Fin M => ℂ) 2 (y, o) (1 : ℂ) := rfl
    rw [Function.comp_apply, e2, ← lp.single_smul, smul_eq_mul, mul_one]
  have hc : ∑ o : Fin M, ‖(ψ : Site × Fin M → ℂ) (y, o)‖ ^ 2 = 1 := by
    have h1 := hsum.mapL (innerSL ℂ ψ)
    have h2 : ∀ o : Fin M, innerSL ℂ ψ ((ψ : Site × Fin M → ℂ) (y, o) • (basisVec y o : Hil M)) =
        ((‖(ψ : Site × Fin M → ℂ) (y, o)‖ ^ 2 : ℝ) : ℂ) := by
      intro o
      have k : ⟪ψ, (basisVec y o : Hil M)⟫_ℂ = starRingEnd ℂ ((ψ : Site × Fin M → ℂ) (y, o)) := by
        rw [← inner_conj_symm, QD.Lib.ColumnParseval.inner_basisVec_left]
      rw [innerSL_apply_apply, inner_smul_right, k, Complex.mul_conj']
      push_cast
      ring
    simp only [h2] at h1
    have h3 := h1.unique (hasSum_fintype _)
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hψ] at h3
    have h4 : ((∑ o : Fin M, ‖(ψ : Site × Fin M → ℂ) (y, o)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← h3]
      simp
    exact_mod_cast h4
  have hX : X ψ = ∑ o : Fin M, (ψ : Site × Fin M → ℂ) (y, o) • X (basisVec y o) := by
    conv_lhs => rw [hsum.unique (hasSum_fintype _)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun o _ => map_smul _ _ _
  have h1 : ‖X ψ‖ ≤ ∑ o : Fin M, ‖(ψ : Site × Fin M → ℂ) (y, o)‖ * ‖X (basisVec y o)‖ := by
    rw [hX]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => (norm_smul _ _).le)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [hc, one_mul]

/-! ### The powers of `√T_u` and of two -/

lemma mu_le {Tu : ℝ} (hT : 1 ≤ Tu) (j m : ℕ) :
    min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ (2 * (2 * m))) ≤ Real.sqrt Tu * min 1 (Tu / 4 ^ j) ^ (2 * m) := by
  have hT0 : 0 ≤ Tu := zero_le_one.trans hT
  have hs : 1 ≤ Real.sqrt Tu := Real.one_le_sqrt.2 hT
  have e : (Real.sqrt Tu / 2 ^ j) ^ (2 * (2 * m)) = (Tu / 4 ^ j) ^ (2 * m) := by
    rw [pow_mul]
    congr 1
    rw [div_pow, Real.sq_sqrt hT0, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [e]
  rcases le_total (Tu / 4 ^ j) 1 with h | h
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left h, one_pow, mul_one]
    exact (min_le_left _ _).trans hs

lemma one_le_mu {Tu : ℝ} (hT : 1 ≤ Tu) {j : ℕ} (hj : j < 3) (n : ℕ) :
    1 ≤ 8 ^ n * min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ n) := by
  have hs : 1 ≤ Real.sqrt Tu := Real.one_le_sqrt.2 hT
  rw [mul_min_of_nonneg _ _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) n), mul_one]
  refine le_min (one_le_pow₀ (by norm_num)) ?_
  rw [mul_left_comm, ← mul_pow]
  have h2 : (2 : ℝ) ^ j ≤ 8 :=
    (pow_le_pow_right₀ one_le_two (show j ≤ 3 by omega)).trans_eq (by norm_num)
  have h1 : 1 ≤ 8 * (Real.sqrt Tu / 2 ^ j) := by
    rw [mul_div_assoc', le_div_iff₀ (pow_pos two_pos _), one_mul]
    linarith
  exact one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h1)

lemma mn_shift (Tu : ℝ) {j : ℕ} (hj : 3 ≤ j) (n : ℕ) :
    min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ (j - 3)) ^ n) ≤
      8 ^ n * min 1 (Real.sqrt Tu * (Real.sqrt Tu / 2 ^ j) ^ n) := by
  have e : (2 : ℝ) ^ j = 2 ^ (j - 3) * 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  have e2 : Real.sqrt Tu / 2 ^ (j - 3) = 8 * (Real.sqrt Tu / 2 ^ j) := by
    rw [e]
    field_simp
  rw [e2, mul_pow, mul_left_comm, mul_min_of_nonneg _ _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) n), mul_one]
  exact min_le_min_right _ (one_le_pow₀ (by norm_num))

/-- `ι_u² T_u ≤ |u|` for `ι_u = min(1, |u|δ)` and `T_u = max(|u|, δ^{-1})`. -/
lemma iota_sq_mul_le (u : ℝ) {δ : ℝ} (hδ : 0 < δ) : min 1 (|u| * δ) ^ 2 * max |u| δ⁻¹ ≤ |u| := by
  have h0 : 0 ≤ |u| * δ := mul_nonneg (abs_nonneg _) hδ.le
  rcases le_total (|u|) δ⁻¹ with h | h
  · have h1 : |u| * δ ≤ 1 := (mul_le_mul_of_nonneg_right h hδ.le).trans_eq (inv_mul_cancel₀ hδ.ne')
    have e : (|u| * δ) ^ 2 * δ⁻¹ = (|u| * δ) * |u| := by
      field_simp
    rw [min_eq_right h1, max_eq_right h, e]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  · have h1 : 1 ≤ |u| * δ := (inv_mul_cancel₀ hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_right h hδ.le)
    rw [min_eq_left h1, max_eq_left h, one_pow, one_mul]

/-- The final rearrangement (proof of Lemma 20.5): `ι_u² T_u ≤ r²|t' - t|` turns the powers of `r^{-1}` into powers of
`|t' - t|`. -/
lemma final_bound {D 𝒦 Q r Tu ι τ : ℝ} (hD : 0 ≤ D) (h𝒦 : 0 ≤ 𝒦) (hQ : 0 ≤ Q) (hr : 0 < r) (hTu : 0 ≤ Tu)
    (h : ι ^ 2 * Tu ≤ r ^ 2 * τ) (m : ℕ) :
    D * Real.sqrt Tu * (𝒦 * ι * Q / r * (4 * Real.sqrt Tu)) ^ (2 * m) ≤
      4 ^ (2 * m) * D * 𝒦 ^ (2 * m) * Q ^ (2 * m) * τ ^ m * Real.sqrt Tu := by
  have hkey : (ι * Real.sqrt Tu / r) ^ 2 ≤ τ := by
    rw [div_pow, mul_pow, Real.sq_sqrt hTu, div_le_iff₀ (pow_pos hr _), mul_comm τ]
    exact h
  have e : 𝒦 * ι * Q / r * (4 * Real.sqrt Tu) = (4 * 𝒦 * Q) * (ι * Real.sqrt Tu / r) := by ring
  rw [e, mul_pow, pow_mul (ι * Real.sqrt Tu / r)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hkey m)
    (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) h𝒦) hQ) _))
    (mul_nonneg hD (Real.sqrt_nonneg _))).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

/-! ### The moments of one piece and of the sum of the pieces -/

/-- A moment from the supremum and the second moment (proof of Lemma 20.5). -/
lemma integral_pow_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Y : Ω → ℂ) (N : Ω → ℝ)
    (hN : Integrable N μ) {S c V : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ᵐ w ∂μ, ‖Y w‖ ≤ S ∧ ‖Y w‖ ^ 2 ≤ c * N w) (hV : ∫ w, N w ∂μ ≤ V) :
    ∫ w, ‖Y w‖ ^ (2 * m) ∂μ ≤ S ^ (2 * (m - 1)) * c * V := by
  have e : 2 * m = 2 * (m - 1) + 2 := by omega
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => pow_nonneg (norm_nonneg _) _)
    (hN.const_mul (S ^ (2 * (m - 1)) * c)) (h.mono fun w hw => ?_)).trans ?_
  · dsimp only
    rw [e, pow_add, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw.1 _) hw.2 (sq_nonneg _) (pow_nonneg hS _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hV (mul_nonneg (pow_nonneg hS _) hc)

/-- The pointwise bounds of `δ^{-1}⟨w₁, B w₂⟩` on the event where `‖w_j‖² ≤ 𝒦δ` (proof of Lemma
20.5). -/
lemma norm_pairing_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (w₁ w₂ : E) (B : E →L[ℂ] E)
    {δ 𝒦 β : ℝ} (hδ : 0 < δ) (h₁ : ‖w₁‖ ^ 2 ≤ 𝒦 * δ) (h₂ : ‖w₂‖ ^ 2 ≤ 𝒦 * δ) (hB : ‖B‖ ≤ β) :
    ‖(δ : ℂ)⁻¹ * inner ℂ w₁ (B w₂)‖ ≤ 𝒦 * β ∧ ‖(δ : ℂ)⁻¹ * inner ℂ w₁ (B w₂)‖ ^ 2 ≤ 𝒦 / δ * ‖B w₂‖ ^ 2 := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans hB
  have hn : ‖(δ : ℂ)⁻¹ * inner ℂ w₁ (B w₂)‖ ≤ δ⁻¹ * (‖w₁‖ * ‖B w₂‖) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.2 hδ.le)
  have h12 : ‖w₁‖ * ‖w₂‖ ≤ 𝒦 * δ := by nlinarith only [h₁, h₂, sq_nonneg (‖w₁‖ - ‖w₂‖)]
  constructor
  · have h : ‖w₁‖ * ‖B w₂‖ ≤ (𝒦 * δ) * β := by
      refine (mul_le_mul_of_nonneg_left ((B.le_opNorm w₂).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)).trans ?_
      rw [mul_left_comm, mul_comm (𝒦 * δ)]
      exact mul_le_mul_of_nonneg_left h12 hβ
    refine hn.trans ((mul_le_mul_of_nonneg_left h (inv_nonneg.2 hδ.le)).trans_eq ?_)
    field_simp
  · refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rw [mul_pow, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq ?_
    field_simp

/-- **The moment of one piece** (proof of Lemma 20.5). -/
lemma piece_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Y : Ω → ℂ) (N : Ω → ℝ)
    (hN : Integrable N μ) {𝒦 K ι a δ V A D μj s x : ℝ} (h𝒦 : 1 ≤ 𝒦) (hK : 0 ≤ K) (hι : 0 ≤ ι) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hμ : 0 ≤ μj) (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ᵐ w ∂μ, ‖Y w‖ ≤ 𝒦 * (K * (ι * a)) ∧ ‖Y w‖ ^ 2 ≤ 𝒦 / δ * N w)
    (hNle : ∫ w, N w ∂μ ≤ V * (a ^ 2 * (A * δ * ι ^ 2) * μj))
    (hDle : K ^ (2 * (m - 1)) * (V * A) ≤ D) (hμs : μj ≤ s * x ^ (2 * m)) :
    ∫ w, ‖Y w‖ ^ (2 * m) ∂μ ≤ D * s * (𝒦 * (ι * a) * x) ^ (2 * m) := by
  have h𝒦0 : 0 ≤ 𝒦 := zero_le_one.trans h𝒦
  have hιa : 0 ≤ ι * a := mul_nonneg hι ha
  have h0 := integral_pow_le_of_sq (μ := μ) Y N hN (S := 𝒦 * (K * (ι * a)))
    (mul_nonneg h𝒦0 (mul_nonneg hK hιa)) (div_nonneg h𝒦0 hδ.le) m hm h hNle
  refine h0.trans ?_
  set n := 2 * (m - 1) with hn
  have h2m : 2 * m = n + 2 := by omega
  have e : (𝒦 * (K * (ι * a))) ^ n * (𝒦 / δ) * (V * (a ^ 2 * (A * δ * ι ^ 2) * μj)) =
      (K ^ n * (V * A)) * (𝒦 ^ (n + 1) * (ι * a) ^ (n + 2)) * μj := by
    rw [mul_pow, mul_pow K, pow_succ 𝒦, pow_add (ι * a)]
    field_simp
  rw [e]
  have h2 : 𝒦 ^ (n + 1) * (ι * a) ^ (n + 2) ≤ 𝒦 ^ (n + 2) * (ι * a) ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h𝒦 (Nat.le_succ _)) (pow_nonneg hιa _)
  refine (mul_le_mul (mul_le_mul hDle h2 (mul_nonneg (pow_nonneg h𝒦0 _) (pow_nonneg hιa _)) hD) hμs hμ
    (mul_nonneg hD (mul_nonneg (pow_nonneg h𝒦0 _) (pow_nonneg hιa _)))).trans_eq ?_
  rw [← h2m, mul_pow (𝒦 * (ι * a)), mul_pow 𝒦]
  ring

/-- **Summing the dyadic pieces** (proof of Lemma 20.5): from the moments of the pieces to the moments of their
sum. -/
lemma moment_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (Y : ℕ → Ω → ℂ) (Yl : Ω → ℂ) (hYm : ∀ j, Measurable (Y j)) (hYb : ∀ j, ∃ C : ℝ, ∀ w, ‖Y j w‖ ≤ C)
    (hlim : ∀ w, Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), Y j w) atTop (𝓝 (Yl w)))
    {D Tu a : ℝ} (hD : 0 ≤ D) (hTu : 1 ≤ Tu) (ha : 0 ≤ a)
    (hY : ∀ j, ∫ w, ‖Y j w‖ ^ (2 * m) ∂μ ≤ D * Real.sqrt Tu * (a * (2 ^ j * min 1 (Tu / 4 ^ j))) ^ (2 * m)) :
    Integrable (fun w => ‖Yl w‖ ^ (2 * m)) μ ∧
      ∫ w, ‖Yl w‖ ^ (2 * m) ∂μ ≤ D * Real.sqrt Tu * (a * (4 * Real.sqrt Tu)) ^ (2 * m) := by
  have hTu0 : 0 < Tu := zero_lt_one.trans_le hTu
  set p := 2 * m - 1 with hp
  have hpm : 2 * m = p + 1 := by omega
  set b : ℕ → ℝ := fun j => 2 ^ j * min 1 (Tu / 4 ^ j) with hb
  have hb0 : ∀ j, 0 < b j := fun j =>
    mul_pos (pow_pos two_pos _) (lt_min one_pos (div_pos hTu0 (pow_pos (by norm_num) _)))
  have hsum : ∀ n, ∑ j ∈ Finset.range n, b j ≤ 4 * Real.sqrt Tu := by
    intro n
    have h := sum_two_pow_min_le (Real.one_le_sqrt.2 hTu) n
    rwa [Real.sq_sqrt hTu0.le] at h
  set ρ : ℝ := (D * Real.sqrt Tu) ^ (((p + 1 : ℕ) : ℝ)⁻¹) with hρ
  have hDT : 0 ≤ D * Real.sqrt Tu := mul_nonneg hD (Real.sqrt_nonneg _)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hDT _
  have hρp : ρ ^ (p + 1) = D * Real.sqrt Tu := Real.rpow_inv_natCast_pow hDT (Nat.succ_ne_zero _)
  set V : ℝ := D * Real.sqrt Tu * (a * (4 * Real.sqrt Tu)) ^ (p + 1) with hV
  rw [hpm]
  have hV0 : 0 ≤ V := mul_nonneg hDT (pow_nonneg (mul_nonneg ha (by positivity)) _)
  have hint : ∀ j, Integrable (fun w => ‖Y j w‖ ^ (p + 1)) μ := by
    intro j
    obtain ⟨C, hC⟩ := hYb j
    refine Integrable.of_bound ((hYm j).norm.pow_const _).aestronglyMeasurable (C ^ (p + 1))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC w) _
  set Z : ℕ → Ω → ℝ := fun n w => ‖∑ j ∈ Finset.range (n + 1), Y j w‖ ^ (p + 1) with hZ
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (Finset.measurable_fun_sum _ fun j _ => hYm j).norm.pow_const _
  have hZint : ∀ n, Integrable (Z n) μ := by
    intro n
    choose C hC using hYb
    refine Integrable.of_bound (hZm n).aestronglyMeasurable ((∑ j ∈ Finset.range (n + 1), C j) ^ (p + 1))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC j w)) _
  have hZle : ∀ n, ∫ w, Z n w ∂μ ≤ V := by
    intro n
    have h := integral_pow_sum_le (μ := μ) (Finset.range (n + 1)) Finset.nonempty_range_add_one b
      (fun j w => ‖Y j w‖) (fun j _ => hb0 j) (fun j _ w => norm_nonneg _) p (fun j _ => hint j) (ρ * a)
      (fun j _ => by
        have k := hY j
        rw [hpm] at k
        rw [mul_assoc, mul_pow ρ, hρp]
        exact k)
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), b j := Finset.sum_nonneg fun j _ => (hb0 j).le
    have hS : ∀ w, Z n w ≤ (∑ j ∈ Finset.range (n + 1), ‖Y j w‖) ^ (p + 1) := fun w =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    have hint2 : Integrable (fun w => (∑ j ∈ Finset.range (n + 1), ‖Y j w‖) ^ (p + 1)) μ := by
      choose C hC using hYb
      refine Integrable.of_bound ((Finset.measurable_fun_sum _ fun j _ => (hYm j).norm).pow_const _).aestronglyMeasurable
        ((∑ j ∈ Finset.range (n + 1), C j) ^ (p + 1)) (ae_of_all _ fun w => ?_)
      have h0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), ‖Y j w‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_pow_left₀ h0 (Finset.sum_le_sum fun j _ => hC j w) _
    refine (integral_mono (hZint n) hint2 hS).trans (h.trans ?_)
    refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hρ0 ha) hS0)
      (mul_le_mul_of_nonneg_left (hsum _) (mul_nonneg hρ0 ha)) _).trans_eq ?_
    rw [mul_assoc, mul_pow ρ, hρp]
  have hZlim : ∀ w, Tendsto (fun n => Z n w) atTop (𝓝 (‖Yl w‖ ^ (p + 1))) := fun w => (hlim w).norm.pow _
  have hm' : Measurable fun w => ‖Yl w‖ ^ (p + 1) :=
    measurable_of_tendsto_metrizable hZm (tendsto_pi_nhds.2 hZlim)
  have h0 : 0 ≤ᵐ[μ] fun w => ‖Yl w‖ ^ (p + 1) := ae_of_all _ fun w => pow_nonneg (norm_nonneg _) _
  have hl : ∫⁻ w, ENNReal.ofReal (‖Yl w‖ ^ (p + 1)) ∂μ ≤ ENNReal.ofReal V := by
    have e : ∀ w, ENNReal.ofReal (‖Yl w‖ ^ (p + 1)) = liminf (fun n => ENNReal.ofReal (Z n w)) atTop := fun w =>
      (ENNReal.tendsto_ofReal (hZlim w)).liminf_eq.symm
    simp only [e]
    refine (lintegral_liminf_le fun n => (hZm n).ennreal_ofReal).trans ?_
    refine liminf_le_of_le (h := fun x hx => ?_)
    obtain ⟨n, hn⟩ := hx.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hZint n) (ae_of_all _ fun w => pow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hZle n)
  have hI : Integrable (fun w => ‖Yl w‖ ^ (p + 1)) μ :=
    ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI h0] at hl
  exact (ENNReal.ofReal_le_ofReal_iff hV0).1 hl

end QD.IncrementsCharacter
