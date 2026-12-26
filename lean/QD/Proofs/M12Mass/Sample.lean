module

public import QD.Defs.M11.Inputs
public import QD.Defs.Setting.Inputs
public import QD.Lib.SlidingAverage
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import QD.Lib.M8TailShared
public import Mathlib.Algebra.Order.Chebyshev
public import QD.Lib.BranchRegularity.LeftLimit
public import QD.Lib.BranchRegularity.PathRight

/-!
# Lemma 17.5: the sliding boxes at the centre of the auxiliary cube

Source: ("all sliding boxes which contain 0 lie in the interior, have the same size, and give total
weight one to 0 in the column of 𝒬") and ("By (G2) the distance of the average from one is at most `v₀⁻¹(a_j + J^{-7})`,
so the clipping is inactive").
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M12Mass

variable {M : ℕ}

/-- The sites of `Λ` within `ℓ^∞` distance `ℓ` of the origin, as a finset of the subtype. -/
def centre (Λ : Finset Site) (ℓ : ℕ) : Finset Λ := Finset.univ.filter fun y => supDist y.1 0 ≤ ℓ

lemma mem_centre {Λ : Finset Site} {ℓ : ℕ} {y : Λ} : y ∈ centre Λ ℓ ↔ supDist y.1 0 ≤ ℓ := by
  simp [centre]

/-- The auxiliary cube centred at the origin contains the box of radius `k` if `2k + 3 ≤ n`. -/
lemma mem_cube_centred {n k : ℕ} (hk : 2 * k + 3 ≤ n) {y : Site} (hy : supDist y 0 ≤ k) :
    y ∈ cubeCenteredAt (fun i => (((0 : Site) i : ℤ) : ℝ)) n := by
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  all_goals
    have h := (QD.Lib.M8TailShared.supDist_le_iff _ _ _).1 hy i
    rw [Pi.zero_apply, sub_zero] at h
    have hk' : (2 * k + 3 : ℝ) ≤ n := by exact_mod_cast hk
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub]
  · have h1 : ⌊-(((n : ℝ) - 1) / 2)⌋ ≤ -(k : ℤ) := by
      have : ⌊-(((n : ℝ) - 1) / 2)⌋ < -(k : ℤ) := by
        rw [Int.floor_lt]
        push_cast
        linarith
      omega
    omega
  · have h1 : (k : ℤ) - n + 1 ≤ ⌊-(((n : ℝ) - 1) / 2)⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith
    omega

section Cube

variable {n ℓ : ℕ} {a : Site}

/-- The sliding neighbourhood of a site of the central box has the size of the central box. -/
lemma card_nbhd_eq (hin : ∀ y : Site, supDist y 0 ≤ 2 * ℓ → y ∈ cube a n) {y : cube a n} (hy : y ∈ centre (cube a n) ℓ) :
    (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ y.1).card = (centre (cube a n) ℓ).card := by
  rw [mem_centre] at hy
  have h0 : (centre (cube a n) ℓ).card = (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0).card := by
    refine Finset.card_bij (fun u _ => u.1) (fun u hu => ?_) (fun u _ v _ h => Subtype.ext h) fun v hv => ?_
    · exact Finset.mem_filter.2 ⟨u.2, mem_centre.1 hu⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      exact ⟨⟨v, h1⟩, mem_centre.2 h2, rfl⟩
  rw [h0]
  have hsub : ∀ u v : Site, supDist (u - v) 0 = supDist u v := fun u v => by
    simp only [supDist, Pi.sub_apply, Pi.zero_apply, sub_zero]
  refine Finset.card_bij' (fun u _ => u - y.1) (fun u _ => u + y.1) (fun u hu => ?_) (fun u hu => ?_)
    (fun u _ => sub_add_cancel u y.1) (fun u _ => add_sub_cancel_right u y.1)
  · obtain ⟨-, h2⟩ := Finset.mem_filter.1 hu
    have h3 : supDist (u - y.1) 0 ≤ ℓ := by rwa [hsub]
    exact Finset.mem_filter.2 ⟨hin _ (h3.trans (by omega)), h3⟩
  · obtain ⟨-, h2⟩ := Finset.mem_filter.1 hu
    have h3 : supDist (u + y.1) y.1 ≤ ℓ := by rwa [← hsub, add_sub_cancel_right]
    refine Finset.mem_filter.2 ⟨hin _ ?_, h3⟩
    have := QD.Lib.Walk.supDist_triangle (u + y.1) y.1 0
    omega

/-- **The mass at the centre**: `(Tᵗ𝟙)_0` is the average of `Im g / v` over the central box. -/
lemma mass_eq (hin : ∀ y : Site, supDist y 0 ≤ 2 * ℓ → y ∈ cube a n) (g : cube a n → ℂ) (v : ℝ) :
    (siteValue (transposeSum (slidingTransform (slidingAverage (cube a n) ℓ) (massRatio g v))) 0).re =
      (∑ y ∈ centre (cube a n) ℓ, (g y).im / v) / (centre (cube a n) ℓ).card := by
  have h0 : (0 : Site) ∈ cube a n := hin 0 (by
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)
  set x0 : cube a n := ⟨0, h0⟩ with hx0
  have hx0c : x0 ∈ centre (cube a n) ℓ := by
    rw [mem_centre, hx0, QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _
  have hN : ((centre (cube a n) ℓ).card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx0c)
  have hav : ∀ y : cube a n, slidingAverage (cube a n) ℓ y x0 =
      if y ∈ centre (cube a n) ℓ then (((centre (cube a n) ℓ).card : ℂ))⁻¹ else 0 := by
    intro y
    have e : supDist x0.1 y.1 = supDist y.1 0 := by rw [QD.Lib.SupDist.supDist_comm]
    unfold slidingAverage
    rw [e]
    by_cases hy : supDist y.1 0 ≤ ℓ
    · have hy' : y ∈ centre (cube a n) ℓ := mem_centre.2 hy
      rw [ite_eq_left hy, ite_eq_left hy', ← card_nbhd_eq hin hy']
      rfl
    · rw [ite_eq_right hy, ite_eq_right (fun h => hy (mem_centre.1 h))]
  have hval : transposeSum (slidingTransform (slidingAverage (cube a n) ℓ) (massRatio g v)) x0 =
      (∑ y ∈ centre (cube a n) ℓ, ((massRatio g v y : ℝ) : ℂ)) / (centre (cube a n) ℓ).card := by
    have e : transposeSum (slidingTransform (slidingAverage (cube a n) ℓ) (massRatio g v)) x0 =
        ∑ y, ((1 : Matrix (cube a n) (cube a n) ℂ) y x0 +
          (((massRatio g v y : ℝ) : ℂ) - 1) * slidingAverage (cube a n) ℓ y x0) := by
      unfold transposeSum Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_one]
      change (1 + Matrix.diagonal (fun z => ((massRatio g v z : ℝ) : ℂ) - 1) * slidingAverage (cube a n) ℓ) y x0 = _
      rw [Matrix.add_apply, Matrix.diagonal_mul]
    have h1 : ∑ y, (1 : Matrix (cube a n) (cube a n) ℂ) y x0 = 1 := by
      simp only [Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    rw [e, Finset.sum_add_distrib, h1]
    simp only [hav, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    field_simp
    ring
  unfold siteValue
  rw [dite_eq_left h0, ← hx0, hval, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re]
  rfl

/-- The average over the central box of `|g - m|` is at most the root mean square on the box. -/
lemma mean_le_rms (hin : ∀ y : Site, supDist y 0 ≤ 2 * ℓ → y ∈ cube a n) (g : cube a n → ℂ) (m : ℂ) :
    (∑ y ∈ centre (cube a n) ℓ, ‖g y - m‖) / (centre (cube a n) ℓ).card ≤
      rmsDeviation (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0) g m := by
  have h0 : (0 : Site) ∈ cube a n := hin 0 (by
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)
  set x0 : cube a n := ⟨0, h0⟩ with hx0
  have hx0c : x0 ∈ centre (cube a n) ℓ := by
    rw [mem_centre, hx0, QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _
  have hcard : (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0).card = (centre (cube a n) ℓ).card := by
    have k := card_nbhd_eq hin hx0c
    have e0 : x0.1 = 0 := by rw [hx0]
    rwa [e0] at k
  have hfil : Finset.univ.filter (fun x : cube a n => x.1 ∈ QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0) =
      centre (cube a n) ℓ := by
    ext x
    rw [Finset.mem_filter, mem_centre, QD.Lib.SlidingAverage.nbhd, Finset.mem_filter]
    exact ⟨fun k => k.2.2, fun k => ⟨Finset.mem_univ _, x.2, k⟩⟩
  have e : rmsDeviation (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0) g m =
      √((∑ y ∈ centre (cube a n) ℓ, ‖g y - m‖ ^ 2) / (centre (cube a n) ℓ).card) := by
    rw [← hfil]
    unfold rmsDeviation boxMean
    rw [hfil, hcard]
  rw [e]
  have hN : (0 : ℝ) < (centre (cube a n) ℓ).card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨x0, hx0c⟩)
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  have h := sq_sum_le_card_mul_sum_sq (s := centre (cube a n) ℓ) (f := fun y => ‖g y - m‖)
  refine (mul_le_mul_of_nonneg_right h hN.le).trans_eq ?_
  ring

end Cube

/-- **The comparison of the two averages**: if the field `g₁₀` is close to `g`, `g` is close to `msc` in mean and `Im g₁₂` is close
to `t`, the clipped average of `Im g₁₀ / v` is close to the average of `t / v`. -/
lemma clip_compare {ι : Type*} {T : Finset ι} (hT : T.Nonempty) {g g10 g12 : ι → ℂ} {t : ι → ℝ} {m : ℂ}
    {v a δ ε ρ : ℝ} (hv : 0 < v) (hm : m.im = v) (h2 : (∑ y ∈ T, ‖g y - m‖) / T.card ≤ a)
    (h3 : ∀ y ∈ T, ‖g10 y - g y‖ ≤ δ) (h3' : ∀ y ∈ T, ‖g12 y - g y‖ ≤ δ) (h4 : ∀ y ∈ T, |(g12 y).im - t y| ≤ ε)
    (h5 : (a + δ) / v ≤ ρ) :
    |clipTo (1 - ρ) (1 + ρ) ((∑ y ∈ T, (g10 y).im / v) / T.card) - (∑ y ∈ T, t y / v) / T.card| ≤
      (2 * δ + ε) / v := by
  have hN : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 hT)
  have him : ∀ u w : ℂ, |u.im - w.im| ≤ ‖u - w‖ := fun u w => by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have avg : ∀ (f : ι → ℝ) (c : ℝ), (∀ y ∈ T, |f y| ≤ c) → |(∑ y ∈ T, f y) / T.card| ≤ c := by
    intro f c h
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  set A := (∑ y ∈ T, (g10 y).im / v) / T.card with hA
  have h1 : |A - 1| ≤ ρ := by
    have e : A - 1 = (∑ y ∈ T, ((g10 y).im / v - 1)) / T.card := by
      rw [hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hN.ne']
    have hb : ∀ y ∈ T, |(g10 y).im / v - 1| ≤ (‖g y - m‖ + δ) / v := by
      intro y hy
      have e1 : (g10 y).im / v - 1 = ((g10 y).im - m.im) / v := by
        rw [sub_div, hm, div_self hv.ne']
      rw [e1, abs_div, abs_of_pos hv]
      refine div_le_div_of_nonneg_right ?_ hv.le
      refine (him _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (g y) _).trans ?_)
      linarith [h3 y hy]
    rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2' : ∑ y ∈ T, ‖g y - m‖ ≤ a * T.card := (div_le_iff₀ hN).1 h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 hN.le)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hv.le
  have hclip : clipTo (1 - ρ) (1 + ρ) A = A := by
    obtain ⟨l, r⟩ := abs_le.1 h1
    unfold clipTo
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hclip, hA, ← sub_div, ← Finset.sum_sub_distrib]
  refine avg _ _ fun y hy => ?_
  rw [← sub_div, abs_div, abs_of_pos hv]
  refine div_le_div_of_nonneg_right ?_ hv.le
  have k1 : |(g10 y).im - (g y).im| ≤ δ := (him _ _).trans (h3 y hy)
  have k2 : |(g y).im - (g12 y).im| ≤ δ := by
    rw [abs_sub_comm]
    exact (him _ _).trans (h3' y hy)
  have k3 := h4 y hy
  have k4 := abs_sub_le (g10 y).im (g y).im (t y)
  have k5 := abs_sub_le (g y).im (g12 y).im (t y)
  linarith

/-- Entrywise closeness of two diagonal blocks gives closeness of the normalized imaginary parts of their traces. -/
lemma im_tr_div (hM : 0 < M) {A B : Matrix (Fin M) (Fin M) ℂ} {β : ℝ} (h : ∀ o, ‖A o o - B o o‖ ≤ β) :
    |(A.trace).im / M - (B.trace).im / M| ≤ β := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [← sub_div, ← Complex.sub_im, ← Matrix.trace_sub, abs_div, abs_of_pos hM', div_le_iff₀ hM']
  refine (Complex.abs_im_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => h o).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma im_tr_div_norm (hM : 0 < M) {A B : Matrix (Fin M) (Fin M) ℂ} {β : ℝ} (h : matOpNorm (A - B) ≤ β) :
    |(A.trace).im / M - (B.trace).im / M| ≤ β := by
  refine im_tr_div hM fun o => ?_
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
  exact (QD.Lib.Walk.norm_entry_le_norm (A - B) o o).trans h

end QD.M12Mass
