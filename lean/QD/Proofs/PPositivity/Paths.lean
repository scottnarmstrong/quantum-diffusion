module

public import QD.Proofs.PPositivity.Positive
public import QD.Lib.BulkInterval
public import QD.Lib.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 15.3, Steps 2 and 3: the bounds on one path

With `Ω_k(x)` at every level `k ≥ 0` the fixed bounds at `J_0` and (15.10) bound `‖G_xx‖ + ‖(Im G_xx)⁻¹‖` by a constant and the
trace error by `CM^{-0.46} + CJ_0^{-1/4}`; with `Ω_k(x)` for `k > j` only, by `19 J_{j+1}^{12}` times the denominator of the Ward
bound.
-/

public section

open Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.PPositivity

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {I' : Set ℝ} {B ν₀ Cs C₀ c₀ C' : ℝ} {x : Site}

/-- The denominator `1 + ∑_{|y-x| ≤ 1} ‖H_yx‖²` of the Ward bound (proof of Proposition 15.3). -/
@[expose] noncomputable def denom (H : Mat M) (x : Site) : ℝ :=
  1 + ∑ y ∈ QD.Lib.LatticeSupport.starSites x, ‖blockOf H y x‖ ^ 2

lemma one_le_denom (H : Mat M) (x : Site) : 1 ≤ denom H x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The sizes used in Steps 2 and 3. -/
@[expose] def MomentSize (ν₀ Cs c₀ J : ℝ) : Prop :=
  J ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧ 2 * max Cs 0 * J ^ (-(1 / 4 : ℝ)) ≤ (1 / 4) * J ^ (-ν₀) ∧
    2 * max Cs 0 * J ^ (-(1 / 4 : ℝ)) ≤ c₀ / 2

lemma eventually_momentSize {ν₀ c₀ : ℝ} (hν : ν₀ < 1 / 4) (hc₀ : 0 < c₀) (Cs : ℝ) :
    ∀ᶠ J : ℝ in atTop, MomentSize ν₀ Cs c₀ J := by
  have h0 : Tendsto (fun J : ℝ => J ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h1 := h0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := (h0.const_mul (2 * max Cs 0)).eventually_le_const
    (show 2 * max Cs 0 * 0 < c₀ / 2 by rw [mul_zero]; exact half_pos hc₀)
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 - ν₀ by linarith only [hν])).eventually_ge_atTop
    (8 * max Cs 0)
  filter_upwards [h1, h2, h3, eventually_gt_atTop (0 : ℝ)] with J h1 h2 h3 hJ
  refine ⟨h1, ?_, h2⟩
  have e : J ^ (1 / 4 - ν₀) * J ^ (-(1 / 4 : ℝ)) = J ^ (-ν₀) := by
    rw [← Real.rpow_add hJ]
    ring_nf
  have h := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hJ.le (-(1 / 4 : ℝ)))
  rw [e] at h
  linarith only [h]

/-- **(15.10) for the diagonal block**, from `Ω_k(x)` at every level `k ≥ j` (proof of Proposition
15.2). -/
lemma sum_diagonal (hB : 2 ≤ B) {j : ℕ} (hq : lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hstrip : ∀ k, j ≤ k → StripBounds Φ I' B ν₀ Cs (lengthJ M B k) x) {E : ℝ} (hE : E ∈ I') :
    let f : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x
    let e := 2 * max Cs 0 * lengthJ M B j ^ (-(1 / 4 : ℝ))
    (∀ η : ℝ, 0 < η → η ≤ etaOf (lengthJ M B j) → ‖f η - f (etaOf (lengthJ M B j))‖ ≤ e) ∧
      ∀ L, IsBoundaryBlock Φ E x x L → ‖L - f (etaOf (lengthJ M B j))‖ ≤ e := by
  intro f e
  have h1 := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) (one_le_two.trans hB)).2
  have h0 : ∀ k, 0 ≤ lengthJ M B k := fun k => zero_le_one.trans (h1 k)
  obtain ⟨L, hL, hLb, hb⟩ := QD.Lib.BoundaryLevels.boundary_of_levels hB (le_max_right Cs 0) j f hq
    fun k hk η hη1 hη2 => (hstrip k hk E hE η hη1 hη2 x
      (self_mem_boxAround x (Real.rpow_nonneg (h0 k) _)) x).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (h0 k) _))
  refine ⟨hb, fun L' hL' => ?_⟩
  rw [tendsto_nhds_unique hL' hL]
  exact hLb

/-- **All levels good** (proof of Proposition 15.3). -/
lemma good_bounds (hB : 2 ≤ B) (hc₀ : 0 < c₀) (hsize : ∀ j, MomentSize ν₀ Cs c₀ (lengthJ M B j))
    (hstrip : ∀ k, StripBounds Φ I' B ν₀ Cs (lengthJ M B k) x)
    (hbase : StripBoundsBase Φ I' B C₀ c₀ C' (lengthJ M B 0) x) {E : ℝ} (hE : E ∈ I') :
    (∀ η : ℝ, 0 < η → η ≤ etaOf (lengthJ M B 0) →
      ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x‖ +
        ‖(matImPart (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x))⁻¹‖ ≤
          |C₀| + c₀ / 2 + (c₀ / 2)⁻¹) ∧
    ∀ L, IsBoundaryBlock Φ E x x L →
      ‖(M : ℂ)⁻¹ * L.trace - mscBoundary E‖ ≤
        C' * (M : ℝ) ^ (-(0.46 : ℝ)) + 2 * max Cs 0 * lengthJ M B 0 ^ (-(1 / 4 : ℝ)) := by
  have hB1 : 1 ≤ B := one_le_two.trans hB
  have hJ := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1).2 0
  obtain ⟨hsum, hbdy⟩ := sum_diagonal hB (hsize 0).1 (fun k _ => hstrip k) hE
  have hb := hbase E hE (etaOf (lengthJ M B 0)) (etaOf_pow_le hB1 hJ) le_rfl x
    (self_mem_boxAround x (Real.rpow_nonneg (zero_le_one.trans hJ) _)) x
  obtain ⟨hG, -, him, htr⟩ := hb
  refine ⟨fun η hη hη0 => ?_, fun L hL => ?_⟩
  · have he := (hsum η hη hη0).trans (hsize 0).2.2
    have hlow := QD.Lib.ImPartPerturb.posSemidef_imPart_perturb (c' := c₀ / 2) (half_pos hc₀) him he
      (le_of_eq (by ring))
    have hinv := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (half_pos hc₀) hlow
    refine add_le_add ?_ hinv
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (?_ : _ ≤ |C₀|) he)
    exact le_trans (α := ℝ) hG (le_abs_self _)
  · have h1 := (QD.Lib.TraceNorm.norm_inv_card_mul_trace_le (L - latticeResolventBlock Φ
      ((E : ℂ) + (etaOf (lengthJ M B 0) : ℂ) * Complex.I) x x)).trans (hbdy L hL)
    rw [Fintype.card_fin, Matrix.trace_sub, mul_sub] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub ((M : ℂ)⁻¹ * L.trace)
      ((M : ℂ)⁻¹ * (latticeResolventBlock Φ
        ((E : ℂ) + (etaOf (lengthJ M B 0) : ℂ) * Complex.I) x x).trace) (mscBoundary E)
    exact h2.trans ((add_le_add h1 htr).trans_eq (add_comm _ _))

/-- **The last failing level** `j` (proof of Proposition 15.3): `Ω_k(x)` for all `k > j`. -/
lemma bad_bounds (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt) (H : Mat M)
    (h0 : ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → H a b = 0)
    (hΦ : IsBorelCalculus (hamOp H).closure Φ) (hB : 2 ≤ B) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1)
    (hsize : ∀ j, MomentSize ν₀ Cs c₀ (lengthJ M B j)) {j : ℕ}
    (hstrip : ∀ k, j + 1 ≤ k → StripBounds Φ I' B ν₀ Cs (lengthJ M B k) x) {E : ℝ} (hE : E ∈ I') (hE2 : |E| ≤ 2)
    {η : ℝ} (hη : 0 < η) (hη0 : η ≤ etaOf (lengthJ M B 0)) :
    ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x‖ +
        ‖(matImPart (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x))⁻¹‖ ≤
      19 * lengthJ M B (j + 1) ^ (12 : ℝ) * denom H x := by
  have hB1 : 1 ≤ B := one_le_two.trans hB
  obtain ⟨-, h1⟩ := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1
  obtain ⟨J, hJd⟩ : ∃ t : ℝ, t = lengthJ M B (j + 1) := ⟨_, rfl⟩
  have hJ : 1 ≤ J := hJd ▸ h1 (j + 1)
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hQ := one_le_denom H x
  have h12 : 1 ≤ J ^ (12 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hJν : J ^ ν₀ ≤ J ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (le_trans hν (by norm_num))
  have hpos : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hetaJ : etaOf J = (J ^ (12 : ℝ))⁻¹ := by
    rw [etaOf, Real.rpow_neg hJ0.le]
  rw [← hJd]
  by_cases hsmall : η ≤ etaOf J
  · obtain ⟨hsum, -⟩ := sum_diagonal hB (hsize (j + 1)).1 hstrip hE
    rw [← hJd] at hsum
    have he := hsum η hη hsmall
    have hs := hstrip (j + 1) le_rfl E hE (etaOf (lengthJ M B (j + 1))) (etaOf_pow_le hB1 (h1 _)) le_rfl x
      (self_mem_boxAround x (Real.rpow_nonneg (zero_le_one.trans (h1 _)) _)) x
    rw [← hJd] at hs
    have he4 : 2 * max Cs 0 * J ^ (-(1 / 4 : ℝ)) ≤ (1 / 4) * J ^ (-ν₀) := hJd ▸ (hsize (j + 1)).2.1
    have hνneg : J ^ (-ν₀) ≤ J ^ ν₀ := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν0])
    have hp : 0 < (1 / 4 : ℝ) * J ^ (-ν₀) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hJ0 _)
    have hlow := QD.Lib.ImPartPerturb.posSemidef_imPart_perturb (c' := (1 / 4) * J ^ (-ν₀)) hp hs.2.2.2.2.1
      (he.trans he4) (le_of_eq (by ring))
    have hinv := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub hp hlow
    have hinv' : ((1 / 4 : ℝ) * J ^ (-ν₀))⁻¹ = 4 * J ^ ν₀ := by
      rw [Real.rpow_neg hJ0.le, mul_inv, inv_inv]
      norm_num
    rw [hinv'] at hinv
    have hG : ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x‖ ≤ 3 * J ^ ν₀ := by
      have hn := norm_le_norm_add_norm_sub' (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x x)
        (latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x x)
      have hs3 : ‖latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x x‖ ≤ 2 * J ^ ν₀ := hs.2.2.1
      linarith only [hn, hs3, he.trans he4, hνneg, hpos]
    refine (add_le_add hG hinv).trans ?_
    have h7 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 19 * J ^ (12 : ℝ) by positivity)
    linarith only [h7, hJν, hpos, h12]
  · rw [not_le] at hsmall
    set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I with hz
    have hzim : z.im = η := by simp [hz]
    have hη1 : η ≤ 1 := by
      refine hη0.trans (Real.rpow_le_one_of_one_le_of_nonpos (h1 0) (by norm_num))
    have hz3 : ‖z‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hη]
      linarith only [hE2, hη1]
    have hinvη : η⁻¹ ≤ J ^ (12 : ℝ) := by
      rw [hetaJ] at hsmall
      exact inv_le_of_inv_le₀ (one_pos.trans_le h12) hsmall.le
    have hG : ‖latticeResolventBlock Φ z x x‖ ≤ J ^ (12 : ℝ) := by
      have h := norm_block_resolvent_le hSA hΦ (z := z) (hzim ▸ hη) x
      rw [hzim] at h
      exact h.trans hinvη
    have hlow := posSemidef_block_lower hSA H h0 hΦ x (z := z) (hzim ▸ hη) hz3
    rw [hzim] at hlow
    have hQ0 : 0 < denom H x := one_pos.trans_le hQ
    have hinv := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (c := η / (18 * denom H x)) (by positivity) hlow
    have hinv' : (η / (18 * denom H x))⁻¹ ≤ 18 * denom H x * J ^ (12 : ℝ) := by
      rw [inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinvη (by positivity)
    refine (add_le_add hG (hinv.trans hinv')).trans ?_
    have h7 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ J ^ (12 : ℝ) by positivity)
    linarith only [h7]

/-- `J_0^{-1/4} = exp(-M^{0.9}/4)` is eventually smaller than any multiple of `M^{-0.46}`. -/
lemma eventually_base_small (B A : ℝ) :
    ∀ᶠ M : ℕ in atTop, A * lengthJ M B 0 ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-(0.46 : ℝ)) := by
  have hu : Tendsto (fun M : ℕ => (M : ℝ) ^ Numbers.lengthExp) atTop atTop :=
    (tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun u : ℝ => A * (u ^ (1 : ℝ) * Real.exp (-(1 / 4) * u))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 4) (by norm_num)).const_mul A
    rwa [mul_zero] at h
  have h1 := (h0.comp hu).eventually_le_const one_pos
  filter_upwards [h1, eventually_ge_atTop 1] with M h1 hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := one_pos.trans_le hM1
  have e : lengthJ M B 0 ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4) * (M : ℝ) ^ Numbers.lengthExp) := by
    change Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-(1 / 4 : ℝ)) = _
    rw [← Real.exp_mul, mul_comm]
  change A * (((M : ℝ) ^ Numbers.lengthExp) ^ (1 : ℝ) *
    Real.exp (-(1 / 4) * (M : ℝ) ^ Numbers.lengthExp)) ≤ 1 at h1
  rw [Real.rpow_one] at h1
  rw [e]
  have hpow : (M : ℝ) ^ (0.46 : ℝ) ≤ (M : ℝ) ^ Numbers.lengthExp :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by unfold Numbers.lengthExp; norm_num)
  rw [Real.rpow_neg hM0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hM0 _)]
  by_cases hA : 0 ≤ A
  · refine le_trans ?_ h1
    have h := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA (Real.exp_pos (-(1 / 4) * (M : ℝ) ^ Numbers.lengthExp)).le)
    exact h.trans_eq (by ring)
  · have h := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hA).le
      (Real.exp_pos (-(1 / 4) * (M : ℝ) ^ Numbers.lengthExp)).le) (Real.rpow_nonneg hM0.le (0.46 : ℝ))
    exact h.trans zero_le_one

end QD.PPositivity
