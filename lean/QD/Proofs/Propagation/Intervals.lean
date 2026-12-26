module

public import QD.Proofs.Propagation.Doubling
public import QD.Lib.DoublingScales

/-!
# Proposition 11.1: doubling intervals in the form of Proposition 11.5, and summed changes

proof of Proposition 11.1 (Step 1). The interval `[a_k, min(a_{k+1}, s_fin)]` is a doubling interval in the sense of
`QD.FContinuation.Stmt` (`h(s_a) = 2^k h(s_J)`, `h(s_b) = min(2h(s_a), h(s_fin))`). A change bounded by `c h_a^{-1/2}` on each
doubling interval is bounded by `5c h(s₁)^{-1/2}` between any two times `s₁ ≤ s₂` up to the stop ("Summation of
Proposition 11.5 (a) from `s_J`").
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

open QD.Lib.DoublingScales

/-- `h` at the minimum of two times before `1 + η` is the minimum of the values of `h`. -/
lemma heightLength_min {η x y : ℝ} (hx : 0 < 1 - x + η) (hy : 0 < 1 - y + η) :
    heightLength (1 - min x y) η = min (heightLength (1 - x) η) (heightLength (1 - y) η) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (heightLength_le h hy)]
  · rw [min_eq_right h, min_eq_right (heightLength_le h hx)]

lemma heightLength_pos' {η t : ℝ} (h : 0 < 1 - t + η) : 0 < heightLength (1 - t) η := by
  unfold heightLength
  exact Real.rpow_pos_of_pos (by linarith) _

lemma one_sub_dTime_add_pos (η : ℝ) {hJ : ℝ} (hJ0 : 0 < hJ) (k : ℕ) : 0 < 1 - dTime η hJ k + η := by
  have := dTime_lt η hJ0 k
  linarith

/-- **The `k`th doubling interval in the form of Proposition 11.5.** With `h_J = h(s_J)`, `s_a = a_k` and
`s_b = min(a_{k+1}, s_fin)`: `s_J ≤ s_a`, `s_b ≤ s_fin`, `h(s_a) = 2^k h_J` and `h(s_b) = min(2h(s_a), h(s_fin))`. -/
lemma doubling_interval {η : ℝ} {sJ sF : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (k : ℕ) :
    let hJ := heightLength (1 - (sJ : ℝ)) η
    let sa : ℝ≥0 := (dTime η hJ k).toNNReal
    let sb : ℝ≥0 := min (dTime η hJ (k + 1)).toNNReal sF
    (sa : ℝ) = dTime η hJ k ∧ sJ ≤ sa ∧ sb ≤ sF ∧ (sb : ℝ) = min (dTime η hJ (k + 1)) sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * hJ ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) := by
  intro hJ sa sb
  have hJpos : 0 < 1 - (sJ : ℝ) + η := by
    have : (sJ : ℝ) ≤ sF := hJF
    linarith
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  have hd0 : dTime η hJ 0 = sJ := dTime_zero hJpos
  have hJk : (sJ : ℝ) ≤ dTime η hJ k := hd0 ▸ dTime_mono η hJ0 (Nat.zero_le k)
  have hJk1 : (sJ : ℝ) ≤ dTime η hJ (k + 1) := hd0 ▸ dTime_mono η hJ0 (Nat.zero_le _)
  have hsa : (sa : ℝ) = dTime η hJ k := Real.coe_toNNReal _ (sJ.2.trans hJk)
  have hsb : (sb : ℝ) = min (dTime η hJ (k + 1)) sF := by
    simp only [sb, NNReal.coe_min, Real.coe_toNNReal _ (sJ.2.trans hJk1)]
  refine ⟨hsa, ?_, min_le_right _ _, hsb, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, hsa]
    exact hJk
  · rw [hsa, heightLength_dTime η hJ0]
  · rw [hsb, hsa, heightLength_min (one_sub_dTime_add_pos η hJ0 _) hF, heightLength_dTime η hJ0,
      heightLength_dTime η hJ0, pow_succ]
    ring_nf

/-- `√2 / (1 - 2^{-1/2}) ≤ 5`. -/
lemma sqrt_two_div_le_five : (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 5 := by
  have hs : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hs' : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by rw [Real.rpow_neg (by norm_num), hs]
  rw [hs, hs']
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 2 := by linarith
  have hden : 0 < 1 - (Real.sqrt 2)⁻¹ := by
    rw [sub_pos, inv_lt_one₀ hpos]
    linarith
  rw [div_le_iff₀ hden, mul_sub, mul_one, ← div_eq_mul_inv]
  rw [show (5 : ℝ) / Real.sqrt 2 = 5 * Real.sqrt 2 / 2 by field_simp; linarith]
  linarith

/-- **Summed changes.** If a quantity `d` with the triangle inequality up to the stop `σ ∈ [s_J, s_fin]` changes by at most
`c (2^k h_J)^{-1/2}` on the `k`th doubling interval, then `d s₁ s₂ ≤ 5c h(s₁)^{-1/2}` for `s_J ≤ s₁ ≤ s₂ ≤ σ`. -/
theorem le_of_doubling_steps {η sJ sF σ c : ℝ} {d : ℝ → ℝ → ℝ} (hc : 0 ≤ c) (hF : 0 < 1 - sF + η) (hσ : σ ≤ sF)
    (htri : ∀ x y z, x ≤ y → y ≤ z → z ≤ σ → d x z ≤ d x y + d y z)
    (hstep : ∀ k x y, dTime η (heightLength (1 - sJ) η) k ≤ x → x ≤ y → y ≤ dTime η (heightLength (1 - sJ) η) (k + 1) →
      y ≤ σ → d x y ≤ c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-(1 / 2 : ℝ))) :
    ∀ x y, sJ ≤ x → x ≤ y → y ≤ σ → d x y ≤ 5 * c * heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) := by
  intro x y hx hxy hyσ
  set hJ := heightLength (1 - sJ) η with hhJ
  have hJpos : 0 < 1 - sJ + η := by linarith
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  have hx1 : x < 1 + η := by linarith
  have hy1 : y < 1 + η := by linarith
  obtain ⟨k, hkx, hxk⟩ := exists_dTime_le η (t := x) (hJ := hJ) (by rw [dTime_zero hJpos]; exact hx) hx1
  -- an index past `y`
  have hex : ∀ᶠ m in Filter.atTop, y < dTime η hJ m := (tendsto_dTime η hJ).eventually (lt_mem_nhds hy1)
  obtain ⟨m, hm⟩ := (hex.and (Filter.eventually_ge_atTop (k + 1))).exists
  obtain ⟨j, hj⟩ : ∃ j, m = k + j + 1 := ⟨m - k - 1, by omega⟩
  have hchain := le_sum_of_chain (a := dTime η hJ) (T := σ)
    (β := fun k => c * ((2 : ℝ) ^ k * hJ) ^ (-(1 / 2 : ℝ))) (fun k => mul_nonneg hc (Real.rpow_nonneg (by positivity) _))
    htri hstep j k x y hkx hxy (hj ▸ hm.1.le) hyσ
  have hgeom := sum_geom_le hc hJ0 (by norm_num : (0 : ℝ) < 1 / 2) j k
  -- `(2^k h_J)^{-1/2} ≤ √2 h(x)^{-1/2}`
  have hhx : heightLength (1 - x) η < 2 * ((2 : ℝ) ^ k * hJ) := by
    have := heightLength_lt hxk (one_sub_dTime_add_pos η hJ0 (k + 1))
    rw [heightLength_dTime η hJ0, pow_succ] at this
    linarith
  have hhx0 : 0 < heightLength (1 - x) η := heightLength_pos' (by linarith)
  have hcmp : ((2 : ℝ) ^ k * hJ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) := by
    have h1 : heightLength (1 - x) η / 2 ≤ (2 : ℝ) ^ k * hJ := by linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
    rw [Real.div_rpow hhx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h2
    rw [div_inv_eq_mul] at h2
    exact h2.trans_eq (mul_comm _ _)
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hfive := sqrt_two_div_le_five
  have hpos : 0 ≤ heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hhx0.le _
  calc d x y ≤ c * ((2 : ℝ) ^ k * hJ) ^ (-(1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := hchain.trans hgeom
    _ ≤ c * ((2 : ℝ) ^ (1 / 2 : ℝ) * heightLength (1 - x) η ^ (-(1 / 2 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = c * heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) *
          ((2 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
    _ ≤ c * heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) * 5 := by gcongr
    _ = 5 * c * heightLength (1 - x) η ^ (-(1 / 2 : ℝ)) := by ring

end QD.Propagation
