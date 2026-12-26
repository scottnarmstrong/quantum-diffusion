module

public import QD.Proofs.Propagation.BadMomentStep
public import QD.Proofs.Propagation.BadMomentGeom
public import QD.Lib.DoublingScales
public import QD.Lib.HeightStart

/-!
# Proposition 11.1, Step 2: the `o_M(1)` bound along one path

Source: ("`Y_end ≤ (2^{-202} + 10/91) Y_in + o_M(1) ≤ Y_in/4 + o_M(1)`. By the time `h ≥ J^{40}`
there have been at least `⌊39 log₂ J⌋` full doublings. Summing the geometric series and using the supremum bound on the last
fraction proves the assertion"). Deterministic, for one path, one parameter and one coordinate (`m t` the displacement error).

The hypothesis `hstep` on each doubling interval reached by the path is, for `t` in the interval up to the stop:
* `m t ≤ (101/91)(m(s_a) + e)` — (7.49) of Lemma 7.12 with `le_div_of_sup_bound` (`q = 10/101`, `e = ε₃/101 + Δ`);
* at a full doubling (`h(t) = 2h(s_a)`), `m t ≤ m(s_a)/4 + δ` — `M3MomentconsClaim` (b).

`disp_om_le` gives `m t ≤ (101/91)(4^{-k} m(s_J) + (4/3)δ + e)` with `h(t) ≤ 2^{k+1} h(s_J)`, and `disp_om_le_of_J`, with
`h(s_J) ≤ J` (`QD.Lib.heightLength_start_le`) and `h(t) ≥ J^{40}`, `m t ≤ (101/91)(4J^{-78} m(s_J) + (4/3)δ + e)`.
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

/-- The starts of the doubling intervals reached by the path: `m(s_a(k)) ≤ 4^{-k} m(s_J) + (4/3)δ`. -/
lemma disp_start_geom {η : ℝ} {sJ sF T : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (hTF : T ≤ sF)
    {m : ℝ≥0 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hfull : ∀ k sa sb, IsDoubling η sJ sF k sa sb → sa ≤ T → ∀ t, sa ≤ t → t ≤ min sb T →
      heightLength (1 - t) η = 2 * heightLength (1 - sa) η → m t ≤ m sa / 4 + δ) (k : ℕ) :
    let sa : ℕ → ℝ≥0 := fun k => (dTime η (heightLength (1 - (sJ : ℝ)) η) k).toNNReal
    sa k ≤ T → m (sa k) ≤ (1 / 4 : ℝ) ^ k * m sJ + 4 / 3 * δ := by
  intro sa
  have hJpos : 0 < 1 - (sJ : ℝ) + η := by
    have : (sJ : ℝ) ≤ sF := hJF
    linarith only [hF, this]
  have hJ0 : 0 < heightLength (1 - (sJ : ℝ)) η := heightLength_pos' hJpos
  have hsaR : ∀ k, (sa k : ℝ) = dTime η (heightLength (1 - (sJ : ℝ)) η) k :=
    fun k => (doubling_interval (η := η) hF hJF k).1
  have hd := isDoubling_of hF hJF
  induction k with
  | zero =>
    intro _
    have e : sa 0 = sJ := NNReal.coe_injective ((hsaR 0).trans (dTime_zero hJpos))
    rw [e, pow_zero, one_mul]
    linarith only [hδ]
  | succ k ih =>
    intro hT
    have hle : sa k ≤ sa (k + 1) := by
      rw [← NNReal.coe_le_coe, hsaR, hsaR]
      exact dTime_mono η hJ0 (Nat.le_succ k)
    have hbk : min (dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)).toNNReal sF = sa (k + 1) :=
      min_eq_left (hT.trans hTF)
    have hh : heightLength (1 - (sa (k + 1) : ℝ)) η = 2 * heightLength (1 - (sa k : ℝ)) η := by
      rw [(hd (k + 1)).2.2.1, (hd k).2.2.1, pow_succ]
      ring
    have h1 := hfull k _ _ (hd k) (hle.trans hT) (sa (k + 1)) hle (le_min hbk.ge hT) hh
    have h2 := ih (hle.trans hT)
    have e : (1 / 4 : ℝ) ^ (k + 1) * m sJ = ((1 / 4 : ℝ) ^ k * m sJ) / 4 := by rw [pow_succ]; ring
    rw [e]
    linarith only [h1, h2, hδ]

/-- **Step 2, the `o_M(1)` part (geometric series and last fraction).** -/
theorem disp_om_le {η : ℝ} {sJ sF T : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (hTF : T ≤ sF)
    {m : ℝ≥0 → ℝ} {δ e L : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ k sa sb, IsDoubling η sJ sF k sa sb → sa ≤ T → ∀ t, sa ≤ t → t ≤ min sb T →
      (L ≤ heightLength (1 - t) η → m t ≤ 101 / 91 * (m sa + e)) ∧
        (heightLength (1 - t) η = 2 * heightLength (1 - sa) η → m t ≤ m sa / 4 + δ)) :
    ∀ t, sJ ≤ t → t ≤ T → L ≤ heightLength (1 - t) η → ∃ k : ℕ, heightLength (1 - t) η ≤ 2 ^ (k + 1) * heightLength (1 - sJ) η ∧
      m t ≤ 101 / 91 * ((1 / 4 : ℝ) ^ k * m sJ + 4 / 3 * δ + e) := by
  set hJ := heightLength (1 - (sJ : ℝ)) η with hhJ
  have hJpos : 0 < 1 - (sJ : ℝ) + η := by
    have : (sJ : ℝ) ≤ sF := hJF
    linarith only [hF, this]
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  set sa : ℕ → ℝ≥0 := fun k => (dTime η hJ k).toNNReal with hsa
  set sb : ℕ → ℝ≥0 := fun k => min (dTime η hJ (k + 1)).toNNReal sF with hsb
  have hsaR : ∀ k, (sa k : ℝ) = dTime η hJ k := fun k => (doubling_interval (η := η) hF hJF k).1
  have hd : ∀ k, IsDoubling η sJ sF k (sa k) (sb k) := isDoubling_of hF hJF
  intro t ht1 ht2 hL
  have htF : (t : ℝ) ≤ sF := NNReal.coe_le_coe.2 (ht2.trans hTF)
  have h1 : dTime η hJ 0 ≤ t := by
    rw [dTime_zero hJpos]
    exact NNReal.coe_le_coe.2 ht1
  obtain ⟨k, hk1, hk2⟩ := exists_dTime_le η h1 (by linarith only [hF, htF])
  have hat : sa k ≤ t := by
    rw [← NNReal.coe_le_coe, hsaR]
    exact hk1
  have htb : t ≤ sb k := by
    refine le_min ?_ (ht2.trans hTF)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hk2.le)]
    exact hk2.le
  refine ⟨k, ?_, ?_⟩
  · have hb : (sb k : ℝ) ≤ sF := NNReal.coe_le_coe.2 (hd k).2.1
    have hm := QD.Lib.DoublingScales.heightLength_le (η := η) (NNReal.coe_le_coe.2 htb) (by linarith only [hF, hb])
    have hsbk := (hd k).2.2.2
    have hsak := (hd k).2.2.1
    have hmin := min_le_left (2 * heightLength (1 - (sa k : ℝ)) η) (heightLength (1 - (sF : ℝ)) η)
    rw [← hsbk, hsak] at hmin
    have e : (2 : ℝ) ^ (k + 1) * hJ = 2 * (2 ^ k * hJ) := by rw [pow_succ]; ring
    rw [e]
    linarith only [hm, hmin]
  · have hs := (hstep k (sa k) (sb k) (hd k) (hat.trans ht2) t hat (le_min htb ht2)).1 hL
    have hg := disp_start_geom hF hJF hTF hδ (fun k sa sb hd hT t h1 h2 => (hstep k sa sb hd hT t h1 h2).2) k
      (hat.trans ht2)
    have h101 : (101 / 91 : ℝ) * (m (sa k) + e) ≤ 101 / 91 * ((1 / 4 : ℝ) ^ k * m sJ + 4 / 3 * δ + e) := by
      have : m (sa k) + e ≤ (1 / 4 : ℝ) ^ k * m sJ + 4 / 3 * δ + e := by linarith only [hg]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    linarith only [hs, h101]

/-- `4^{-k} ≤ 4J^{-78}` once `J^{40} ≤ h ≤ 2^{k+1} h_J` with `h_J ≤ J`. -/
lemma four_pow_le_of_height {J hJ h : ℝ} (hJ1 : 1 ≤ J) (hJJ : hJ ≤ J) {k : ℕ} (hh : J ^ (40 : ℝ) ≤ h)
    (hk : h ≤ 2 ^ (k + 1) * hJ) : (1 / 4 : ℝ) ^ k ≤ 4 * J ^ (-78 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have h1 : J ^ (40 : ℝ) ≤ 2 ^ (k + 1) * J :=
    hh.trans (hk.trans (mul_le_mul_of_nonneg_left hJJ (by positivity)))
  have e40 : J ^ (40 : ℝ) = J ^ (39 : ℝ) * J := by
    rw [← Real.rpow_add_one hJ0.ne']
    norm_num
  rw [e40] at h1
  have h2 : J ^ (39 : ℝ) ≤ 2 ^ (k + 1) := le_of_mul_le_mul_right h1 hJ0
  have h3 : 39 * Real.logb 2 J ≤ ((k + 1 : ℕ) : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hJ0 _) h2
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hJ0, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      at this
  have h4 := four_pow_neg_le hJ1 h3
  have e : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4) ^ k / 4 := by rw [pow_succ]; ring
  rw [e] at h4
  linarith only [h4]

/-- **Step 2, the `o_M(1)` bound at `h ≥ J^{40}`**: `m t ≤ (101/91)(4J^{-78} m(s_J) + (4/3)δ + e)`. -/
theorem disp_om_le_of_J {η J : ℝ} {sJ sF T : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (hTF : T ≤ sF)
    (hJ1 : 1 ≤ J) (hJJ : heightLength (1 - (sJ : ℝ)) η ≤ J) {m : ℝ≥0 → ℝ} {δ e : ℝ} (hδ : 0 ≤ δ) (h0 : 0 ≤ m sJ)
    (hstep : ∀ k sa sb, IsDoubling η sJ sF k sa sb → sa ≤ T → ∀ t, sa ≤ t → t ≤ min sb T →
      (J ^ (40 : ℝ) ≤ heightLength (1 - t) η → m t ≤ 101 / 91 * (m sa + e)) ∧
        (heightLength (1 - t) η = 2 * heightLength (1 - sa) η → m t ≤ m sa / 4 + δ))
    {t : ℝ≥0} (ht1 : sJ ≤ t) (ht2 : t ≤ T) (hh : J ^ (40 : ℝ) ≤ heightLength (1 - t) η) :
    m t ≤ 101 / 91 * (4 * J ^ (-78 : ℝ) * m sJ + 4 / 3 * δ + e) := by
  obtain ⟨k, hk, hm⟩ := disp_om_le hF hJF hTF hδ hstep t ht1 ht2 hh
  have h4 := four_pow_le_of_height hJ1 hJJ hh hk
  have h5 : (1 / 4 : ℝ) ^ k * m sJ ≤ 4 * J ^ (-78 : ℝ) * m sJ := mul_le_mul_of_nonneg_right h4 h0
  have h6 : (101 / 91 : ℝ) * ((1 / 4 : ℝ) ^ k * m sJ + 4 / 3 * δ + e) ≤
      101 / 91 * (4 * J ^ (-78 : ℝ) * m sJ + 4 / 3 * δ + e) :=
    mul_le_mul_of_nonneg_left (by linarith only [h5]) (by norm_num)
  linarith only [hm, h6]

/-- (7.49) read in `ℝ`: `ofReal x ≤ ofReal a + D` with `D ≤ ofReal Δ` gives `x ≤ a + Δ`. -/
lemma le_add_of_ofReal_le {x a Δ : ℝ} {D : ENNReal} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) (hD : D ≤ ENNReal.ofReal Δ)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal a + D) : x ≤ a + Δ := by
  have h1 : ENNReal.ofReal x ≤ ENNReal.ofReal (a + Δ) := by
    rw [ENNReal.ofReal_add ha hΔ]
    exact h.trans (add_le_add_right hD _)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith only [ha, hΔ])).1 h1

/-- **The supremum bound on the last fraction** ((7.49) of Lemma 7.12 for every upper bound `m_*`, with
`Δᵢ ≤ Δ` and a finite upper bound): `𝗆(t) ≤ (101/91)(𝗆_in + ε₃/101 + Δ)` on the stopped interval `L`. -/
lemma disp_le_of_sup {L : Set ℝ≥0} {m : ℝ≥0 → ℝ} {m0 ε₃ Δ Bd : ℝ} {D : ENNReal} (hm : ∀ t ∈ L, 0 ≤ m t) (hm0 : 0 ≤ m0)
    (hε : 0 ≤ ε₃) (hΔ : 0 ≤ Δ) (hD : D ≤ ENNReal.ofReal Δ) (hbd : ∀ t ∈ L, m t ≤ Bd)
    (h : ∀ mstar : ℝ, (∀ t ∈ L, m t ≤ mstar) → ∀ t ∈ L,
      ENNReal.ofReal (m t) ≤ ENNReal.ofReal (m0 + 10 / 101 * mstar + 1 / 101 * ε₃) + D) :
    ∀ t ∈ L, m t ≤ 101 / 91 * (m0 + ε₃ / 101 + Δ) := by
  intro t ht
  have hb : BddAbove (Set.range fun u : L => m u) := ⟨Bd, by rintro _ ⟨u, rfl⟩; exact hbd u u.2⟩
  have key := le_div_of_sup_bound (ι := L) (m := fun u => m u) (A := m0 + ε₃ / 101 + Δ) (q := 10 / 101)
    (by norm_num) hb (fun mstar hstar u => by
      have hs : ∀ t ∈ L, m t ≤ mstar := fun t ht => hstar ⟨t, ht⟩
      have h0 : 0 ≤ mstar := (hm u u.2).trans (hs u u.2)
      have := le_add_of_ofReal_le (by positivity) hΔ hD (h mstar hs u u.2)
      linarith only [this]) ⟨t, ht⟩
  have e : (m0 + ε₃ / 101 + Δ) / (1 - 10 / 101) = 101 / 91 * (m0 + ε₃ / 101 + Δ) := by ring
  rw [e] at key
  exact key

end QD.Propagation
