module

public import QD.Statements.M8.M8Distances
public import QD.Proofs.M8PersistClaim.Clauses
public import QD.Lib.M8Lengths

/-!
# Clauses (i)-(ii) at the reached sides (§13.4, §13.5)

"Intersect its conclusions with those of Lemma 13.8 ... Every quantity in the stopping rule stays strictly below its
threshold." With `μ₀ ≤ μ/(4C_dist)` and `M` so large that `C ℓ_in^{-0.014} < μ/2` and `ℓ_in > 1`, the bounds of
Lemma 13.8 (`C_dist μ₀ + Cℓ_in^{-0.014}`, `ℓ_in^{-0.02}`, `1/2`) are below the thresholds `μ`, `ℓ_in^{-0.01}`, `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

/-- A threshold `L₀ > 1` beyond which `C x^{-0.014} < μ/2`. -/
lemma exists_large_length {C μ : ℝ} (hμ : 0 < μ) :
    ∃ L₀ : ℝ, 1 < L₀ ∧ ∀ x : ℝ, L₀ ≤ x → C * x ^ (-0.014 : ℝ) < μ / 2 := by
  have hlim : Tendsto (fun x : ℝ => C * x ^ (-0.014 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.014)).const_mul C
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds (half_pos hμ))).and (eventually_gt_atTop 1))
  exact ⟨L₀, (hL₀ L₀ le_rfl).2, fun x hx => (hL₀ x hx).1⟩

/-- The initial length exceeds `L₀` once `M ≥ L₀^{1/(9·10⁻¹⁰)}`. -/
lemma le_ellIn {M : ℕ} {b₁ b₂ cbox Θ ℓ L₀ : ℝ} (hM : 1 ≤ M) (h : M8.IsSetup M b₁ b₂ cbox Θ ℓ) (hL₀ : 0 ≤ L₀)
    (hML : L₀ ^ ((9 / 10 * (10 : ℝ) ^ (-9 : ℤ))⁻¹) ≤ M) : L₀ ≤ M8.ellIn M Θ := by
  have ha : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  refine le_trans ?_ (QD.Lib.M8Lengths.ellIn_bounds hM h).1
  calc L₀ = (L₀ ^ ((9 / 10 * (10 : ℝ) ^ (-9 : ℤ))⁻¹)) ^ (9 / 10 * (10 : ℝ) ^ (-9 : ℤ)) :=
        (Real.rpow_inv_rpow hL₀ ha.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hL₀ _) hML ha.le

/-- Clauses (i)-(ii) at reached sides, from Lemma 13.8. -/
theorem dist_step (hdist : QD.M8Distances.Stmt) : Shape badDist := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨Cd, hCd, μm, hμm, hμm', k⟩ := hdist cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μm, hμm, hμm', fun μ hμ hμle => ?_⟩
  obtain ⟨n, hn, hn', l⟩ := k μ hμ hμle
  refine ⟨min n (μ / (4 * Cd)), lt_min hn (by positivity), (min_le_left _ _).trans_lt hn',
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨q₀, r⟩ := l μ₀ hμ₀ (hμ₀le.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  have hCμ : Cd * μ₀ ≤ μ / 4 := by
    have := (le_div_iff₀ (by positivity)).1 (hμ₀le.trans (min_le_right _ _))
    linarith
  refine ⟨q₀, fun qStar hq qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  obtain ⟨C, -, r'⟩ := r qStar hq qin cbox hcbox Cgrid hCgrid
  obtain ⟨M₀, u⟩ := r' ε hε
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_large_length (C := C) hμ
  refine ⟨max (max M₀ 1) (L₀ ^ ((9 / 10 * (10 : ℝ) ^ (-9 : ℤ))⁻¹)),
    fun M hM Θ ℓ hset hcell E hE Λ inst hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have e := u M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc
    hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hLℓ : L₀ ≤ ℓin := le_ellIn hM1 hset (by linarith) ((le_max_right _ _).trans hM)
  have hX : Cd * μ₀ + C * ℓin ^ (-0.014 : ℝ) < μ := by
    have := hL₀ ℓin hLℓ
    linarith
  have hpow : ℓin ^ (-0.02 : ℝ) < ℓin ^ (-0.01 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  refine le_trans (measure_mono fun ω hω => ?_) e
  obtain ⟨t, ht0, htF, side, hR, j, hj, g, hg, hng⟩ := hω
  beta_reduce at hng
  unfold DistClauses at hng
  refine ⟨t, ht0, htF, side, hR, j, hj, g, hg, fun hb => hng ?_⟩
  obtain ⟨hblk, hdw, hds, hdisp⟩ := hb
  exact ⟨hdw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hμ).2 hX), hds.trans_lt hX,
    fun x y => (hblk x y).trans_lt hpow, fun hp i => (hdisp hp i).trans_lt (by norm_num)⟩

end QD.M8PersistClaim
