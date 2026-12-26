module

public import QD.Proofs.M8Tail.Step4OscCore
public import QD.Proofs.M8Tail.Step4Osc
public import QD.Proofs.M8Tail.RowConst
public import QD.Proofs.M8Tail.RowJump
public import QD.Lib.M8Lengths

/-!
# `osc_bound : OscBound` (proof of Lemma 13.9)

"Between consecutive points on a continuous stretch the row bracket bound in Step 1 and the drift bound `CR⁸h⁴` including
`XSX` show that the stopped oscillation of every `Xf` is below `ℓ_in^{-100}` in maximum norm outside probability `o(1)`, by the
same scalar martingale inequality and (13.10)."

Constants: `μosc = min(1/4, ε₂₀)` (`rates_on` at `[min a 0, max b 0]`), `μ₀osc = 1`, `qStar₀ = 0`, and `M₀` so large that
`ℓ_in ≥ M^{9·10^{-10}}` satisfies `eventually_final` (as in `row_bound`). If `t_k ≥ s_fin` the event is empty. Otherwise
`osc_core` on `[t_k, T]`, `T = min(t_k + δ, s_fin)`, `δ = ℓ_in^{-10C_vol-300}`, with the live sets of `row_bound`
(`B = ℓ² + R² + 256/(4 - A²) + 2`), the liveness of `reached_stretch_live` (`a = t_k`, `b = s' = t`), the rates of `rates_on`
with `K_u = 1`, `u = ℓ_in^{-0.015}h(t_k)²/4`, `K = u²/(2ℓ_in^{0.001})`, and the numerics `osc_num_rate`, `osc_num_drift`
(`h(T)² ≤ η⁻¹ ≤ ℓ² ≤ ℓ_in^{C_vol}`, `(1 - T)⁻¹ ≤ ℓ²`, `h(t_k) ≥ ℓ_in/2 ≥ 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ENNReal

namespace QD.M8Tail

/-- `h(τ, η)² ≤ η⁻¹`. -/
lemma height_sq_le_inv {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) : heightLength τ η ^ 2 ≤ η⁻¹ := by
  unfold heightLength
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num
  rw [Real.rpow_neg_one]
  exact inv_anti₀ hη (by linarith)

/-- `(1 - T)⁻¹ ≤ ℓ²` for `T ≤ s_fin`. -/
lemma inv_one_sub_le {T ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hT : T ≤ M8.finTime ℓ) : (1 - T)⁻¹ ≤ ℓ ^ 2 := by
  have e : 1 - M8.finTime ℓ = (ℓ ^ 2)⁻¹ := by
    rw [M8.finTime, Real.rpow_neg (by linarith), Real.rpow_two]
    ring
  have hpos : 0 < (ℓ ^ 2)⁻¹ := by positivity
  calc (1 - T)⁻¹ ≤ ((ℓ ^ 2)⁻¹)⁻¹ := inv_anti₀ hpos (by linarith)
    _ = ℓ ^ 2 := inv_inv _

/-- The exponent of the martingale event: `u²/(2K) = ℓ_in^{0.001}` for `K = u²/(2ℓ_in^{0.001})`. -/
lemma exponent_eq {u w : ℝ} (hu : u ≠ 0) (hw : 0 < w) : -(u ^ 2) / (2 * (u ^ 2 / (2 * w))) = -w := by
  have : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  field_simp

/-- The probability of the martingale event of the oscillation is at most `ℓ_in^{-K}`. -/
lemma osc_fin {L Cvol K u : ℝ} {n : ℕ} (hL : 1 ≤ L) (hCvol : 0 ≤ Cvol) (hu : 0 < u) (hw : 0 < L ^ (1 / 1000 : ℝ))
    (hn : (n : ℝ) ^ 3 ≤ L ^ Cvol)
    (hfin0 : 4 * (2 * Cvol * Real.log L + 4) * L ^ Cvol * Real.exp (-(L ^ (1 / 1000 : ℝ))) ≤ L ^ (-K)) :
    4 * (n : ℝ) ^ 3 * Real.exp (-(u ^ 2) / (2 * (u ^ 2 / (2 * L ^ (1 / 1000 : ℝ))))) ≤ L ^ (-K) := by
  rw [exponent_eq hu.ne' hw]
  have hlg : 1 ≤ 2 * Cvol * Real.log L + 4 := by
    have := mul_nonneg hCvol (Real.log_nonneg hL)
    linarith
  have hex := (Real.exp_pos (-(L ^ (1 / 1000 : ℝ)))).le
  have hn0 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have hP0 : 0 ≤ L ^ Cvol := Real.rpow_nonneg (by linarith) _
  have h1 : (n : ℝ) ^ 3 ≤ (2 * Cvol * Real.log L + 4) * L ^ Cvol := by nlinarith
  calc 4 * (n : ℝ) ^ 3 * Real.exp (-(L ^ (1 / 1000 : ℝ)))
      ≤ 4 * ((2 * Cvol * Real.log L + 4) * L ^ Cvol) * Real.exp (-(L ^ (1 / 1000 : ℝ))) := by gcongr
    _ = _ := by ring
    _ ≤ _ := hfin0

/-- **The oscillation of Step 4.** -/
theorem osc_bound (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hNoise : QD.M3Noise.Stmt)
    (hRes : QD.M3Residual.Stmt) : OscBound := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  have ha' : -2 < min a 0 := lt_min ha (by norm_num)
  have hab' : min a 0 ≤ max b 0 := (min_le_right _ _).trans (le_max_right _ _)
  have hb' : max b 0 < 2 := max_lt hb (by norm_num)
  obtain ⟨C, L₀, ε₂₀, hC, hL₀, hε₂₀, hlr⟩ := rates_on hNoise hRes hc0 hc1 ha' hab' hb'
  refine ⟨min (1 / 4) ε₂₀, lt_min (by norm_num) hε₂₀, fun μ hμ hμ' => ?_⟩
  have hμ4 : μ ≤ 1 / 4 := hμ'.trans (min_le_left _ _)
  have hμε : μ ≤ ε₂₀ := hμ'.trans (min_le_right _ _)
  refine ⟨1, one_pos, fun μ₀ hμ₀ hμ₀' b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  refine ⟨0, fun qStar _ qin cbox hcbox Cgrid hCgrid K => ?_⟩
  set A := max |a| |b| with hAd
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hK' : 0 ≤ 256 / (4 - A ^ 2) := div_nonneg (by norm_num) (by nlinarith)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_final hCvol.le C K L₀ (256 / (4 - A ^ 2)))
  set e : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with hed
  have he : 0 < e := by positivity
  refine ⟨max (max 1 1) (max L₁ 1 ^ e⁻¹), fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs cd hcl hcd 𝒢 h𝒢 hord =>
    ?_⟩
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right (1 : ℝ) 1).trans ((le_max_left _ _).trans hM)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  obtain ⟨hMe, hℓinℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL₁ℓ : L₁ ≤ M8.ellIn M Θ := ell_large he hM hMe
  obtain ⟨⟨hL1, -, h8C, hfin0⟩, ⟨hL2, hR2, hlogR, hb10⟩, hL₀ℓ, h28, hLK⟩ := hL₁ _ hL₁ℓ
  obtain ⟨hs0half, hτ, hR1, hbR, hbR', hR6, hs₀0⟩ := const_facts hL2 hR2 hb10 hLK
  dsimp only
  intro Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule tk tr j f hs₀ hj hf
  obtain ⟨hsF1, hzre, hzim, hη0, hz1, hreA, hzinv⟩ := param_facts (j := j) hE hℓ1 h28 hj
  have hz0 : 0 < (M8.param E ℓ j).im := hzim ▸ hη0
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hMr (by norm_num)).trans hset.2.2.2.1
  have hord1 := hord.1
  obtain ⟨hnM, -, hn3⟩ := orders_facts hΘ1 hℓ1 hord1
  have hℓ2 : ℓ ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by
    have : 0 ≤ ((M8.sideLength ℓ : ℕ) : ℝ) ^ 3 := by positivity
    have : 0 ≤ (M : ℝ) ^ 2 := by positivity
    linarith
  have hlog : Real.log ((M8.sideLength ℓ : ℝ) + M) ≤ M8.radius (M8.ellIn M Θ) :=
    log_le_radius (by linarith only [hL1]) hM1 hnM hlogR
  -- the empty case
  by_cases htF : tk < M8.finTime ℓ
  swap
  · refine le_trans (measure_mono (t := ∅) fun ω hω => ?_) (by rw [measure_empty]; exact zero_le)
    obtain ⟨t, h1, -, h3, -⟩ := hω
    exact absurd (h1.trans_le h3) (not_lt.2 (not_lt.1 htF))
  set δ : ℝ := M8.ellIn M Θ ^ (-(10 * Cvol + 300)) with hδd
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by linarith only [hL1]) _
  set T : ℝ := min (tk + δ) (M8.finTime ℓ) with hTd
  have htT : tk < T := lt_min (by linarith) htF
  have hTF : T ≤ M8.finTime ℓ := min_le_right _ _
  have hT1 : T < 1 := hTF.trans_lt hsF1
  have hhalf : ∀ r, M8.startTime (M8.ellIn M Θ) ≤ r → r ≤ T →
      M8.ellIn M Θ / 2 ≤ heightLength (1 - r) (M8.param E ℓ j).im := fun r h1 h2 => by
    rw [hzim]
    exact half_le_height (by linarith only [hL1]) h1 (by linarith) hη0 (QD.Lib.M8Shared.eta_le hL1 hℓinℓ hj)
  -- heights and numerics
  set hk := heightLength (1 - tk) (M8.eta ℓ j) with hkd
  set hT := heightLength (1 - T) (M8.param E ℓ j).im with hTd'
  have hk1 : 1 ≤ hk := by
    have := hhalf tk hs₀ htT.le
    rw [hzim] at this
    linarith
  have hT2 : hT ^ 2 ≤ M8.ellIn M Θ ^ Cvol :=
    ((height_sq_le_inv (by linarith) hz0).trans hzinv).trans hℓ2
  have hQ : (1 - T)⁻¹ ≤ M8.ellIn M Θ ^ Cvol := (inv_one_sub_le hℓ1 hTF).trans hℓ2
  have hQ0 : 0 ≤ (1 - T)⁻¹ := inv_nonneg.2 (by linarith)
  have hrate := osc_num_rate hL2 hC h8C hCvol hk1 hT2 hQ0 hQ hδd
  have hdrift := osc_num_drift hL2 hC h8C hCvol hk1 hT2 hQ0 hQ hδd
  rw [← div_eq_mul_inv] at hdrift
  have hthr0 : 0 < M8.ellIn M Θ ^ (-0.015 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hL1]) _
  have hu : 0 < M8.ellIn M Θ ^ (-0.015 : ℝ) * hk ^ 2 / 4 := by positivity
  have hw : 0 < M8.ellIn M Θ ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hL1]) _
  have hfin := osc_fin (n := M8.sideLength ℓ) hL1 hCvol.le hu hw hn3 hfin0
  -- the core
  have hR0 : 0 ≤ M8.radius (M8.ellIn M Θ) ^ 2 := sq_nonneg _
  have hHH : ∀ ω (u : ℝ≥0), (hermitianBM (walkMatrix cd Λ) What u ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ u ω
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  have hcore := osc_core hIto hFormula hExists hRC hVille hc0 hc1 ha' hab' hb' hΛ
    hcl hcd hM1 hL1 hℓinℓ hzre hz0 hz1 (μ := μ)
    (B := ℓ ^ 2 + M8.radius (M8.ellIn M Θ) ^ 2 + 256 / (4 - A ^ 2) + 2) (by linarith only [sq_nonneg ℓ, hR0, hK'])
    hlaw.2.1 hYm (fun ω s hs => isHermitian_ytilde (hrule ω) hs)
    (Reach := fun ω t => M8.IsReachedLeft (walkMatrix cd Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol
      qStar (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) (g₀ ω) t)
    (g₀ := fun ω => g₀ ω j) (fun ω t hR => hR.2.1 j hj) hs₀0 hs₀ htT hT1
    (fun ω hcont t hR h1 h2 hno r hr => reached_stretch_live (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1) hcf hcd hj
      hA2 hreA hz0 hz1 hs0half hτ hμ4 hR1 hbR hbR' hL1 (Nat.cast_nonneg _) (zero_le_one.trans hCpr)
      (hzinv.trans (by linarith only [hR0, hK'])) (by linarith only [sq_nonneg ℓ, hK'])
      (by linarith only [sq_nonneg ℓ, hR0]) (by linarith only [sq_nonneg ℓ, hR0, hK']) (fun u => hHH ω _)
      (fun s hs => isHermitian_ytilde (hrule ω) hs) hcont (h2.trans hT1.le) hR hs₀ h1 le_rfl hno r hr)
    (ρ := C * M8.radius (M8.ellIn M Θ) ^ 12 * M8.ellIn M Θ ^ (-(4 / 100 : ℝ)) * hT ^ 6 * 1 ^ 2)
    (Zb := C * M8.radius (M8.ellIn M Θ) ^ 1000 * M8.ellIn M Θ ^ (-(4 / 100 : ℝ)) * hT ^ 4 * 1)
    (fun Hr hHr gr hgr op p hp hH hpr G₁ G₂ hcl' v hv x =>
      (hlr (M8.ellIn M Θ) hL₀ℓ μ hμ hμε _ Λ hΛ cd hcl hcd M hM1 _ hzre hz0 hz1 _ T
        (ℓ ^ 2 + M8.radius (M8.ellIn M Θ) ^ 2 + 256 / (4 - A ^ 2) + 2) tk T hs₀0 hs₀ le_rfl hT1 hR6 hlog hhalf
        Hr hHr gr hgr op p hp hH hpr G₁ G₂ hcl').1 v 1 one_pos hv x)
    hu (by ring) (by positivity) (by positivity) (by positivity) (by linarith [min_le_left (tk + δ) (M8.finTime ℓ)])
    hrate hdrift hfin f hf tr
  refine le_trans (measure_mono fun ω hω => ?_) hcore
  obtain ⟨t, h1, h2, h3, h4, h5, gk, g, h6, h7, x, hx⟩ := hω
  exact ⟨t, h1, le_min h2 h3, h4, h5, gk, g, h6, h7, x, hx⟩

end QD.M8Tail
