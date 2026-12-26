module

public import QD.Proofs.M8Tail.RowCore
public import QD.Proofs.M8Tail.RowConst
public import QD.Proofs.M8Tail.RowJump
public import QD.Proofs.M8Tail.Step1Row
public import QD.Lib.M8Lengths
public import QD.Lib.RangeOne

/-!
# (13.24) (proof of Lemma 13.9): `row_bound : RowBound`, plan item (P4)

"At every reached `s'` under consideration this gives, for the fixed test, `‖(X_{s'} - X̄_{s'})f‖_∞ ≤ ℓ_in^{-0.015}h(s')²`."

The constants: `μrow = min(μ_J, 1/4, ε₂₀)` (`xjump_row`, `liveAt_of_clauses`, `live_rates`), `μ₀row = μ₀_J`, `qStar₀ = q_J`, and
`M₀ ≥ M_J` so large that `ℓ_in ≥ M^{9·10^{-10}}` (`QD.Lib.M8Lengths.ellIn_bounds`) satisfies `eventually_final`. The rates
are `live_rates` at `a' = min a 0`, `b' = max b 0` (the real part of `z_j` lies there, `M8Shared.param_re_mem`); the live
sets use `B = ℓ² + R² + 256/(4 - A²) + 2`, `A = max |a| |b|`. Then `row_core` with `hreachlive` from `reached_stretch_live`
and `hjumpω` from `xjump_row` (the right side of a correction `t < s'` is reached since `s'` is; at `t = s'` for side `true`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ENNReal

namespace QD.M8Tail

/-- **(13.24).** -/
theorem row_bound (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hNoise : QD.M3Noise.Stmt)
    (hRes : QD.M3Residual.Stmt) (hXjump : QD.M8XjumpClaim.Stmt) : RowBound := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  have ha' : -2 < min a 0 := lt_min ha (by norm_num)
  have hab' : min a 0 ≤ max b 0 := (min_le_right _ _).trans (le_max_right _ _)
  have hb' : max b 0 < 2 := max_lt hb (by norm_num)
  obtain ⟨C, L₀, ε₂₀, hC, hL₀, hε₂₀, hlr⟩ := rates_on hNoise hRes hc0 hc1 ha' hab' hb'
  obtain ⟨μJ, hμJ, hJ1⟩ := xjump_row hXjump cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min (min μJ (1 / 4)) ε₂₀, lt_min (lt_min hμJ (by norm_num)) hε₂₀, fun μ hμ hμ' => ?_⟩
  have hμJ' : μ ≤ μJ := hμ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ4 : μ ≤ 1 / 4 := hμ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμε : μ ≤ ε₂₀ := hμ'.trans (min_le_right _ _)
  obtain ⟨μ₀J, hμ₀J, hJ2⟩ := hJ1 μ hμ hμJ'
  refine ⟨μ₀J, hμ₀J, fun μ₀ hμ₀ hμ₀' b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qJ, hJ3⟩ := hJ2 μ₀ hμ₀ hμ₀' b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨qJ, fun qStar hqS qin cbox hcbox Cgrid hCgrid K => ?_⟩
  obtain ⟨MJ, hJ4⟩ := hJ3 qStar hqS qin cbox hcbox Cgrid hCgrid
  set A := max |a| |b| with hAd
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hK' : 0 ≤ 256 / (4 - A ^ 2) := div_nonneg (by norm_num) (by nlinarith)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_final hCvol.le C K L₀ (256 / (4 - A ^ 2)))
  set e : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with hed
  have he : 0 < e := by positivity
  refine ⟨max (max MJ 1) (max L₁ 1 ^ e⁻¹), fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs cd hcl hcd 𝒢 h𝒢 hord =>
    ?_⟩
  have hMJ : MJ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right MJ 1).trans ((le_max_left _ _).trans hM)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  obtain ⟨hMe, hℓinℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL₁ℓ : L₁ ≤ M8.ellIn M Θ := ell_large he hM hMe
  obtain ⟨⟨hL1, hkL, h8C, hfin0⟩, ⟨hL2, hR2, hlogR, hb10⟩, hL₀ℓ, h28, hLK⟩ := hL₁ _ hL₁ℓ
  obtain ⟨hs0half, hτ, hR1, hbR, hbR', hR6, hs₀0⟩ := const_facts hL2 hR2 hb10 hLK
  dsimp only
  intro Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule s₁ s' side tr j f hs₀ hs₁ hs' hj hf hh
    hh₁
  -- the parameter and the orders
  obtain ⟨hsF1, hzre, hzim, hη0, hz1, hreA, hzinv⟩ := param_facts (j := j) hE hℓ1 h28 hj
  have hs'1 : s' < 1 := hs'.trans_lt hsF1
  have hz0 : 0 < (M8.param E ℓ j).im := hzim ▸ hη0
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hMr (by norm_num)).trans hset.2.2.2.1
  have hord1 := hord.1
  obtain ⟨hnM, hℓC, hn3⟩ := orders_facts hΘ1 hℓ1 hord1
  have hlog : Real.log ((M8.sideLength ℓ : ℝ) + M) ≤ M8.radius (M8.ellIn M Θ) :=
    log_le_radius (by linarith only [hL1]) hM1 hnM hlogR
  have hhalf : ∀ r, M8.startTime (M8.ellIn M Θ) ≤ r → r ≤ s' →
      M8.ellIn M Θ / 2 ≤ heightLength (1 - r) (M8.param E ℓ j).im := fun r h1 h2 => by
    rw [hzim]
    exact half_le_height (by linarith only [hL1]) h1 (h2.trans hs'1.le) hη0 (QD.Lib.M8Shared.eta_le hL1 hℓinℓ hj)
  obtain ⟨hQ1, hQ, hδh⟩ := ratio_bounds hL1 hη0 hs₁ hs'1 hh hh₁
  -- the live sets
  have hR0 : 0 ≤ M8.radius (M8.ellIn M Θ) ^ 2 := sq_nonneg _
  have hHH : ∀ ω (u : ℝ≥0), (hermitianBM (walkMatrix cd Λ) What u ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ u ω
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  refine le_trans (measure_mono fun ω hω => ?_) (row_core hIto hFormula hExists hRC hVille hc0 hc1 ha' hab' hb' hΛ
    hcl hcd hM1 hL1 hℓinℓ hzim hzre hz0 hz1 (μ := μ)
    (B := ℓ ^ 2 + M8.radius (M8.ellIn M Θ) ^ 2 + 256 / (4 - A ^ 2) + 2) (by linarith only [sq_nonneg ℓ, hR0, hK'])
    hlaw.2.1 hYm
    (fun ω s hs => isHermitian_ytilde (hrule ω) hs)
    (Reach := fun ω => M8.IsReachedLeft (walkMatrix cd Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol
      qStar (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) (g₀ ω) s')
    (Badd := fun ω => side = true → M8.IsReachedRight (walkMatrix cd Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ
      (M8.ellIn M Θ) Λobs qpol qStar (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) (g₀ ω) s')
    (g₀ := fun ω => g₀ ω j) (fun ω hR => hR.2.1 j hj) hs₀0 hs₀ hs₁ hs'1
    (fun ω hcont hR a' b' h1 h2 h3 hno r hr => reached_stretch_live (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1) hcf hcd hj
      hA2 hreA hz0 hz1 hs0half hτ hμ4 hR1 hbR hbR' hL1 (Nat.cast_nonneg _) (zero_le_one.trans hCpr)
      (hzinv.trans (by linarith only [hR0, hK'])) (by linarith only [sq_nonneg ℓ, hK'])
      (by linarith only [sq_nonneg ℓ, hR0]) (by linarith only [sq_nonneg ℓ, hR0, hK']) (fun u => hHH ω _)
      (fun s hs => isHermitian_ytilde (hrule ω) hs) hcont hs'1.le hR h1 h2 h3 hno r hr)
    hC (fun t₀ t₁ h1 h2 => by
      have := hlr (M8.ellIn M Θ) hL₀ℓ μ hμ hμε _ Λ hΛ cd hcl hcd M hM1 _ hzre hz0 hz1 _ s'
        (ℓ ^ 2 + M8.radius (M8.ellIn M Θ) ^ 2 + 256 / (4 - A ^ 2) + 2) t₀ t₁ hs₀0 h1 h2 hs'1 hR6 hlog hhalf
      rw [hzim] at this
      exact this)
    (fun ω hR hBa t hct h1 h2 hside gl gr hgl hgr => by
      have hreach : M8.IsReachedRight (walkMatrix cd Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar
          (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) (g₀ ω) t := by
        rcases hside with hlt' | hside
        · exact ⟨⟨hR.1, hR.2.1, fun u hu1 hu2 => hR.2.2 u hu1 (hu2.trans hlt')⟩,
            (hR.2.2 t (hs₀.trans h1.le) hlt').1⟩
        · rcases h2.lt_or_eq with hlt' | rfl
          · exact ⟨⟨hR.1, hR.2.1, fun u hu1 hu2 => hR.2.2 u hu1 (hu2.trans hlt')⟩,
            (hR.2.2 t (hs₀.trans h1.le) hlt').1⟩
          · exact hBa hside
      have hx := hJ4 M hMJ Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs cd hcl hcd 𝒢 h𝒢 hord
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1) hL1 (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
        (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)
        (fun u => (⟨hHH ω _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩ :
          (hermitianBM (walkMatrix cd Λ) What u.toNNReal ω).IsHermitian ∧
            IsRangeOne (hermitianBM (walkMatrix cd Λ) What u.toNNReal ω))) (fun u => hlaw.2.2.2.1 u ω) (hrule ω) t hct
        (hs₀.trans h1.le) (h2.trans hs') (hs₀0.trans (hs₀.trans h1.le)) (h2.trans hs'1.le) hreach j hj gl gr hgl hgr
      have hmono : heightLength (1 - t) (M8.eta ℓ j) ^ 2 ≤ heightLength (1 - s') (M8.eta ℓ j) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith only [h2, hs'1, hη0]) _)
          (height_mono (by linarith only [hs'1, hη0]) h2) 2
      have hc : 0 ≤ M8.ellIn M Θ ^ (-900 : ℝ) := Real.rpow_nonneg (by linarith only [hL1]) _
      exact ⟨hx.1.trans (mul_le_mul_of_nonneg_left hmono hc), hx.2.trans (mul_le_mul_of_nonneg_left hmono hc)⟩)
    (Kc := 2 * Cvol * Real.log (M8.ellIn M Θ) + 4)
    (by linarith only [QD.Lib.M8Shared.correctionsFrom_le (t := s₁) hL1 hCvol.le hℓC]) hkL h8C
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn3
      (by linarith only [Real.log_nonneg hL1, mul_nonneg hCvol.le (Real.log_nonneg hL1)]))
      (Real.exp_pos _).le) hfin0) hR6 hQ1 hQ hδh f hf tr)
  obtain ⟨hR, g₁, g, h1, h2, x, hx⟩ := hω
  refine ⟨?_, g₁, g, h1, h2, x, hx⟩
  by_cases hs : side = true
  · rw [ite_eq_left hs] at hR
    exact ⟨hR.1, fun _ => hR⟩
  · rw [ite_eq_right hs] at hR
    exact ⟨hR, fun h => absurd h hs⟩

end QD.M8Tail
