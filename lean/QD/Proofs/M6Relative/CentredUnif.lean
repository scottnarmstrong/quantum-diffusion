module

public import QD.Proofs.M6Relative.CentredArith
public import QD.Proofs.M6Relative.MatrixTime

/-!
# Lemma 10.7 for `C°_{τ'}`: the run at a horizon with the cells of the paper (proof of Lemma 10.7)

`circ_horizon` with `u = M^{0.48}`, cells of side `ℓ = ⌈h₀M^{0.002}⌉₊`, `D₁ = ⌈C_{p₁}h₀M^{0.001}(1 + log M)^{C₁}⌉₊` (at most
`ℓ` once `C_{p₁}(1 + log M)^{C₁} ≤ M^{0.001}`) and `D₂ = max(D₁, ⌈C_{p₂}M^{2b+2}(1 + log(n+M))^{C₂}⌉₊`, so that
`ℓ + 2D₂ ≤ K₂M^{E₂}` with `K₂ = 11 + 2C_{p₂}3^{C₂}`, `E₂ = 2b + 2 + C₂`). With `p₂ = 17 + 3b` and `p₁ ≥ 4 + 14E₂`,
`circ_runBound_le` makes the bound uniform: `circB·M^{-0.516}` at every horizon `s'` of an interval `[s₀, s₁]` and every
`0 < τ ≤ 1 - s₀`, off an event of probability `≤ 6n⁶e^{-M^{0.96}/2}` (`circ_horizon_unif`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

/-- `log(n + M) ≤ 2M` when `log(n + 1) ≤ M`. -/
lemma log_add_le {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : Real.log ((n : ℝ) + 1) ≤ M) : Real.log ((n : ℝ) + M) ≤ 2 * M := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by nlinarith
  have h2 : Real.log ((n : ℝ) + M) ≤ Real.log (((n : ℝ) + 1) * M) := Real.log_le_log (by linarith) h1
  rw [Real.log_mul (by linarith) (by linarith)] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < M by linarith)
  linarith

/-- The outer width: `ℓ + 2D₂ ≤ (11 + 2C_{p₂}3^{C₂})M^{2b+2+C₂}`. -/
lemma outer_width_le {n ℓ D₁ : ℕ} {M h₀ b Cp₂ C₂ : ℝ} (hM : 1 ≤ M) (hb : 0 ≤ b) (hCp : 0 ≤ Cp₂) (hC : 0 ≤ C₂)
    (hn : Real.log ((n : ℝ) + 1) ≤ M) (hh₀ : h₀ ≤ M ^ b) (hℓ : (ℓ : ℝ) ≤ 3 * h₀ * M ^ (0.002 : ℝ)) (hD₁ : D₁ ≤ ℓ) :
    (ℓ : ℝ) + 2 * (max D₁ ⌈Cp₂ * M ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊ : ℕ) ≤
      (11 + 2 * Cp₂ * 3 ^ C₂) * M ^ (2 * b + 2 + C₂) := by
  have hM0 : 0 < M := by linarith
  set X := Cp₂ * M ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ with hX
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + M) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ Cp₂ * 3 ^ C₂ * M ^ (2 * b + 2 + C₂) := by
    have h1 : (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ (3 * M) ^ C₂ :=
      Real.rpow_le_rpow (by linarith) (by linarith [log_add_le hM hn]) hC
    rw [Real.mul_rpow (by norm_num) hM0.le] at h1
    rw [Real.rpow_add hM0]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Cp₂ * M ^ (2 * b + 2) by positivity)
    rw [hX]
    linarith
  have hE : 1 ≤ M ^ (2 * b + 2 + C₂) := Real.one_le_rpow hM (by linarith)
  have hℓE : (ℓ : ℝ) ≤ 3 * M ^ (2 * b + 2 + C₂) := by
    have h1 : h₀ * M ^ (0.002 : ℝ) ≤ M ^ b * M ^ (0.002 : ℝ) := by
      have := Real.rpow_nonneg hM0.le (0.002 : ℝ)
      exact mul_le_mul_of_nonneg_right hh₀ this
    rw [← Real.rpow_add hM0] at h1
    have h2 : M ^ (b + 0.002) ≤ M ^ (2 * b + 2 + C₂) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    linarith
  have hD : ((max D₁ ⌈X⌉₊ : ℕ) : ℝ) ≤ ℓ + X + 1 := by
    rw [Nat.cast_max]
    refine max_le (by have : (D₁ : ℝ) ≤ ℓ := by exact_mod_cast hD₁
                      linarith) ?_
    have := Nat.ceil_lt_add_one hX0
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  nlinarith

/-- The inner width is at most the side: `D₁ ≤ ℓ` once `C_{p₁}(1 + log M)^{C₁} ≤ M^{0.001}`. -/
lemma inner_width_le {M h₀ Cp₁ C₁ : ℝ} (hM : 1 ≤ M) (hh : 0 ≤ h₀)
    (hT : Cp₁ * (1 + Real.log M) ^ C₁ ≤ M ^ (0.001 : ℝ)) :
    ⌈Cp₁ * (h₀ * M ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁⌉₊ ≤ ⌈h₀ * M ^ (0.002 : ℝ)⌉₊ := by
  refine Nat.ceil_mono ?_
  have hM0 : 0 < M := by linarith
  have e : M ^ (0.002 : ℝ) = M ^ (0.001 : ℝ) * M ^ (0.001 : ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  rw [e]
  have := mul_le_mul_of_nonneg_left hT (show 0 ≤ h₀ * M ^ (0.001 : ℝ) by positivity)
  linarith

/-- The number of cells is at most the number of sites. -/
lemma card_cell_le (Λ : Finset (Fin 3 → ℤ)) (ℓ : ℕ) : Fintype.card (Cell Λ ℓ) ≤ Fintype.card Λ := by
  rw [Fintype.card_coe, Fintype.card_coe]
  exact Finset.card_image_le

/-- The height length is antitone in the remaining time: `τ ≤ 1 - s₀` gives `h(1 - s₀) ≤ h(τ)`. -/
lemma heightLength_le_of_le {τ x η : ℝ} (hτ : 0 < τ + η) (h : τ ≤ x) : heightLength x η ≤ heightLength τ η :=
  Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num)

/-- The exceptional probability of one run: `3|cells|·2|Λ|e^{-u²/2} ≤ 6n⁶e^{-M^{0.96}/2}` for `u = M^{0.48}`. -/
lemma run_prob_le {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (ℓ M : ℕ) :
    3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) ≤
      6 * (n : ℝ) ^ 6 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2) := by
  have hu : ((M : ℝ) ^ (0.48 : ℝ)) ^ 2 = (M : ℝ) ^ (0.96 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  rw [hu]
  have hc : (Fintype.card (Cell Λ ℓ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have := card_cell_le Λ ℓ
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ] at this
    exact_mod_cast this
  have hΛc : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; push_cast; ring
  rw [hΛc]
  have he := (Real.exp_pos (-((M : ℝ) ^ (0.96 : ℝ)) / 2)).le
  have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * (n : ℝ) ^ 3 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2) by positivity)
  calc 3 * ((Fintype.card (Cell Λ ℓ) : ℝ) * (2 * (n : ℝ) ^ 3) * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2))
      = 3 * ((Fintype.card (Cell Λ ℓ) : ℝ) * (2 * (n : ℝ) ^ 3 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2))) := by ring
    _ ≤ 3 * ((n : ℝ) ^ 3 * (2 * (n : ℝ) ^ 3 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2))) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

/-- **The run at a horizon, uniform**: `circB·M^{-0.516}` at every horizon `s'` of `[s₀, s₁]` and `0 < τ ≤ 1 - s₀`. -/
theorem circ_horizon_unif (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hE7 : QD.M7aExpConjClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ Cr cF : ℝ, 0 < Cr ∧ 0 < cF ∧ ∀ {b C p₁ q₁ Cp₁ C₁ q₂ Cp₂ C₂ : ℝ},
    CircLoc cstar a b' (2 * b + 1) (8 + C) p₁ q₁ Cp₁ C₁ →
    CircLoc cstar a b' (2 * b + 1) (8 + C) (17 + 3 * b) q₂ Cp₂ C₂ → 0 ≤ Cp₂ → 0 ≤ C₂ →
    4 + 14 * (2 * b + 2 + C₂) ≤ p₁ →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ} {z : ℂ}, z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
    ∀ {T ε c₀ C₀ K CH Cpos Cpr q : ℝ}, T ≤ 1 → (z.im = 0 → T < 1) → 0 < 1 - T + z.im → 0 < c₀ →
    ∀ {F : Set (Unknowns Λ M)},
    F ⊆ circCond (walkMatrix cd Λ) z.im (mscOf z) T ε K (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
      locCond (walkMatrix cd Λ) T CH Cpos Cpr q (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) ∩
      normCond T C (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ.rightCont W →
    ∀ {gp : ℝ≥0 → Ω → Λ → ℂ} {Live : ℝ≥0 → Ω → Prop}
      (pd : PathData P ℱ W gp Live (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) F),
    ∀ {cm : ℝ}, 0 < cm → cm ≤ (mscOf z).im →
    0 ≤ ε → ε ≤ 1 / 256 → ε ≤ (mscOf z).im → 1 ≤ K →
    0 < b → 0 < Cpr → 40 ≤ q → 2000 * (q₁ + 4 * b + 2) ≤ q → 0 ≤ q₂ → 0 ≤ CH → 0 ≤ Cpos →
    2 ≤ (M : ℝ) → 20 + 4 * C + 1 ≤ (M : ℝ) → 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ M → 2 ≤ (M : ℝ) ^ (0.001 : ℝ) → Cp₁ * (1 + Real.log M) ^ C₁ ≤ (M : ℝ) ^ (0.001 : ℝ) →
    ∀ {s₀ s₁ : ℝ≥0}, s₀ ≤ s₁ → (s₁ : ℝ) ≤ T → ((s₁ : ℝ) - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 →
    heightLength (1 - s₀) z.im ≤ (M : ℝ) ^ b →
    ∀ s' : ℝ≥0, s₀ ≤ s' → (s' : ℝ) ≤ s₁ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - s₀ →
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (6 * (n : ℝ) ^ 6 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ pd.σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ z.im)
          (circData cd Λ (M6.singletonGrid Λ) z t (hermitianBM (walkMatrix cd Λ) W t ω) (pd.gs t ω) s' -
            circData cd Λ (M6.singletonGrid Λ) z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (pd.gs s₀ ω) s') ≤
        ENNReal.ofReal (circB Cr cm K (11 + 2 * Cp₂ * 3 ^ C₂) * (M : ℝ) ^ (-0.516 : ℝ)) := by
  obtain ⟨Cr, cF, hCr, hcF, hH⟩ := circ_horizon hEnt hFl hMax hIto hCont hFormula hEx hCanc hE7 hcs hcs' ha hab hb'
  refine ⟨Cr, cF, hCr, hcF, fun {b C p₁ q₁ Cp₁ C₁ q₂ Cp₂ C₂} h₁ h₂ hCp₂ hC₂ hp₁ {n Λ} hΛ hn {cd} hcd hdeg {M z} hz hη0
    hη1 {T ε c₀ C₀ K CH Cpos Cpr q} hT1 hTη hTb hc₀ {F} hF {Ω mΩ P ℱ W} hW {gp Live} pd {cm} hcm hcmz hε0 hε hεc hK hb
    hCpr hq40 hq hq₂ hCH hCpos hM2 hMC hMn hMf hnM hM001 hT3 {s₀ s₁} hs01 hs₁T hlen hh₀b s' hs0' hs'1 τ hτ hτs => ?_⟩
  have hM : (1 : ℝ) ≤ M := by linarith
  have hss : (s₀ : ℝ) ≤ s' := NNReal.coe_le_coe.2 hs0'
  have hs01' : (s₀ : ℝ) ≤ s₁ := NNReal.coe_le_coe.2 hs01
  have hs'T : (s' : ℝ) ≤ T := hs'1.trans hs₁T
  have hpos₀ : 0 < 1 - (s₀ : ℝ) + z.im := by linarith
  have hδ : ((s' : ℝ) - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hpos₀).le).trans hlen
  set h₀ := heightLength (1 - (s₀ : ℝ)) z.im with hh₀def
  have hh₀2 : h₀ ^ 2 = (1 - s₀ + z.im)⁻¹ := QD.Lib.HeightLength.heightLength_sq hpos₀
  have hh₀0 : 0 ≤ h₀ := Real.rpow_nonneg hpos₀.le _
  have hh₀ : 1 / 2 ≤ h₀ := by
    have h2 : 1 - (s₀ : ℝ) + z.im ≤ 2 := by linarith [s₀.coe_nonneg]
    have h3 : (1 / 2 : ℝ) ≤ h₀ ^ 2 := by
      rw [hh₀2, ← one_div, div_le_div_iff₀ (by norm_num) hpos₀]
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hh₀0 two_ne_zero).1 (by linarith)
  obtain ⟨hℓ0, hh₀ℓ, hℓ⟩ := cellSide_facts hh₀ hM
  have hD₁ := inner_width_le (Cp₁ := Cp₁) (C₁ := C₁) hM hh₀0 hT3
  have hY := outer_width_le (n := n) hM hb.le hCp₂ hC₂ hnM hh₀b hℓ hD₁
  have hw₁ : 1 ≤ h₀ * (M : ℝ) ^ (0.001 : ℝ) := by
    have := mul_le_mul hh₀ hM001 (by norm_num) hh₀0
    linarith
  have hτh : h₀ ≤ heightLength τ z.im := heightLength_le_of_le (by linarith) hτs
  have hL₂ : Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤
      ((max ⌈Cp₁ * (h₀ * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁⌉₊
        ⌈Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  obtain ⟨E, hPE, hE⟩ := hH h₁ h₂ hΛ hn hcd hdeg hz hη0 hη1 hT1 hTη hTb hc₀ hF hW pd hs0' hs'T hδ hτ (by linarith [s₀.coe_nonneg]) hτh
    hε0 hε hεc hK hh₀b hb hCpr hq40 hq hq₂ hCH hCpos hM2 hMC hMn hMf hnM hw₁ hℓ0 (le_max_left _ _) hh₀ℓ
    (Nat.le_ceil _) hL₂ (u := (M : ℝ) ^ (0.48 : ℝ)) (by positivity)
  refine ⟨E, hPE.trans (ENNReal.ofReal_le_ofReal (run_prob_le hΛ _ M)), ?_⟩
  filter_upwards [hE] with ω hω hnot t h1 h2 h3
  refine (hω hnot t h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn3 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + M) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 3
  have hcΛ : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; push_cast; ring
  have hcβ : (Fintype.card (Cell Λ ⌈h₀ * (M : ℝ) ^ (0.002 : ℝ)⌉₊) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have := card_cell_le Λ ⌈h₀ * (M : ℝ) ^ (0.002 : ℝ)⌉₊
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ] at this
    exact_mod_cast this
  have ht1 : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
  have ht2 : (t : ℝ) ≤ s' := NNReal.coe_le_coe.2 h2
  exact circ_runBound_le hCr.le hM hcm hcmz (by linarith) hb.le hh₀ hh₀b hℓ0 hℓ hD₁ hY hp₁ le_rfl
    (by linarith [s₀.coe_nonneg]) (by linarith [s₀.coe_nonneg]) (by rw [hh₀2]; linarith) (by linarith) (by linarith)
    (Nat.cast_nonneg _) (hcβ.trans hn3) (Nat.cast_nonneg _) (hcΛ ▸ hn3)

end QD.M6Relative
