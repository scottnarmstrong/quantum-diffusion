module

public import QD.Statements.M9.M9CountstepClaim
public import QD.Statements.M9.M9Cells
public import QD.Statements.M9.M9Transport
public import QD.Statements.M8.Count
public import QD.Proofs.M9CountstepClaim.Level
public import QD.Lib.LengthLarge

/-!
# Proof of `QD.M9CountstepClaim.Stmt` (`M9CountstepClaim`, proof of Proposition 14.1)

`G⁰ = s_J^{-1/2} (s_J^{-1/2} H^Λ_{s_J} - z_*/√s_J)⁻¹`, and `s_J^{-1/2} H^Λ_{s_J}` has the law of `H^Λ_1` (§14.3).

* First case `M ≤ Θ^{10^{-25}}`: the `k_* + 1` prescribed sites `x₀ + tσ e₂` lie in the corner cube of a cube
  `Λ'` of side `k⌊Θ^{1.05}/k⌋` inside `Λ`; Lemma 14.5 gives the local estimate on its cells (`Θ^{-11}`-level threshold),
  Lemma 14.8 on `Λ'` gives the start, and Proposition 13.3 at time one (`η = Im z_*/√s_J ≥ J^{-10} = e^{-10Θ/C_cnt}`,
  `Θ = C_cnt log J`) gives `k_* M` eigenvalues of `V^* Im G V` at least `e^{-ν_*Θ/C_cnt} = J^{-ν_*}`, except with probability
  `J^{-D₁-1} + C(1 + log Θ) e^{-2Θ} ≤ J^{-D₁}`. Clause (1) in this case is clause (2) at one direction.
* Second case: on the event of Lemma 14.8 at `x₀`, `QD.M9CountstepClaim.large_core` gives `N_*` sites of
  the observation cube (within the radius since `3c_box C_cnt < c_rad`) with `k_* M` eigenvalues `≥ c_tr/(32 ℓ_in) ≥ J^{-ν_*}`.

The factor `s_J^{-1/2} ≥ 1` only raises the eigenvalues.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal

namespace QD.M9CountstepClaim

theorem proof (hcells : QD.M9Cells.Stmt) (htrans : QD.M9Transport.Stmt) (hcount : QD.Count.Stmt) : Stmt := by
  intro a b ha hab hb cstar hc0 hc1
  obtain ⟨CprC, CbulkC, hC1⟩ := hcells a b ha hab hb cstar hc0 hc1
  obtain ⟨CprT, CbulkT, hT1⟩ := htrans a b ha hab hb cstar hc0 hc1
  refine ⟨max CprC CprT, max (max CbulkC CbulkT) 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCb0 : 0 ≤ Cbulk := le_trans (le_max_right _ _) hCbulk
  obtain ⟨νC, γC, hνC, hγC, CempC, qC, mC, hC2⟩ :=
    hC1 Cpr Cbulk (le_trans (le_max_left _ _) hCpr) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCbulk)
  obtain ⟨νT, γT, hνT, hγT, CempT, qT, mT, hT2⟩ :=
    hT1 Cpr Cbulk (le_trans (le_max_right _ _) hCpr) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCbulk)
  refine ⟨min νC νT, min γC γT, lt_min hνC hνT, lt_min hγC hγT, fun x y w => max (CempC x y w) (CempT x y w),
    fun C => max (qC C) (qT C), fun q => max (mC q) (mT q), ?_⟩
  intro p hp hqs hm hq0 hqm hν hγ Cemp hCemp hqS hqm' hm0
  obtain ⟨ctr, Ctr, Cdiag, Cp, hctr, hT3⟩ := hT2 p hp hqs hm hq0 hqm (hν.trans (min_le_right _ _))
    (hγ.trans (min_le_right _ _)) Cemp ((le_max_right _ _).trans hCemp) ((le_max_right _ _).trans hqS) hqm'
    ((le_max_right _ _).trans hm0)
  have hC3 := hC2 p hp hqs hm hq0 hqm (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hqS) hqm' ((le_max_left _ _).trans hm0)
  -- the energy window of Proposition 13.3
  set A := max |a| |b| with hAdef
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg a) (le_max_left _ _)
  have hAx : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set δ := (1 - A / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set b' := 1 + A / 2 + δ with hb'
  have hb'2 : b' < 2 := by rw [hb', hδ]; linarith
  obtain ⟨cdens₀, hcd0, hK1⟩ := hcount cstar hc0 hc1 (-b') b' (by linarith) (by linarith) hb'2 (ctr / 2) (max Ctr 1)
    (by positivity) (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨fun k => max (k + 1) (max 2 ⌈16 * k * (Cdiag ^ 2 + 1) / (ctr / 2) ^ 2⌉₊), fun CG => ?_⟩
  obtain ⟨D₀C, hC4⟩ := hC3 CG
  obtain ⟨D₀T, hT4⟩ := hT3 CG
  refine ⟨max D₀C D₀T, fun D₀ hD₀ Ca Ce cp hcp hNS => ?_⟩
  obtain ⟨hk1, hνs, hcRad, hD1, hCcnt, hcbox, hrad3⟩ := hcp
  have hCc0 : 0 < cp.Ccnt := by linarith
  obtain ⟨cloc, hcloc, M₀C, hC6⟩ := hC4 D₀ ((le_max_left _ _).trans hD₀) Ca Ce cp.Ccnt hCc0 cdens₀ hcd0
  obtain ⟨M₀T, hT6⟩ := hT4 D₀ ((le_max_right _ _).trans hD₀) Ca Ce cp.Ccnt cp.cBox hCc0 hcbox (ctr / 200)
    (by positivity)
  obtain ⟨M₀K, Θ₀K, hK⟩ := hK1 cdens₀ hcd0 le_rfl cloc hcloc (10 / cp.Ccnt) (by positivity) cp.kStar hk1
    (cp.νStar / cp.Ccnt) ((cp.D₁ + 1) / cp.Ccnt) (by positivity) (by positivity) (100 * (cp.kStar + 2) ^ 2 + 1)
    (by omega)
  set k := cp.kStar with hkdef
  set N := max (k + 1) (max 2 ⌈16 * k * (Cdiag ^ 2 + 1) / (ctr / 2) ^ 2⌉₊) with hNdef
  have hNS' : N ≤ cp.NStar := hNS
  -- `B > 1`
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBB, -⟩ := hp
  have hB2 : 2 ≤ p.B := by
    have h1 : 1000 * p.b₃ ≤ max (300 * 10 ^ 9 * p.b₁ * p.b₃) (max (1000 * p.b₃) (max (1000 * p.b₅)
        (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ))) := le_max_of_le_right (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ 1000 * p.b₃ := by norm_num at hb3; linarith
    linarith
  have hB1 : 1 ≤ p.B := by linarith
  -- the conditions for large `J` and for large `M`
  have hJev : ∀ᶠ J : ℝ in atTop, (2 ≤ J ∧ max 4 Θ₀K ≤ countTheta cp.Ccnt J) ∧
      ((k : ℝ) + 1) * (1 + Real.log (countTheta cp.Ccnt J)) ≤ cp.cRad * Real.log J ∧
      2 * countTheta cp.Ccnt J ^ (1.05 : ℝ) + 2 * |cp.cBox| * countTheta cp.Ccnt J + 2 * k + 2 ≤ J ^ (80 : ℝ) ∧
      (4 * J ^ (-2 : ℝ) ≤ countTheta cp.Ccnt J ^ (-2 : ℝ) ∧ J ^ (-2 : ℝ) ≤ 3 / 4) ∧
      1 + A / 2 + δ / 4 + J ^ (-2 : ℝ) ≤ b' * (1 - J ^ (-2 : ℝ)) ∧
      Real.exp (-((cp.D₁ + 1) / cp.Ccnt * countTheta cp.Ccnt J)) +
        |Cp| * (1 + Real.log (countTheta cp.Ccnt J)) * Real.exp (-2 * countTheta cp.Ccnt J) ≤ J ^ (-cp.D₁) := by
    filter_upwards [eventually_ge_atTop 2, ev_theta_ge hCc0 (max 4 Θ₀K), ev_radius hCc0 hcRad k,
      ev_fit (cbox := cp.cBox) hCc0 k, ev_eta hCc0, ev_energy (c := 1 + A / 2 + δ / 4) (b' := b') (by linarith),
      ev_final (Cp := |Cp|) hD1 hCcnt] with J h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩
  have hMev : ∀ᶠ M : ℕ in atTop,
      Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ min (1 / 2) (δ / (8 * (Cbulk + 1))) ∧
      (∀ Θ : ℝ, cp.Ccnt * (M : ℝ) ^ Numbers.lengthExp ≤ Θ →
        (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) *
          (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ) * 100) +
          (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1) ≤
        cp.cBox * Θ / Real.log (Real.exp 1 * M) - 1) ∧
      (∀ J : ℝ, Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J →
        J ^ (-cp.νStar) ≤ ctr / 32 / (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ))) := by
    filter_upwards [ev_bulk (ε := min (1 / 2) (δ / (8 * (Cbulk + 1)))) (by positivity),
      ev_nobs hcbox hCc0 (32 * (N : ℝ) ^ 2 * (max Ctr 1) ^ 2 / (ctr / 2) ^ 4 + 4 * max Ctr 1 * (N + 2) / (ctr / 2) ^ 2 + 1)
        (e := (10 : ℝ) ^ (-9 : ℤ) * 100) (by positivity) (by norm_num),
      ev_threshold (e' := (10 : ℝ) ^ (-9 : ℤ)) hνs hctr (by norm_num)] with M h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hJev).and hMev)
  refine ⟨max M₁ (max M₀C (max M₀T (max ⌈M₀K⌉₊ 1))), ?_⟩
  intro M hM j hj c hc hdeg Ω mΩ P ℱ W hW hIH Λ n hΛ J hn1 hn2 x₀ hx₀ E hE H CountAt
  obtain ⟨hMM₁, hMC, hMT, hMK, hM1⟩ : M₁ ≤ M ∧ M₀C ≤ M ∧ M₀T ≤ M ∧ ⌈M₀K⌉₊ ≤ M ∧ 1 ≤ M := by
    simp only [max_le_iff] at hM
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  obtain ⟨⟨hJ2, hΘ4⟩, hradJ, hfit, ⟨heta, hJ34⟩, hen, hfin⟩ := (hM₁ M hMM₁).1 j
  obtain ⟨hbulk, hnobsM, hthrM⟩ := (hM₁ M hMM₁).2
  obtain ⟨a0, hΛeq⟩ := hΛ
  have hMKr : M₀K ≤ (M : ℝ) := (Nat.le_ceil M₀K).trans (by exact_mod_cast hMK)
  have hN2 : 2 ≤ N := le_max_of_le_right (le_max_left _ _)
  have hNk : 16 * (k : ℝ) * (Cdiag ^ 2 + 1) ≤ N * (ctr / 2) ^ 2 := by
    have h0 : ⌈16 * k * (Cdiag ^ 2 + 1) / (ctr / 2) ^ 2⌉₊ ≤ N := le_max_of_le_right (le_max_right _ _)
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le.2 h0 : (⌈16 * k * (Cdiag ^ 2 + 1) / (ctr / 2) ^ 2⌉₊ : ℝ) ≤ N)
    rwa [div_le_iff₀ (by positivity)] at h1
  have hcR : cp.cBox * cp.Ccnt ≤ cp.cRad := by
    have : 0 < cp.cBox * cp.Ccnt := mul_pos hcbox hCc0
    linarith
  exact level_bound (J := J) (E := E) (Θ := countTheta cp.Ccnt J) hW hΛeq c (fun x j => le_trans hc0.le (hc x j)) hdeg
    rfl hCc0 hcbox hcR hctr hk1 hM1 rfl hB2 hCb0 hab hAx hE hx₀ hn1 hN2 (le_max_left _ _) hNk hNS' hJ2
    (le_trans (le_max_left _ _) hΘ4) hradJ hfit heta hJ34 hen hfin hbulk hnobsM hthrM
    (fun hM0 c₀ ε hε hsub m₁ m₂ hm₁ hm₂ hadj => (hC6 M hMC c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n ⟨a0, hΛeq⟩ hn1 hn2
      E hE hM0 c₀ ε hε hsub m₁ m₂ hm₁ hm₂ hadj).1)
    (fun η hη E' hE' corner ε hε hsub hcl 𝒜 hpres => hK M hMKr (countTheta cp.Ccnt J)
      (le_trans (le_max_right _ _) hΘ4) η hη E' hE' n Λ ⟨a0, hΛeq⟩ corner ε hε hsub c hc hdeg Ω mΩ P ℱ W hW hcl 𝒜 hpres)
    (fun x σ' hx hσ' hQ => hT6 M hMT c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n ⟨a0, hΛeq⟩ hn1 hn2 E hE x σ' hx hσ' hQ)

end QD.M9CountstepClaim
