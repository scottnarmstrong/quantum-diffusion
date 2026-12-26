module

public import QD.Proofs.M8Distances.Step3SampleHor
public import QD.Proofs.M8Distances.Step3Near
public import QD.Proofs.M8Distances.Step3Budget
public import QD.Proofs.M8Distances.Step3Apply

/-!
# Lemma 13.8, Step 3, Step 3 (deterministic glue at one sample): the failure cases of `IntervalConcl`

`sample_cases`: for upper solutions `g'` of `H'` at `c₀` and `g` of `H` at `t` (`c₀ ≤ t ≤ s_b`, unique), with both data within
`μ ≤ R₀` of the reference at their own times (the last two clauses of `LiveAt`), if `IntervalConcl` fails at the horizon `s'`,
then with `s₁ = min(s', s_b)`:
* a block change exceeds `δ = ℓ_in^{-0.02}/(2K_corr)`; or `t ≤ s₁` and
* the rescaled increment of the conjugate continued pair (`cont_tail`, `l = true`) exceeds `β_Y`; or
* that of the repeated continued pair (`cont_tail`, `l = false`) exceeds `β_Y`; or
* the relative norm of the `C°` increment (`circ_tail`, `circLoc_tail`) exceeds `β_C`,
for `(1 + C)δ + β_Y + β_C ≤ T`, `β_Y ≤ T`, `C_f T = ℓ_in^{-0.014}/K_corr` (`dist_budget`, `mul_target_far`).

The comparison at `s'` is always reduced to `s₁` (`farOpp_of_near`, `farSame_of_near`, factor `C_f = max(1, C₁, C₂)`; for
`s' ≤ s_b` this is `s₁ = s'`), which also gives the two continuation factors as units at `s₁` (the hypotheses of
`distOpp_cases`). Ward pairs at the own times: `wardPair_conj` with `pairGap_eq` (`wardPair_own`).

Helpers: `near_radius`; `near_of_liveAt` (the near data from the last two clauses of `LiveAt`, `m(z̄) = conj m(z)`);
`circ_whole_of_fail` (the `C°` failure on an interval with `h̃_in > 2h_in` gives the operator-norm event of `circ_tail`);
`param_eq_mk` (`z_j = ⟨√(s_fin)E, η_j⟩`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

/-- One radius for two far reductions: `μ ≤ R₀` gives `μ ≤ R_i` and `C_i μ ≤ R_i`. -/
lemma near_radius {R₁ C₁ R₂ C₂ : ℝ} (hR₁ : 0 < R₁) (hC₁ : 0 < C₁) (hR₂ : 0 < R₂) (hC₂ : 0 < C₂) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : ℝ, μ ≤ R₀ → μ ≤ R₁ ∧ C₁ * μ ≤ R₁ ∧ μ ≤ R₂ ∧ C₂ * μ ≤ R₂ := by
  refine ⟨min (min R₁ (R₁ / C₁)) (min R₂ (R₂ / C₂)),
    lt_min (lt_min hR₁ (div_pos hR₁ hC₁)) (lt_min hR₂ (div_pos hR₂ hC₂)), fun μ hμ => ?_⟩
  have h1 : μ ≤ R₁ := hμ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : μ ≤ R₁ / C₁ := hμ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : μ ≤ R₂ := hμ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : μ ≤ R₂ / C₂ := hμ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨h1, ?_, h3, ?_⟩
  · rwa [le_div_iff₀ hC₁, mul_comm] at h2
  · rwa [le_div_iff₀ hC₂, mul_comm] at h4

/-- The Ward pair of the conjugate pair at its own time ( `wardPair_conj`). -/
lemma wardPair_own (hW : QD.WardPairClaim.Stmt) {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hg : IsUpperSolution H (walkMatrix c Λ) t z g) :
    WardPair (walkMatrix c Λ) (1 - t) (specGap z (conj z)) (traceGap g (fun x => conj (g x)))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) t z g) (shiftedResolvent H (walkMatrix c Λ) t z g)ᴴ) := by
  have h := wardPair_conj hW hc0 hc1 hΛ hc hdeg ht0 ht1 hM hH hg.2.1
  rwa [pairGap_eq hg.2.1.2] at h

/-- **The failure cases of `IntervalConcl` at one sample**. See the module docstring. -/
theorem sample_cases (hSums : QD.M1Sums.Stmt) (hCont : QD.Continuation.Stmt) (hW : QD.WardPairClaim.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C Cf R₀ : ℝ, 0 < C ∧ 1 ≤ Cf ∧ 0 < R₀ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (H' H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian → H.IsHermitian →
    ∀ (c₀ t sb s' : ℝ), 0 ≤ c₀ → c₀ ≤ t → t ≤ sb → sb ≤ 1 → s' ≤ 1 →
    ∀ g' g : Λ → ℂ, IsUpperSolution H' (walkMatrix c Λ) c₀ ⟨E, η⟩ g' →
      IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g →
      (∀ g₂, IsUpperSolution H' (walkMatrix c Λ) c₀ ⟨E, η⟩ g₂ → g₂ = g') →
      (∀ g₂, IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g₂ → g₂ = g) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G' := shiftedResolvent H' S c₀ z g'
    let G := shiftedResolvent H S t z g
    let s₁ := min s' sb
    ∀ μ : ℝ, μ ≤ R₀ →
    distFromWalk S 𝒬 c₀ z (conj z) (scStieltjes z) (scStieltjes (conj z)) g' (fun x => conj (g' x))
      (twoRes G' G'ᴴ) ≤ ENNReal.ofReal μ →
    distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
      (twoRes G Gᴴ) ≤ ENNReal.ofReal μ →
    distSame (1 - c₀) η (twoRes G' G') (walkKernel S c₀ (scStieltjes z) (scStieltjes z)) ≤ μ →
    distSame (1 - t) η (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) ≤ μ →
    ∀ ℓin Kc δ βY βC T h₀ : ℝ, δ = ℓin ^ (-0.02 : ℝ) / (2 * Kc) → 0 ≤ δ → 0 ≤ βY → 0 ≤ βC →
      (1 + C) * δ + βY + βC ≤ T → βY ≤ T → Cf * T = ℓin ^ (-0.014 : ℝ) / Kc → 0 < h₀ →
      h₀ ≤ heightLength (1 - s₁) η →
    ¬ IntervalConcl S 𝒬 ℓin Kc z c₀ t s' H' H →
    (∃ x y : Λ, δ < matOpNorm (block (G - G') x y)) ∨
      (t ≤ s₁ ∧
        (βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t) (twoRes G Gᴴ) -
            continuation S (s₁ - c₀) (twoRes G' G'ᴴ))) ∨
          βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t) (twoRes G G) -
            continuation S (s₁ - c₀) (twoRes G' G'))) ∨
          ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
            (Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S t s₁ G Gᴴ)) -
              Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S c₀ s₁ G' G'ᴴ))))) := by
  obtain ⟨C, hC, hD⟩ := distOpp_cases hSums hW hc0 hc1 ha hab hb
  obtain ⟨R₁, C₁, hR₁, hC₁, hFO⟩ := farOpp_of_near hCont hc0 hc1 ha hab hb
  obtain ⟨R₂, C₂, hR₂, hC₂, hFS⟩ := farSame_of_near hCont hc0 hc1 ha hab hb
  obtain ⟨R₀, hR₀, hR⟩ := near_radius hR₁ hC₁ hR₂ hC₂
  refine ⟨C, max 1 (max C₁ C₂), R₀, hC, le_max_left _ _, hR₀, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM H' H hH' hH c₀ t sb s' hc₀ hc₀t htb hsb1 hs'1 g' g hg' hg hu' hu
    S 𝒬 z Δ vs G' G s₁ μ hμ hn' hn hd' hd ℓin Kc δ βY βC T h₀ hδe hδ hβY hβC hT hYT hCfT hh₀ hh hnot
  obtain ⟨hμ1, hCμ1, hμ2, hCμ2⟩ := hR μ hμ
  have hCf0 : (0 : ℝ) < max 1 (max C₁ C₂) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC₁f : C₁ ≤ max 1 (max C₁ C₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂f : C₂ ≤ max 1 (max C₁ C₂) := (le_max_right _ _).trans (le_max_right _ _)
  rcases not_intervalConcl_cases hu' hu hnot with hblk | ⟨hts', hfail⟩
  · left
    rw [hδe]
    exact hblk
  have hts₁ : t ≤ s₁ := le_min hts' htb
  have hs₁' : s₁ ≤ s' := min_le_left _ _
  have hz : z.re ∈ Set.Icc a b := hE
  have ht0 : 0 ≤ t := hc₀.trans hc₀t
  have ht1 : t ≤ 1 := htb.trans hsb1
  have hc₀s : c₀ ≤ s₁ := hc₀t.trans hts₁
  have hW' := wardPair_own hW hc0 hc1 hΛ hc hdeg hM hH' hc₀ (hc₀t.trans ht1) hg'
  have hWt := wardPair_own hW hc0 hc1 hΛ hc hdeg hM hH ht0 ht1 hg
  obtain ⟨hU', hU, hfar⟩ := hFO Λ hΛ c hc hdeg 𝒢 z hz hη hη1 μ hμ1 hCμ1 c₀ t s₁ s' hc₀ hc₀s ht0 hts₁ hs₁' hs'1
    _ _ _ _ hW' hWt hn' hn
  obtain ⟨-, -, hfarS⟩ := hFS Λ hΛ c hc hdeg z hz hη hη1 μ hμ2 hCμ2 c₀ t s₁ s' hc₀ hc₀s ht0 hts₁ hs₁' hs'1
    _ _ hd' hd
  rcases hfail with hopp | hsame
  · have h1 : ENNReal.ofReal (max 1 (max C₁ C₂) * T) < ENNReal.ofReal (max 1 (max C₁ C₂)) *
        distOpp S 𝒬 (1 - s₁) Δ vs (traceGap g' (fun x => conj (g' x)))
          (continuation S (s₁ - c₀) (twoRes G' G'ᴴ)) (traceGap g (fun x => conj (g x)))
          (continuation S (s₁ - t) (twoRes G Gᴴ)) := by
      rw [hCfT]
      refine (hopp.trans_le hfar).trans_le ?_
      gcongr
    have h2 := ofReal_lt_div_of_lt_mul hCf0 h1
    rw [mul_div_cancel_left₀ _ hCf0.ne'] at h2
    rcases hD Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM H' H hH' hH c₀ t s₁ hc₀ hc₀s ht0 hts₁ (hs₁'.trans hs'1) g' g
      hg' hg hU' hU δ βY βC T h₀ hδ hβY hβC hT hh₀ hh h2 with h | h | h
    · obtain ⟨x, hx⟩ := h
      exact Or.inl ⟨x, x, hx⟩
    · exact Or.inr ⟨hts₁, Or.inl h⟩
    · exact Or.inr ⟨hts₁, Or.inr (Or.inr h)⟩
  · have hnn : 0 ≤ distSame (1 - s₁) z.im (continuation S (s₁ - c₀) (twoRes G' G'))
        (continuation S (s₁ - t) (twoRes G G)) :=
      mul_nonneg (by change 0 ≤ 1 - s₁ + η; linarith) (norm_nonneg _)
    have h1 : max 1 (max C₁ C₂) * T < max 1 (max C₁ C₂) * distSame (1 - s₁) z.im
        (continuation S (s₁ - c₀) (twoRes G' G')) (continuation S (s₁ - t) (twoRes G G)) := by
      rw [hCfT]
      exact (hsame.trans_le hfarS).trans_le (mul_le_mul_of_nonneg_right hC₂f hnn)
    have h2 := lt_of_mul_lt_mul_left h1 hCf0.le
    have hpos : 0 < 1 - s₁ + η := by linarith
    exact Or.inr ⟨hts₁, Or.inr (Or.inl ((hYT.trans_lt h2).trans_le (distSame_le_smul hpos hh₀ hh _ _)))⟩

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The near data of `sample_cases` from `LiveAt`** (its last two clauses, with `m(z̄) = conj m(z)`). -/
lemma near_of_liveAt {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {n : ℕ} {L R μ E η t : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : LiveAt S 𝒬 n L R μ E η t H g) :
    distFromWalk S 𝒬 t ⟨E, η⟩ (conj ⟨E, η⟩) (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩)) g (fun x => conj (g x))
        (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g)ᴴ) ≤ ENNReal.ofReal μ ∧
      distSame (1 - t) η (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g))
        (walkKernel S t (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩)) ≤ μ := by
  rw [QD.Lib.Semicircle.scStieltjes_conj]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- **The `C°` failure on an interval with `h̃_in > 2h_in`** (380): there `η > 3τ_in`, the relative norm at the horizon
`s₁ ≥ c₀` is at most `4/3` of the operator norm (`relNorm_energyForm_le`, `gap_ratio_le`), so a relative norm above `β_C ≥ 4β/3`
gives an operator norm above `β` (the event of `circ_tail`). -/
lemma circ_whole_of_fail {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {c₀ s₁ η β βC : ℝ}
    (hc₀s : c₀ ≤ s₁) (hs₁ : s₁ ≤ 1) (h3 : 3 * (1 - c₀) < η) (hβ : 4 / 3 * β ≤ βC) {Y : Matrix Λ Λ ℂ}
    (hfail : ENNReal.ofReal βC < relNorm (energyForm (walkMatrix c Λ) (1 - s₁) η) Y) : β < matOpNorm Y := by
  have hη : 0 < η := by linarith
  have hr := relNorm_energyForm_le hc hdeg hη (sub_nonneg.2 hs₁) Y
  have hq := gap_ratio_le (sub_nonneg.2 hs₁) (by linarith : 1 - s₁ ≤ 1 - c₀) h3
  by_contra hle
  rw [not_lt] at hle
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hle
  have hq0 : 0 ≤ (η + (1 - s₁)) / η := div_nonneg (by linarith) hη.le
  have h1 : (η + (1 - s₁)) / η * matOpNorm Y ≤ βC :=
    (mul_le_mul_of_nonneg_left hle hq0).trans ((mul_le_mul_of_nonneg_right hq hβ0).trans hβ)
  exact absurd (hfail.trans_le (hr.trans (ENNReal.ofReal_le_ofReal h1))) (lt_irrefl _)

end QD.M8Distances
