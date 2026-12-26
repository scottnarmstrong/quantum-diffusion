module

public import QD.Proofs.M8Distances.Step3SampleCases
public import QD.Proofs.M8Distances.Step3Stop

/-!
# Lemma 13.8, Step 3, Step 3 (glue at one sample of the stop): the failure of `IntervalConcl` in the stopped process

`stop_sample_fail`: at one sample, for the stopped input `H'` (`Hs`), the branch process `g` (`gs`) and the stop `σ` (`σω`) of
`exists_stretchStop`/`stop_live` on `[s_a, s_b]`, if the input agrees with the comparison path `Hc` on `[s_a, s_b)` (the output
of `le_stop_of_reachedLeft`), `s_a < t < s_b`, `t ≤ σ`, and on `[s_a, σ]` the branch is the upper solution with `LiveAt` at
`ε₂ = μ ≤ R₀`, then a failure of `IntervalConcl` at `(s_a, t, s')` is one of the four failures of `sample_cases` for the stopped
resolvents `G_u = G_u(H'_u, g_u)` at the times `t₁ = s_a`, `t₂ = t`, i.e. a sample of the events of `increments_of_live` (block
clause), `cont_tail` (`l = true` and `l = false`, horizon `s₁ = min(s', s_b)`) and `circ_tail`/`circLoc_tail` (horizon `s₁`).
Uniqueness of the upper solutions: `branch_unique` (`QD.Stability.Stmt`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.M8Distances

/-- **The failure of `IntervalConcl` in the stopped process at one sample**. See the module docstring. -/
theorem stop_sample_fail (hstab : QD.Stability.Stmt) (hSums : QD.M1Sums.Stmt) (hCont : QD.Continuation.Stmt)
    (hW : QD.WardPairClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) :
    ∃ C Cf R₀ : ℝ, 0 < C ∧ 1 ≤ Cf ∧ 0 < R₀ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (n : ℕ) (L R μ : ℝ), μ ≤ R₀ →
    ∀ (Hc : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (gs : ℝ≥0 → Λ → ℂ) (sa sb σω t : ℝ≥0) (s' : ℝ),
      (sb : ℝ) ≤ 1 → s' ≤ 1 → sa < t → t < sb → t ≤ σω → (∀ u, (Hs u).IsHermitian) →
      (∀ u : ℝ≥0, sa ≤ u → u < sb → Hs u = Hc u) →
      (∀ u : ℝ≥0, sa ≤ u → u ≤ σω → IsUpperSolution (Hs u) (walkMatrix c Λ) u ⟨E, η⟩ (gs u) ∧
        LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L R μ E η u (Hs u) (gs u)) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => shiftedResolvent (Hs u) S u z (gs u)
    let s₁ := min s' sb
    ∀ ℓin Kc δ βY βC T h₀ : ℝ, δ = ℓin ^ (-0.02 : ℝ) / (2 * Kc) → 0 ≤ δ → 0 ≤ βY → 0 ≤ βC →
      (1 + C) * δ + βY + βC ≤ T → βY ≤ T → Cf * T = ℓin ^ (-0.014 : ℝ) / Kc → 0 < h₀ →
      h₀ ≤ heightLength (1 - s₁) η →
    ¬ IntervalConcl S 𝒬 ℓin Kc z sa t s' (Hc sa) (Hc t) →
    (∃ x y : Λ, δ < matOpNorm (block (G t - G sa) x y)) ∨
      ((t : ℝ) ≤ s₁ ∧
        (βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t) (twoRes (G t) (G t)ᴴ) -
            continuation S (s₁ - sa) (twoRes (G sa) (G sa)ᴴ))) ∨
          βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t) (twoRes (G t) (G t)) -
            continuation S (s₁ - sa) (twoRes (G sa) (G sa)))) ∨
          ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
            (Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S t s₁ (G t) (G t)ᴴ)) -
              Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S sa s₁ (G sa) (G sa)ᴴ))))) := by
  obtain ⟨C, Cf, R₀, hC, hCf, hR₀, hmain⟩ := sample_cases hSums hCont hW hc0 hc1 ha hab hb
  refine ⟨C, Cf, R₀, hC, hCf, hR₀, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM n L R μ hμ Hc Hs gs sa sb σω t s' hsb1 hs'1 hsat htb htσ hHerm hag hlive
    S 𝒬 z Δ vs G s₁ ℓin Kc δ βY βC T h₀ hδe hδ hβY hβC hT hYT hCfT hh₀ hh hnot
  have hsab : sa < sb := hsat.trans htb
  rw [← hag sa le_rfl hsab, ← hag t hsat.le htb] at hnot
  have hsat' : (sa : ℝ) ≤ t := NNReal.coe_le_coe.2 hsat.le
  have htb' : (t : ℝ) ≤ sb := NNReal.coe_le_coe.2 htb.le
  have hsaσ : sa ≤ σω := hsat.le.trans htσ
  obtain ⟨hup₀, hl₀⟩ := hlive sa le_rfl hsaσ
  obtain ⟨hup₁, hl₁⟩ := hlive t hsat.le htσ
  have huniq : ∀ u : ℝ≥0, (u : ℝ) ≤ 1 → ∀ g₂, IsUpperSolution (Hs u) S u z g₂ → ∀ g₃,
      IsUpperSolution (Hs u) S u z g₃ → g₂ = g₃ := fun u hu1 g₂ h₂ g₃ h₃ =>
    QD.Lib.BranchRegularity.branch_unique hstab hc0 hc1 hΛ hc hdeg hM (hHerm u) u.2 hu1 (Or.inl h₂) (Or.inl h₃)
  obtain ⟨hn₀, hd₀⟩ := near_of_liveAt hl₀
  obtain ⟨hn₁, hd₁⟩ := near_of_liveAt hl₁
  exact hmain Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM (Hs sa) (Hs t) (hHerm sa) (hHerm t) sa t sb s' sa.2 hsat' htb'
    hsb1 hs'1 (gs sa) (gs t) hup₀ hup₁ (fun g₂ h => huniq sa (hsat'.trans (htb'.trans hsb1)) g₂ h _ hup₀)
    (fun g₂ h => huniq t (htb'.trans hsb1) g₂ h _ hup₁) μ hμ hn₀ hn₁ hd₀ hd₁ ℓin Kc δ βY βC T h₀ hδe hδ hβY hβC
    hT hYT hCfT hh₀ hh hnot

/-- **The event inside the null set and the failure sets of the stopped process**. For processes `H'`, `g` and a stop
`σ` with, off `N`, `t ≤ σ` and the input equal to the comparison path `Hc` on `[s_a, s_b)` at every reached left side
`t ∈ (s_a, s_b)` (`le_stop_of_reachedLeft`) and, on `[s_a, σ]`, the upper solution with `LiveAt` (`stop_live`): the samples with a
reached left side `t ∈ (s_a, s_b)` failing `IntervalConcl` lie in `N`, a block failure set, the two continued-pair failure sets
or the `C°` failure set, at the horizon `s₁ = min(s', s_b)` (in the forms of `increments_of_live`, `cont_tail`,
`circLoc_tail`). -/
theorem event_subset_fail (hstab : QD.Stability.Stmt) (hSums : QD.M1Sums.Stmt) (hCont : QD.Continuation.Stmt)
    (hW : QD.WardPairClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) :
    ∃ C Cf R₀ : ℝ, 0 < C ∧ 1 ≤ Cf ∧ 0 < R₀ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (n : ℕ) (L R μ : ℝ), μ ≤ R₀ →
    ∀ {Ω : Type} (Hc : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (g : ℝ≥0 → Ω → Λ → ℂ) (σ : Ω → ℝ≥0) (N : Set Ω) (RL : Ω → ℝ → Prop) (sa sb s₁ : ℝ≥0) (s' : ℝ),
      (sb : ℝ) ≤ 1 → s' ≤ 1 → (s₁ : ℝ) = min s' sb → (∀ t ω, (H' t ω).IsHermitian) →
      (∀ ω, ω ∉ N → ∀ t : ℝ, (sa : ℝ) < t → t < sb → RL ω t →
        t ≤ σ ω ∧ ∀ u : ℝ≥0, sa ≤ u → u < sb → H' u ω = Hc ω u) →
      (∀ t ω, sa ≤ t → t ≤ σ ω → IsUpperSolution (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω) ∧
        LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L R μ E η t (H' t ω) (g t ω)) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω => shiftedResolvent (H' u ω) S u z (g u ω)
    ∀ ℓin Kc δ βY βC T h₀ : ℝ, δ = ℓin ^ (-0.02 : ℝ) / (2 * Kc) → 0 ≤ δ → 0 ≤ βY → 0 ≤ βC →
      (1 + C) * δ + βY + βC ≤ T → βY ≤ T → Cf * T = ℓin ^ (-0.014 : ℝ) / Kc → 0 < h₀ →
      h₀ ≤ heightLength (1 - s₁) η → ∀ z' : ℂ, z' = z →
    {ω | ∃ t : ℝ, (sa : ℝ) < t ∧ t < sb ∧ RL ω t ∧ ¬ IntervalConcl S 𝒬 ℓin Kc z' sa t s' (Hc ω sa) (Hc ω t)} ⊆
      N ∪ ((⋃ x : Λ, ⋃ y : Λ, {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) sb ∧
          δ < matOpNorm (block (G t₂ ω - G t₁ ω) x y)}) ∪
        ({ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
          βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)ᴴ) -
            continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω)ᴴ)))} ∪
        ({ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
          βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)) -
            continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω))))} ∪
        {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ min (σ ω) s₁ ∧ ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
          (Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S t s₁ (G t ω) (G t ω)ᴴ)) -
            Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S sa s₁ (G sa ω) (G sa ω)ᴴ)))}))) := by
  obtain ⟨C, Cf, R₀, hC, hCf, hR₀, hmain⟩ := stop_sample_fail hstab hSums hCont hW hc0 hc1 ha hab hb
  refine ⟨C, Cf, R₀, hC, hCf, hR₀, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM n L R μ hμ Ω Hc H' g σ N RL sa sb s₁ s' hsb1 hs'1 hs₁ hHerm hle hlive
    S 𝒬 z Δ vs G ℓin Kc δ βY βC T h₀ hδe hδ hβY hβC hT hYT hCfT hh₀ hh z' hz' ω hω
  obtain ⟨t, hsat, htb, hRL, hnot⟩ := hω
  by_cases hN : ω ∈ N
  · exact Or.inl hN
  refine Or.inr ?_
  obtain ⟨htσ, hag⟩ := hle ω hN t hsat htb hRL
  obtain ⟨tn, rfl⟩ : ∃ tn : ℝ≥0, (tn : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal _ (sa.2.trans hsat.le)⟩
  have hsat' : sa < tn := NNReal.coe_lt_coe.1 hsat
  have htb' : tn < sb := NNReal.coe_lt_coe.1 htb
  have htσ' : tn ≤ σ ω := NNReal.coe_le_coe.1 htσ
  rw [hz'] at hnot
  rw [hs₁] at hh
  have h := hmain Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM n L R μ hμ (Hc ω) (fun u => H' u ω) (fun u => g u ω) sa sb (σ ω)
    tn s' hsb1 hs'1 hsat' htb' htσ' (fun u => hHerm u ω) (hag) (fun u h1 h2 => hlive u ω h1 h2) ℓin Kc δ βY βC T h₀
    hδe hδ hβY hβC hT hYT hCfT hh₀ hh hnot
  dsimp only at h
  rw [← hs₁] at h
  rcases h with ⟨x, y, hxy⟩ | ⟨hts, h | h | h⟩
  · refine Or.inl (Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨y, ?_⟩⟩)
    exact ⟨sa, tn, le_rfl, hsat'.le, le_min htσ' htb'.le, hxy⟩
  · have hts' : tn ≤ s₁ := NNReal.coe_le_coe.1 hts
    exact Or.inr (Or.inl ⟨sa, tn, le_rfl, hsat'.le, le_min htσ' hts', h⟩)
  · have hts' : tn ≤ s₁ := NNReal.coe_le_coe.1 hts
    exact Or.inr (Or.inr (Or.inl ⟨sa, tn, le_rfl, hsat'.le, le_min htσ' hts', h⟩))
  · have hts' : tn ≤ s₁ := NNReal.coe_le_coe.1 hts
    exact Or.inr (Or.inr (Or.inr ⟨tn, hsat'.le, le_min htσ' hts', h⟩))

end QD.M8Distances
