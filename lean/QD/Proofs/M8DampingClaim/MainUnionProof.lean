module

public import QD.Proofs.M8DampingClaim.MainUnionMem
public import QD.Proofs.M8DampingClaim.MainUnionSum

/-!
# Main part of (13.21): the statement from the one-stretch bound

`of_stretch`: Proposition 5.1 and the one-stretch bound `StretchHyp` (`MainUnion`) give `QD.M8DampingClaim.Stmt`. The
constants
`μ_max`, `μ₀,max`, `q*₀` are those of the stretch bound; `K = ⌈2/δ⌉` levels (so `1/K ≤ δ/2`); the stretch bound is taken with
the margin `δ/2`; `M₀` is the larger of its threshold and of the one making `ℓ_in ≥ L₀` (`exists_M₀_ellIn`), with `L₀` from
`union_small` at `ε/(K + 1)`. A bad sample has `t > s_a` (`start_bound`) and lies in the bad set of one term
(`mem_stretchBad_of_bad`); the stretch `s_b` after `s_a` is unique (`eq_of_consecutive`); the sum is `measure_union_le`.

**Names.** `eq_of_consecutive`, `exists_levels`, `orders_facts`, `of_stretch`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QD.M8DampingClaim

open QD.Lib.M8Stretch

/-- The next correction time after `s_a` is unique. -/
lemma eq_of_consecutive {ℓ ℓin sa sb sb' : ℝ} (hsb : M8.IsCorrectionTime ℓ ℓin sb)
    (hsb' : M8.IsCorrectionTime ℓ ℓin sb') (h : sa < sb) (h' : sa < sb')
    (hc : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb))
    (hc' : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb')) : sb' = sb :=
  le_antisymm (not_lt.1 fun hlt => hc' sb hsb ⟨h, hlt⟩) (not_lt.1 fun hlt => hc sb' hsb' ⟨h', hlt⟩)

/-- The number of levels: `K = ⌈2/δ⌉ ≥ 1` with `1/K ≤ δ/2`. -/
lemma exists_levels {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, 1 ≤ K ∧ (1 : ℝ) / K ≤ δ / 2 := by
  refine ⟨⌈2 / δ⌉₊, Nat.ceil_pos.2 (by positivity), ?_⟩
  have h := one_div_le_one_div_of_le (by positivity) (Nat.le_ceil (2 / δ))
  rwa [one_div_div] at h

/-- `ℓ² ≤ ℓ_in^{C_vol}` and `n³ ≤ ℓ_in^{C_vol}` from (13.10). -/
lemma orders_facts {M : ℕ} {b₁ b₂ cbox Θ ℓ ℓin Cvol : ℝ} {n qpol qStar qin : ℕ} (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ)
    (hord : M8.Orders M Θ ℓ ℓin n Cvol qpol qStar qin) : ℓ ^ 2 ≤ ℓin ^ Cvol ∧ (n : ℝ) ^ 3 ≤ ℓin ^ Cvol := by
  have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hset.2.2.2.1
  have h := hord.1
  have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ ℓ ^ 2 := by positivity
  constructor <;> linarith

/-- **(13.21) from the one-stretch bound.** -/
theorem of_stretch (hstab : QD.Stability.Stmt) (hS : StretchHyp) : Stmt := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μmax, hμ0, hμ1, hS⟩ := hS cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μmax, hμ0, hμ1, fun μ hμ hμ' => ?_⟩
  obtain ⟨μ₀max, h1, h2, hS⟩ := hS μ hμ hμ'
  refine ⟨μ₀max, h1, h2, fun μ₀ h3 h4 b₁ b₂ hb₁ hb₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qStar₀, hS⟩ := hS μ₀ h3 h4 b₁ b₂ hb₁ hb₂ Cvol hCvol qpol hqpol
  refine ⟨qStar₀, fun qStar hq qin cbox hcbox Cgrid hCgrid δ hδ ε hε => ?_⟩
  obtain ⟨C, c', M₁, hC, hc', hS⟩ := hS qStar hq qin cbox hcbox Cgrid hCgrid (δ / 2) (by positivity)
  obtain ⟨K, hK1, hKδ⟩ := exists_levels hδ
  obtain ⟨L₀, hL₀1, hL₀⟩ := union_small hc' hC hCvol.le (show 0 < ε / (K + 1) by positivity)
  obtain ⟨M₂, hM₂1, hM₂⟩ := exists_M₀_ellIn L₀
  refine ⟨max M₁ M₂, ?_⟩
  intro M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hobs hobsc c hc hdeg 𝒢 hgrid hord S 𝒬 ℓin sFin jfin
    Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RR err Up
  have hS' := hS M (le_of_max_le_left hM) Θ ℓ hset hcell E hE Λ hcube Λobs hobs hobsc c hc hdeg 𝒢 hgrid hord Ω mΩ P ℱ
    W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule
  have hM1 : 1 ≤ M := by exact_mod_cast hM₂1.trans (le_of_max_le_right hM)
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hLL : L₀ ≤ ℓin := hM₂ M (le_of_max_le_right hM) b₁ b₂ cbox Θ ℓ hset
  have hL : 1 ≤ ℓin := hL₀1.trans hLL
  obtain ⟨hℓ2, hn⟩ := orders_facts hset hord
  have hbox := isBox_of_cube hcube
  have hHer : ∀ ω u, (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) u).IsHermitian := fun ω =>
    isHermitian_comparisonPath hL (fun s => isHermitian_hermitianBM _ _ _ ω) fun s hs => isHermitian_Ytilde (hrule ω) hs
  refine (measure_mono ?_).trans (measure_union_le P' (fun sa j i k => {ω | ∃ sb, M8.IsCorrectionTime ℓ ℓin sb ∧ sa < sb ∧
      (∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) ∧
      ω ∈ stretchBad S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sa sb j i ((k : ℝ) / K) (δ / 2)})
    hL hLℓ hCvol.le hℓ2 hn hC (hL₀ ℓin hLL) ?_)
  · rintro ω ⟨sa, sb, hsa, hsb, hab', hcons, j, hj, t, hst, htb, hR, hrat, i, ga, gt, ustar, hga, hgt, hstar, hbad⟩
    obtain ⟨-, hb1⟩ := mem_Icc_of_correctionTime hL hLℓ hsb
    rcases hst.lt_or_eq with hst | rfl
    · obtain ⟨k, hk, hmem⟩ := mem_stretchBad_of_bad (by linarith) hK1 hKδ hb1 hst htb hR hrat hga hgt hstar hbad
      exact ⟨sa, hsa, j, hj, i, k, hk, sb, hsb, hab', hcons, hmem⟩
    · obtain ⟨hs0, hs1⟩ := mem_Icc_of_correctionTime hL hLℓ hsa
      exact absurd (start_bound hstab hc0 hc1 hbox hc hdeg (by omega) (hHer ω _) hs0 hs1 hδ hga hgt i) hbad
  · intro sa hsa j hj i k hk
    by_cases hex : ∃ sb, M8.IsCorrectionTime ℓ ℓin sb ∧ sa < sb ∧
        ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)
    · obtain ⟨sb, hsb, hab', hcons⟩ := hex
      have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
      have hv1 : (k : ℝ) / K ≤ 1 := (div_le_one hK0).2 (by exact_mod_cast hk)
      refine (measure_mono ?_).trans (hS' sa sb hsa hsb hab' hcons j hj i _ (by positivity) hv1)
      rintro ω ⟨sb', hsb', hab'', hcons', hω⟩
      rwa [eq_of_consecutive hsb hsb' hab' hab'' hcons hcons'] at hω
    · refine (measure_mono (t := (∅ : Set Ω)) ?_).trans (by rw [measure_empty]; exact zero_le)
      rintro ω ⟨sb, hsb, hab', hcons, -⟩
      exact (hex ⟨sb, hsb, hab', hcons⟩).elim

end QD.M8DampingClaim
