module

public import QD.Statements.M1.WardPairClaim
public import QD.Proofs.M6Relative.CentredInterval
public import QD.Proofs.M6Relative.MatrixTime

/-!
# Lemma 10.7 for `C°_{τ'}`: the data along the stopped path and one doubling interval (proof of Lemma 10.7)

`circ_path_data`: at every time up to `σ` and `T`, the stopped path of a `PathData` whose closed set lies in `circCond` carries
the data `CircData` (the basic conditions of `Setup.Base`, the distance of `matrixCond`, `|g| ≤ 2` and the Ward pair of
`WardPairClaim`). `circ_doubling`: on the `k`-th doubling interval `1 - s_a + η = (1 + η)/4^k`,
`s₁ = min(T, s_a + 3(1 - s_a + η)/4)`,
`circ_interval` gives the bound for every time `s` with `h(s) ≤ 2h(s_a)` up to `σ` (as `MatrixPart.interval_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.M6Path

/-- **The data along the stopped path.** -/
lemma circ_path_data (hward : QD.WardPairClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hb' : b' < 2) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {z : ℂ}
    (hz : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {T ε c₀ C₀ K : ℝ} (hT1 : T ≤ 1)
    (hTη : z.im = 0 → T < 1) (hTb : 0 < 1 - T + z.im) (hc₀ : 0 < c₀) (hε : ε ≤ 1) {F : Set (Unknowns Λ M)}
    (hF : F ⊆ circCond (walkMatrix cd Λ) z.im (mscOf z) T ε K
      (Setup.len (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M)))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {gp : ℝ≥0 → Ω → Λ → ℂ} {Live : ℝ≥0 → Ω → Prop}
    (pd : PathData P ℱ W gp Live (⟨walkMatrix cd Λ, z, mscOf z, T, ε, c₀, C₀⟩ : Setup Λ M) F) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ pd.σ ω → (t : ℝ) ≤ T →
      CircData cd Λ z ε t (hermitianBM (walkMatrix cd Λ) W t ω) (pd.gs t ω) := by
  have hzA : |z.re| < 2 := abs_lt.2 ⟨ha.trans_le hz.1, hz.2.trans_lt hb'⟩
  obtain ⟨hm1, -⟩ := mscOf_facts hzA hη0 hη1
  filter_upwards [pd.ae] with ω hω t htσ htT
  obtain ⟨G, J, hB, hFm⟩ := pd.sol t ω (hω.2.2 t htσ)
  obtain ⟨hG, -, hsol, hU, hbr⟩ := hB.spec _ hη0 hc₀ (Setup.len_pos _ hTb t) (htT.trans hT1)
    fun h0 => lt_of_le_of_lt htT (hTη h0)
  subst hG
  have hm := hF hFm
  have hH : (hermitianBM (walkMatrix cd Λ) W t ω).IsHermitian := by
    rw [hermitianBM_eq_input]
    exact isHermitian_input _ _
  refine ⟨hH, hbr, hU, ?_, fun x => ?_, ?_⟩
  · rw [norm_specGap_conj hη0]
    exact hm.1.2.2.1
  · have h1 := norm_le_norm_add_norm_sub' (pd.gs t ω x) (mscOf z)
    have h2 : ‖pd.gs t ω x - mscOf z‖ ≤ ε := hB.close x
    linarith
  · exact ward_circ hward hcs hcs' (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) hcd hdeg t.coe_nonneg (htT.trans hT1) (by omega) hH hsol

/-- **One doubling interval** `1 - s_a + η = (1 + η)/4^k`. -/
theorem circ_doubling (hFl : QD.M1FloorClaim.Stmt) (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt)
    (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) :
    ∃ κ Cd Cm : ℝ, 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ}, 1 ≤ M → ∀ (𝒢 : Finpartition Λ) {z : ℂ}, z.re ∈ Set.Icc a b' →
    0 ≤ z.im → z.im ≤ 1 →
    ∀ {Ω : Type} {_ : MeasurableSpace Ω} {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
      {gs : ℝ≥0 → Ω → Λ → ℂ} {T L ε δ β p : ℝ}, 0 ≤ T → T ≤ 1 → (z.im = 0 → T < 1) → 0 < 1 - T + z.im →
    (1 - T + z.im)⁻¹ ≤ L → 0 ≤ ε → ε ≤ 1 / 256 → 0 < δ → 0 ≤ β → 0 ≤ p →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ σ ω → (t : ℝ) ≤ T →
      CircData cd Λ z ε t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω)) →
    (∀ s₀ s₁ : ℝ≥0, s₀ ≤ s₁ → (s₁ : ℝ) ≤ T → ((s₁ : ℝ) - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 →
      ∀ s' : ℝ≥0, s₀ ≤ s' → (s' : ℝ) ≤ s₁ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - s₀ →
      ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ z.im)
          (circData cd Λ 𝒢 z t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s' -
            circData cd Λ 𝒢 z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s') ≤ ENNReal.ofReal β) →
    ∀ k : ℕ, ∃ E : Set Ω, P E ≤ ENNReal.ofReal ((1 / δ + 2) * p) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ s sa : ℝ≥0, sa ≤ s → s ≤ σ ω → (s : ℝ) ≤ T → 1 - (sa : ℝ) + z.im = (1 + z.im) / 4 ^ k →
        heightLength (1 - s) z.im ≤ 2 * heightLength (1 - sa) z.im →
        relNorm (energyForm (walkMatrix cd Λ) (1 - s) z.im)
          (circData cd Λ 𝒢 z s (hermitianBM (walkMatrix cd Λ) W s ω) (gs s ω) s -
            circData cd Λ 𝒢 z sa (hermitianBM (walkMatrix cd Λ) W sa ω) (gs sa ω) s) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 3) ^ κ)) * δ) := by
  obtain ⟨κ, Cd, Cm, hκ, hCd, hCm, hI⟩ := circ_interval hFl hMesh hDer hCanc hcs hcs' ha hab hb'
  refine ⟨κ, Cd, Cm, hκ, hCd, hCm, fun {n Λ} hΛ hn {cd} hcd hdeg {M} hM 𝒢 {z} hz hη0 hη1 {Ω _ P W σ gs T L ε δ β p}
    hT0 hT1 hTη hTb hL hε0 hε hδ hβ hp hdata hrun k => ?_⟩
  set η := z.im with hη
  set ℓ : ℝ := (1 + η) / 4 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 + η := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have hp' : 0 ≤ (1 / δ + 2) * p := mul_nonneg (by have := one_div_pos.2 hδ; linarith) hp
  by_cases hkT : 1 + η - ℓ ≤ T
  swap
  · refine ⟨∅, by rw [measure_empty]; exact zero_le, ae_of_all _ fun ω _ s sa hsa _ hsT hsa' _ => ?_⟩
    exfalso
    have : (sa : ℝ) ≤ s := hsa
    exact hkT (by linarith only [this, hsT, hsa', hℓ])
  set s₀ : ℝ≥0 := (1 + η - ℓ).toNNReal with hs₀
  have hs₀c : (s₀ : ℝ) = 1 + η - ℓ := Real.coe_toNNReal _ (by linarith)
  set s₁ : ℝ := min T (1 + η - ℓ + 3 / 4 * ℓ) with hs₁
  have hs01 : (s₀ : ℝ) ≤ s₁ := by rw [hs₀c]; exact le_min hkT (by linarith)
  have hs₁T : s₁ ≤ T := min_le_left _ _
  have hlen : (s₁ - s₀) * (1 - s₀ + η)⁻¹ ≤ 3 / 4 := by
    have h1 : 1 - (s₀ : ℝ) + η = ℓ := by rw [hs₀c]; ring
    rw [h1, ← div_eq_mul_inv, div_le_iff₀ hℓ0, hs₀c]
    have := min_le_right T (1 + η - ℓ + 3 / 4 * ℓ)
    linarith
  have hL' : (η + (1 - s₁))⁻¹ ≤ L := (inv_anti₀ hTb (by linarith)).trans hL
  have hdata' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : ℝ) ≤ s₁ → t ≤ σ ω →
      CircData cd Λ z ε t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) := by
    filter_upwards [hdata] with ω hω t _ h2 h3
    exact hω t h3 (h2.trans hs₁T)
  have hrun' : ∀ s' : ℝ≥0, s₀ ≤ s' → (s' : ℝ) ≤ s₁ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - s₀ →
      ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ η)
          (circData cd Λ 𝒢 z t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s' -
            circData cd Λ 𝒢 z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s') ≤ ENNReal.ofReal β := by
    intro s' h0 h1 τ hτ hτs
    have hs'0 : 0 ≤ s₁ := (s₀.coe_nonneg).trans hs01
    have hc : ((s₁.toNNReal : ℝ≥0) : ℝ) = s₁ := Real.coe_toNNReal _ hs'0
    exact hrun s₀ s₁.toNNReal (by rw [← NNReal.coe_le_coe, hc]; exact hs01) (by rw [hc]; exact hs₁T)
      (by rw [hc]; exact hlen) s' h0 (by rw [hc]; exact h1) τ hτ hτs
  obtain ⟨E, hPE, hE⟩ := hI hΛ hn hcd hdeg hM 𝒢 hz hη0 hη1 hs01 (hs₁T.trans hT1)
    (fun h0 => lt_of_le_of_lt hs₁T (hTη h0)) hL' hlen hε0 hε hδ hβ hp hdata' hrun'
  refine ⟨E, hPE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp)), ?_⟩
  · have h1 : s₁ - s₀ ≤ 1 := by linarith [s₀.coe_nonneg]
    have h2 : (s₁ - s₀) / δ ≤ 1 / δ := div_le_div_of_nonneg_right h1 hδ.le
    linarith
  filter_upwards [hE] with ω hω hnot s sa hsa hsσ hsT hsaℓ hh
  have hsa0 : sa = s₀ := by
    rw [← NNReal.coe_inj, hs₀c]
    linarith only [hsaℓ, hℓ]
  subst hsa0
  have hpos : 0 < 1 - (s : ℝ) + η := by linarith
  obtain ⟨-, hd⟩ := doubling_time (NNReal.coe_le_coe.2 hsa) hpos hh
  refine hω hnot s hsa ?_ hsσ
  refine le_min hsT ?_
  have hl : 0 < 1 - ((s₀ : ℝ≥0) : ℝ) + η := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hl, hs₀c] at hd
  linarith

end QD.M6Relative
