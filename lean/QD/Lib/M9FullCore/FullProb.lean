module

public import QD.Lib.M9FullCore.GoodEv
public import QD.Lib.M9FullCore.DirProb
public import QD.Lib.M9FullCore.Prob
public import QD.Lib.M9FullCore.Geometry

/-!
# Lemma 14.20: the probability of the good event

"Take the events of Lemma 14.9 and Lemma 14.16 for the at most `n³`
subcubes, and the Gaussian nets for the full cube and the subcubes. The total failure is `o(n^{-D_raw})` by the choices of
`D₁, C_sel`." `full_prob`: for the constant `C_cor` of Lemma 14.16, every property `Φ` of `ω` implied by the good event
`GoodEv` (with any grids `𝒢s x` of level `ℓ_J` on the subcubes) fails with probability at most `δ n^{-D_raw}` for large `M`.
The per-event bound is `J^{-K}` with `K = B³(D_raw + 3) + 3` (`prob_final`), `C_sel = (|K| + 1)/4` (`corr_bound_le`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexOrder

namespace QD.Lib.M9FullCore

/-- `δ J³ ≥ 4` at every level for large `M`. -/
lemma eventually_four_le {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ j, 1 ≤ lengthJ M B j ∧ 4 ≤ δ * lengthJ M B j ^ (3 : ℝ) := by
  refine QD.Lib.LengthLarge.eventually_forall_lengthJ (P := fun J => 1 ≤ J ∧ 4 ≤ δ * J ^ (3 : ℝ)) hB ?_
  filter_upwards [eventually_ge_atTop (max 1 (4 / δ))] with J hJ
  have h1 : 1 ≤ J := (le_max_left _ _).trans hJ
  refine ⟨h1, ?_⟩
  have h2 : 4 / δ ≤ J := (le_max_right _ _).trans hJ
  have h3 : J ≤ J ^ (3 : ℝ) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have : 4 ≤ δ * J := by rwa [div_le_iff₀' hδ] at h2
  nlinarith

/-- **The probability of the good event.** -/
theorem full_prob (hCor : QD.M9Corrected.Stmt) (hDir : QD.M9Directions.Stmt) (hNet : QD.M7aBlockNetsClaim.Stmt) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp =>
  ∃ Ccor : ℝ, ∀ CG : ℝ, ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ → ∀ Ca Ce : ℝ, 0 ≤ Ce →
  ∀ εc : ℝ, 0 < εc → ∀ q₁ : ℝ, 1 ≤ q₁ → ∀ Draw : ℝ, 0 ≤ Draw → ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), lengthJ M p.B j ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊),
    (∀ x ∈ cube a₀ n, IsGridOfLevel (ellOf (lengthJ M p.B j)) _ (𝒢s x)) →
  ∀ Φ : Ω → Prop, (∀ ω, GoodEv p Cpr Cemp Ca Ce Ccor εc q₁ c j a₀ n E 𝒢s W ω → Φ ω) →
    P {ω | ¬ Φ ω} ≤ ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw)) := by
  have hC : M9Prefix _ := hCor
  refine (hC.and (dir_prob hDir)).mono fun a b cstar Cpr Cbulk p Cemp hf h => ?_
  obtain ⟨⟨Ccor, hC⟩, hD⟩ := h
  have hp := hf.2.2.2.2.2.2.2.1
  have hB := one_le_B hp
  have hν : 0 < p.ν₀ / 2 := by have := hp.2.1; have := hp.1; positivity
  refine ⟨Ccor, fun CG => ?_⟩
  obtain ⟨D₁, hC⟩ := hC CG
  obtain ⟨D₂, hD⟩ := hD CG
  refine ⟨max D₁ D₂, fun D₀ hD₀ Ca Ce hCe εc hεc q₁ hq₁ Draw hDraw δ hδ => ?_⟩
  set K : ℝ := p.B ^ 3 * (Draw + 3) + 3 with hK
  have hsel : 0 < (|K| + 1) / 4 := by positivity
  obtain ⟨Mc, hC⟩ := hC D₀ ((le_max_left _ _).trans hD₀) Ca Ce hCe _ hsel εc hεc q₁ hq₁
  obtain ⟨Md, hD⟩ := hD D₀ ((le_max_right _ _).trans hD₀) Ca Ce K
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((norm_prob hNet hν hB (p.B ^ 3) K).and
    ((corr_bound_le hB K).and (eventually_four_le hB hδ)))
  refine ⟨max (max Mc Md) M₁, fun M hM c hc hdeg Ω mΩ P ℱ W hW j hj hIH a₀ n hn1 hn2 E hE 𝒢s h𝒢s Φ hΦ => ?_⟩
  have hMc : Mc ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMd : Md ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨hnorm, hcorr, h4⟩ := hM₁ M ((le_max_right _ _).trans hM)
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => (hf.2.2.2.1.le).trans (hc x j)
  obtain ⟨hJ1, hδJ⟩ := h4 j
  have hJ0 : 0 < lengthJ M p.B j := by linarith
  have hn1' : (1 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ lengthJ M p.B j ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    linarith
  have hk : ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ ≤ n := by
    rw [Nat.ceil_le]
    exact (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hn1
  have hkJ : (⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) := (Nat.cast_le.2 hk).trans hn2
  refine prob_final P (a₀ := a₀) (n := n) (J := lengthJ M p.B j) (D := Draw) (δ := δ) (B := p.B)
    (fun x => {ω | ¬ DirEvP p j E (subInput p c j a₀ n x W ω)})
    (fun x => {ω | ¬ ∃ V gt, CorrEvP p Cpr Cemp Ca Ce Ccor εc q₁ c j E (𝒢s x) (subInput p c j a₀ n x W ω) V gt})
    (fun x => {ω | ¬ matOpNorm (subInput p c j a₀ n x W ω) ≤ lengthJ M p.B j ^ (p.ν₀ / 2)})
    {ω | ¬ matOpNorm (hermitianBM (walkMatrix c (cube a₀ n)) W (timeOf (lengthJ M p.B j)).toNNReal ω) ≤ lengthJ M p.B j ^ (p.ν₀ / 2)}
    _ ?_ ?_ ?_ ?_ ?_ hJ1 (by exact_mod_cast hn1') hn2 hDraw hδJ
  · intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hcon
    exact hω (hΦ ω ⟨hcon.2, fun x hx => ⟨(hcon.1 x hx).2, (hcon.1 x hx).1.1, by simpa only [not_forall, not_not] using (hcon.1 x hx).1.2⟩⟩)
  · intro x hx
    exact hD M hMd j hj c hc hdeg Ω mΩ P ℱ W hW hIH _ (isCubeOfSide_inwardSubcube a₀ n x _) E hE
  · intro x hx
    obtain ⟨Vsel, -, hP⟩ := hC M hMc c hc hdeg Ω mΩ P ℱ W hW j hj hIH a₀ n hn1 hn2 x hx E hE (𝒢s x) (h𝒢s x hx)
    refine (measure_mono fun ω hω => ?_).trans (hP.trans (ENNReal.ofReal_le_ofReal (hcorr j hj)))
    simp only [Set.mem_ofPred_eq, not_exists] at hω ⊢
    exact fun gt h => hω _ gt h
  · intro x hx
    exact hnorm j _ _ (isCubeOfSide_inwardSubcube a₀ n x _) hkJ c hc0 hdeg Ω mΩ P ℱ W hW
  · exact hnorm j n (cube a₀ n) ⟨a₀, rfl⟩ hn2 c hc0 hdeg Ω mΩ P ℱ W hW

end QD.Lib.M9FullCore
