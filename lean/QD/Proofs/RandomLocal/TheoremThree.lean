module

public import QD.Proofs.RandomLocal.ThreeSample
public import QD.Lib.RandomTwo.TheoremTwo

/-!
# Theorem 3, almost surely

"We assume that `M` also exceeds the threshold of Proposition 3.8
on `I'` with `χ`, `l` and `δ₀` … By the Borel–Cantelli lemma the estimates of this proposition hold almost surely for all
large integers `n`, simultaneously in all the parameters. We work on this event." The proposition is applied to a family
`Φ₀` of calculi chosen from the almost sure existence clause; every calculus agrees with `Φ₀ w` on bounded Borel functions
(`BorelCalculusUnique`), so the conclusion holds for all of them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral Filter Topology
open scoped ContDiff

namespace QD.RandomLocal

open QD.Lib.RandomTwo

variable {M : ℕ}

theorem prepGood_max {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {χ : ℝ → ℝ} {a b δ₀ : ℝ} {l : ℕ}
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {c C K : ℝ} {n : ℕ} (h : PrepGood Φ χ a b δ₀ l D c C K n) :
    PrepGood Φ χ a b δ₀ l D c C (max K 0) n := by
  intro E hE δ hδ x₀ hx₀ t ht ψ hψ
  obtain ⟨h1, h2, h3⟩ := h E hE δ hδ x₀ hx₀ t ht ψ hψ
  refine ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), fun μ hμ => (h3 μ hμ).trans ?_⟩
  have : K * (n : ℝ) ^ (-c) ≤ max K 0 * (n : ℝ) ^ (-c) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  linarith

theorem threeClause_congr {Φ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {l : ℕ} {a b : ℝ} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hΨ : ThreeClause Ψ χ l a b D) :
    ThreeClause Φ χ l a b D := by
  unfold ThreeClause at hΨ ⊢
  simp only [filterMass_congr h hχ hc, filteredState_congr h hχ hc, positionLaw_congr h hχ hc]
  exact hΨ

theorem hasCompactSupport_of_tsupport {χ : ℝ → ℝ} (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) : HasCompactSupport χ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (hsupp.trans Set.Ioo_subset_Icc_self)

/-- **Theorem 3**, almost surely, for every calculus. -/
theorem theorem_three (hPrep : QD.Preparations.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt)
    (hUnq : BorelCalculusUnique.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ} (hμ : IsAdmissibleLaw μc cstar R)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hne : χ ≠ 0) (l : ℕ) :
    ∃ M₁ : ℝ, ∀ M : ℕ, M₁ ≤ M → ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Measurable D → Continuous D →
      (∀ s, (D s).PosSemidef) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        (∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ s ∈ Set.Icc (a - delta0 a b) (b + delta0 a b), IsDiffusionMatrix P Φ s (D s)) →
        (∀ᵐ w ∂P, ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) →
        ∀ᵐ w ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          ThreeClause Φ χ l a b D := by
  classical
  obtain ⟨hδ0, hδ1, h3, h4, -, -⟩ := delta0_spec ha hb
  obtain ⟨c, C, M₀, hc0, -, CM, hP⟩ := hPrep μc cstar R hμ a b ha hab hb χ hχ hsupp hne l (delta0 a b) hδ0 hδ1 h3
    (by linarith)
  have hχc : Continuous χ := hχ.continuous
  have hcs := hasCompactSupport_of_tsupport hsupp
  refine ⟨M₀, fun M hM D hDm hDc hpsd Ω _ P _ cf H hmap hcond hDiff hex => ?_⟩
  obtain ⟨r₀, hr₀⟩ := hP M hM
  set Φ₀ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun w =>
    if h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ then h.choose else 0
  have hΦ₀ : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ₀ w) := by
    filter_upwards [hex] with w hw
    simp only [Φ₀, dite_eq_left hw]
    exact hw.choose_spec
  have hbad := fun r (hr : r₀ ≤ r) => hr₀ r hr Ω P cf H hmap hcond Φ₀ hΦ₀ D (hDiff Φ₀ hΦ₀)
  filter_upwards [hΦ₀, ae_eventually_notMem_of_rpow hbad] with w hΦw hgood
  intro Φ hΦ
  have hgood' : ∀ᶠ n : ℕ in atTop, PrepGood (Φ₀ w) χ a b (delta0 a b) l D c C (max (CM M) 0) n :=
    hgood.mono fun n hn => prepGood_max (not_not.1 hn)
  have h0 := three_sample hMeas hUni hΦw hχc hcs hsupp hDm hDc hpsd hδ0 hc0 (le_max_right _ _) hgood'
  exact threeClause_congr (fun f hf hfb => ((hUnq _ _ (Φ₀ w) hΦw f hf hfb).1 Φ hΦ)) hχc hcs h0

end QD.RandomLocal
