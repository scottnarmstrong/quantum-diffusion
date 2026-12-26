module

public import QD.Lib.RandomTwo.ClauseTwo
public import QD.Lib.RandomTwo.Choices
public import QD.Lib.RandomTwo.BorelCantelli
public import QD.Statements.P1.Evolution
public import QD.Statements.P1.Boundaryvalues
public import UnboundedSpectral.Statements.BorelCalculusUnique

/-!
# Clause (ii) of Theorem 2, almost surely

proof of Theorem 1. Proposition 3.7 for a smooth cutoff `F` (`F = 1` on `I`, support in the interior of
`I'`), with a calculus family `Φ₀` chosen from Proposition 3.4' existence clause; Borel–Cantelli on its exceptional
probabilities `≤ C_M r^{-3}`; the boundary values of Proposition 3.4 on `I'`; clause (ii) for `Φ₀ w`
(`clause_two_sample`), and for every calculus `Φ` of the closure, which agrees with `Φ₀ w` on bounded Borel functions
(`BorelCalculusUnique`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Lib.RandomTwo

/-- **Clause (ii) of Theorem 2, almost surely, for every calculus** (proof of Theorem 1), for any measurable positive
semidefinite
`D` which is the diffusion matrix on `I' = [a', b']`. -/
theorem clause_two (hBV : QD.Boundaryvalues.Stmt) (hEvo : QD.Evolution.Stmt) (hAlg : BorelCalculusAlgebra.Stmt)
    (hStone : StoneFormula.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt)
    (hUnq : BorelCalculusUnique.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ} (hμ : IsAdmissibleLaw μc cstar R)
    {a b a' b' : ℝ} (ha' : -2 < a') (haa : a' < a) (hab : a ≤ b) (hbb : b < b') (hb' : b' < 2) :
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Measurable D → (∀ s, (D s).PosSemidef) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        (∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ s ∈ Set.Icc a' b', IsDiffusionMatrix P Φ s (D s)) →
        ∀ᵐ w ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          ∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D) := by
  classical
  obtain ⟨F, hFc, hFs, hF01, hF1⟩ := exists_cutoff haa hab hbb
  have hFs' : tsupport F ⊆ Set.Ioo (-2) 2 := hFs.trans (Set.Ioo_subset_Ioo ha'.le hb'.le)
  have hFsI : tsupport F ⊆ Set.Icc a' b' := hFs.trans Set.Ioo_subset_Icc_self
  obtain ⟨b₀, c, M₀e, hb₀, hc, CM, hEv⟩ := hEvo μc cstar R hμ F hFc hFs'
  obtain ⟨M₀b, hM₀b⟩ := hBV cstar hμ.2.1 hμ.2.2.1 a' b' ha' (by linarith) hb'
  refine ⟨max M₀e M₀b, fun M hM D hDm hpsd Ω _ P _ cf H hmap hcond hDiff => ?_⟩
  have hBVw := (hM₀b M ((le_max_right _ _).trans hM)).2 μc R hμ Ω P cf H hmap hcond
  set Φ₀ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun w =>
    if h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ then h.choose else 0
  have hΦ₀ : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ₀ w) := by
    filter_upwards [hBVw] with w hw
    have h := hw.2.2.1
    simp only [Φ₀, dite_eq_left h]
    exact h.choose_spec
  obtain ⟨r₀, hr₀⟩ := hEv M ((le_max_left _ _).trans hM)
  have hbad := fun r (hr : r₀ ≤ r) =>
    hr₀ r hr Ω P cf H hmap hcond Φ₀ hΦ₀ D fun s hs => hDiff Φ₀ hΦ₀ s (hFsI hs)
  dsimp only at hbad
  filter_upwards [hBVw, hΦ₀, ae_eventually_notMem_of_rpow hbad] with w hw hΦw hgood
  intro Φ hΦ
  have hagree : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Φ₀ w f :=
    fun f hf hb => (hUnq _ _ (Φ₀ w) hΦw f hf hb).1 Φ hΦ
  obtain ⟨G0, hG, -, -, -⟩ := hw.2.2.2 (Φ₀ w) hΦw
  have hEvw : ∀ᶠ r : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ b₀ → ∀ x y : Site,
      Site.norm x ≤ r → Site.norm y ≤ r →
      matOpNorm (siteBlock M (evolOp (Φ₀ w) F r t q) x y -
          (Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
            Matrix.of fun o o' => ∫ s in tsupport F, ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
              ((2 * Complex.I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o)))) ≤ CM M * (r : ℝ) ^ (-c) := by
    filter_upwards [hgood] with r hr
    have hr' := not_not.1 hr
    intro t ht q hq x y hx hy
    exact (hr'.2 G0 (fun x' y' s hs => (hG x' y').1.tendsto_at (hFsI hs)) t ht q hq x y hx hy).2
  have hcl := clause_two_sample hAlg hStone hMeas hUni hΦw hFc.continuous.measurable
    (fun s => abs_le.2 ⟨by linarith [(hF01 s).1], (hF01 s).2⟩) hF1 hFsI hDm hpsd (fun x y => (hG x y).1) hb₀ hc hEvw
  rintro ψ ⟨v, rfl⟩ hn μ hμ'
  rw [hagree _ (measurable_one.indicator measurableSet_Icc) (indicator_bounded _)] at hn hμ' ⊢
  rw [isSpectralMeasureOfCalculus_congr hagree] at hμ'
  have e : (fun t : ℝ => posMeasure M (evol Φ t (Φ₀ w ((Set.Icc a b).indicator 1) v)) (Real.sqrt |t|)) =
      fun t => posMeasure M (evol (Φ₀ w) t (Φ₀ w ((Set.Icc a b).indicator 1) v)) (Real.sqrt |t|) := by
    funext t
    rw [evol_congr hagree t]
  rw [e]
  exact hcl _ ⟨v, rfl⟩ hn μ hμ'

end QD.Lib.RandomTwo
