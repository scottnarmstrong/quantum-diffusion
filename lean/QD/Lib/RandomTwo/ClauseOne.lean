module

public import QD.Lib.RandomTwo.Multiplicity

/-!
# Clause (i) of Theorem 2, almost surely

proof of Theorem 1: Proposition 3.4 on `I' ⊋ I`, conditionally on `c` (its random-field form),
gives almost surely the finiteness of the columns, essential self-adjointness, a Borel calculus, and, for every Borel
calculus `Φ` of the closure, `I ⊆ spec`, purely absolutely continuous spectrum in `I` and infinite multiplicity.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral

namespace QD.Lib.RandomTwo

/-- A compact interval `[a, b] ⊂ (-2, 2)` has a larger one `[a', b'] ⊂ (-2, 2)` with `a' < a`, `b < b'`. -/
theorem exists_larger {a b : ℝ} (ha : -2 < a) (hb : b < 2) :
    ∃ a' b' : ℝ, -2 < a' ∧ a' < a ∧ b < b' ∧ b' < 2 :=
  ⟨(a - 2) / 2, (b + 2) / 2, by linarith, by linarith, by linarith, by linarith⟩

/-- **Clause (i) of Theorem 2, almost surely, for every Borel calculus** (proof of Theorem 1). -/
theorem clause_one (hBV : QD.Boundaryvalues.Stmt) (hAC : PurelyACCriterion.Stmt) (hSupp : SpectralSupport.Stmt)
    (hMeas : BorelCalculusMeasures.Stmt) (hStone : StoneFormula.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ}
    (hμ : IsAdmissibleLaw μc cstar R) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        ∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
          IsEssentiallySelfAdjoint (hamOp (H w)) ∧
          (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
          ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
            (∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure) ∧
              IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b) := by
  obtain ⟨a', b', ha', haa, hbb, hb'⟩ := exists_larger ha hb
  obtain ⟨M₀, hM₀⟩ := hBV cstar hμ.2.1 hμ.2.2.1 a' b' ha' (by linarith) hb'
  refine ⟨max M₀ 1, fun M hM Ω _ P _ cf H hmap hcond => ?_⟩
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right M₀ 1).trans hM
  filter_upwards [(hM₀ M ((le_max_left M₀ 1).trans hM)).2 μc R hμ Ω P cf H hmap hcond] with w hw
  obtain ⟨hfin, hesa, hex, hall⟩ := hw
  refine ⟨hfin, hesa, hex, fun Φ hΦ => ?_⟩
  obtain ⟨G0, hG, hdens, hk, hone⟩ := hall Φ hΦ
  obtain ⟨hspec, hac⟩ := spectrum_and_purelyAC hAC hSupp hMeas hM1 hΦ haa hbb (fun x y => (hG x y).2) hdens hone
  exact ⟨hspec, hac, hasInfiniteMultiplicityAE hStone hMeas hM1 hΦ haa.le hbb.le hG hk⟩

end QD.Lib.RandomTwo
