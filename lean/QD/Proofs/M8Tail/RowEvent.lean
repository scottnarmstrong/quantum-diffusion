module

public import QD.Proofs.M8Tail.RowStretches
public import QD.Proofs.M8Tail.RowUnion
public import QD.Lib.ItoTools

/-!
# The martingale event of Step 1 (proof of Lemma 13.9), plan item (P2)

"… with probability at least `1 - Cn³e^{-cℓ_in^{0.001}}`." For the outputs of `all_stretches` (filtration `ℱ₊`, Brownian by
`QD.BrownianRightCont.Stmt`), `row_event` bounds the event that some stretch martingale `Nⁱ` moves by `2u` before `τᵢ` by
`4k|Λ|e^{-u²/(2K)}` (`row_union`). The rate holds for every sample: the integrand is cut to `cᵢ < s ≤ τᵢ`, and `τᵢ = cᵢ` off
`Aᵢ`; on `Aᵢ` the state is in `Fᵢ` with `G₁, G₂` the resolvents, where the rate `ρ` is assumed (`hrate`, from `live_rates`)
for dual vectors of size `≤ K_u` (`hgd`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The bound of the martingale event.** -/
theorem row_event (hRC : QD.BrownianRightCont.Stmt) (hItoF : QD.ItoFormula.Stmt)
    (hVille : QD.SupermartingaleMaximal.Stmt) {S : Matrix Λ Λ ℝ} {z : ℂ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {k : ℕ} {c : ℕ → ℝ≥0} {Hc : ℕ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHerm : ∀ i < k, ∀ ω, (Hc i ω).IsHermitian) {F : ℕ → Set (LiveState Λ M)} {f : Λ → ℂ} {gd : Ω → Λ → ℂ}
    {s' : ℝ} {tr : Bool} {τ : ℕ → Ω → ℝ≥0} {G₁ G₂ : ℕ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Nd : ℕ → ℝ≥0 → Ω → Λ → ℂ}
    (hS : ∀ i < k, StretchConcl P ℱ W S z (c i) (c (i + 1)) (Hc i) Hr (F i) f gd s' tr (τ i) (G₁ i) (G₂ i) (Nd i))
    {ρ K u Ku : ℝ} (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ∀ i < k, ρ * ((c (i + 1) : ℝ) - c i) ≤ K) (hu : 0 ≤ u)
    (hgd : ∀ i < k, ∀ᵐ ω ∂P, stretchState S W (c i) (Hc i) Hr (c i) ω ∈ F i →
      ∀ s : ℝ≥0, c i ≤ s → s ≤ c (i + 1) → ∀ x, ‖(f + (s' - s) • gd ω) x‖ ≤ Ku)
    (hHr : ∀ ω, (Hr ω).IsHermitian)
    (hrate : ∀ i < k, ∀ p ∈ F i, p.2.1.IsHermitian → p.2.2.IsHermitian → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∀ g, IsUpperSolution p.2.1 S p.1 z g →
        G₁ = shiftedResolvent p.2.1 S p.1 z g ∧ G₂ = (shiftedResolvent p.2.1 S p.1 z g)ᴴ) →
      ∀ v : Λ → ℂ, (∀ x, ‖v x‖ ≤ Ku) → ∀ x, ∑ ι, ‖(opM tr (pairNoise S p.1 G₁ G₂ ι) *ᵥ v) x‖ ^ 2 ≤ ρ) :
    P {ω | ∃ i < k, ∃ t : ℝ≥0, c i ≤ t ∧ t ≤ c (i + 1) ∧ (t : WithTop ℝ≥0) ≤ (τ i ω : WithTop ℝ≥0) ∧
        ∃ x, 2 * u ≤ ‖Nd i t ω x - Nd i (c i) ω x‖} ≤
      ENNReal.ofReal (4 * k * Fintype.card Λ * Real.exp (-(u ^ 2) / (2 * K))) := by
  have hWr : IsBrownianFamily P ℱ.rightCont W := hRC Ω mΩ P ℱ _ W hW
  have hWc : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hWr QD.Lib.toLattice_injective
  refine row_union hItoF hVille hWc (τ := fun i ω => (τ i ω : WithTop ℝ≥0)) (fun i hi => (hS i hi).1)
    (fun i hi => (hS i hi).2.2.2.2.2.1) hK hρ hρK hu fun i hi => ?_
  obtain ⟨-, hτb, hτA, -, -, -, hae⟩ := hS i hi
  filter_upwards [hae, hgd i hi] with ω hω hgω s hs1 hs2 hsτ x
  by_cases hin : c i < s ∧ s ≤ τ i ω
  · have hA : stretchState S W (c i) (Hc i) Hr (c i) ω ∈ F i := by
      by_contra hA
      have := hτA ω hA
      exact absurd hin.2 (by rw [this]; exact not_le.2 hin.1)
    obtain ⟨-, hlive⟩ := hω hA
    obtain ⟨hF, hres, -, -⟩ := hlive s hin.1.le hin.2
    simp only [Set.indicator_of_mem (show ω ∈ {ω' | c i < s ∧ s ≤ τ i ω'} from hin)]
    exact hrate i hi _ hF (isHermitian_stretchState (hHerm i hi ω)) (hHr ω) _ _ hres _ (hgω hA s hs1 hs2) x
  · simp only [Set.indicator_of_notMem (show ω ∉ {ω' | c i < s ∧ s ≤ τ i ω'} from hin), Pi.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact hρ

end QD.M8Tail
