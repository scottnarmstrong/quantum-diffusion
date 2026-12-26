module

public import QD.Proofs.M8Square.SquareQClauses
public import QD.Proofs.M8Square.GoodUnit
public import QD.Lib.M8ParamMk

/-!
# Lemma 13.10: the closed set of the stop of one stretch, common to all parameters (G4'-c)

§13.2, proof of Lemma 13.10. `exists_stretchStop` is called once per stretch `[s_a, s_b]`, with the closed set
`stretchF` = the intersection over `j ≤ j_fin` of the good sets `goodSet c s_a s_b E'_j η_j n R μ (squareQ …)`
(`E'_j + iη_j = z_j`, `R = R(ℓ_in)`), so the input `H'`, the stop `σ` and the null set are common to all parameters and
`itoSetup_of_goodSet`/`stretch_good` apply at every `j` (`mem_stretchF`). It is closed (`isClosed_stretchF`) and contains the
states at which the clauses of the stop hold (`hF_stretchF`, the hypothesis `hF` of `le_stop_of_reached`, from
`hF_squareSet` at every `j`).
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8GoodSet QD.Lib.M8ParamMk

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The good set of parameter `j` on the stretch `[s_a, s_b]` (`R = R(ℓ_in)`, `υ = ℓ_in^{-0.04}`). -/
def goodSetJ (c : Cond) (E ℓ ℓin μ : ℝ) (n : ℕ) (sa sb : ℝ≥0) (j : ℕ) : Set (StateSpace Λ M) :=
  goodSet c sa sb (√(M8.finTime ℓ) * E) (M8.eta ℓ j) n (M8.radius ℓin) μ
    (squareQ c (√(M8.finTime ℓ) * E) (M8.eta ℓ j) ℓin (M8.radius ℓin) (M8.radius ℓin) (ℓin ^ (-(4 / 100 : ℝ)))
      (M8.startTime ℓin) n)

/-- The closed set of the stop of the stretch `[s_a, s_b]`, common to all parameters. -/
def stretchF (c : Cond) (E ℓ ℓin μ : ℝ) (n : ℕ) (sa sb : ℝ≥0) : Set (StateSpace Λ M) :=
  ⋂ j ∈ Finset.range (M8.jFin ℓ ℓin + 1), goodSetJ c E ℓ ℓin μ n sa sb j

lemma mem_stretchF {c : Cond} {E ℓ ℓin μ : ℝ} {n : ℕ} {sa sb : ℝ≥0} {p : StateSpace Λ M} :
    p ∈ stretchF c E ℓ ℓin μ n sa sb ↔ ∀ j ≤ M8.jFin ℓ ℓin, p ∈ goodSetJ c E ℓ ℓin μ n sa sb j := by
  simp only [stretchF, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]

/-- **The set of the stop is closed.** -/
theorem isClosed_stretchF {cstar : ℝ} (hc0 : 0 < cstar) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E ℓ ℓin μ δ : ℝ} (hR : 0 < M8.radius ℓin)
    (hη : ∀ j, 0 < M8.eta ℓ j) (hE : (√(M8.finTime ℓ) * E) ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary (√(M8.finTime ℓ) * E) * mscBoundary (√(M8.finTime ℓ) * E))⁻¹ - 1 / 2‖)
    (hs₀ : 0 ≤ M8.startTime ℓin ∧ M8.startTime ℓin ≤ 1) (n : ℕ) {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) :
    IsClosed (stretchF (Λ := Λ) (M := M) c E ℓ ℓin μ n sa sb) :=
  isClosed_biInter fun j _ => isClosed_goodSet hc0 hc hdeg hM hR (hη j) hE hδ hlam hb1
    (qClosed_squareQ hc0 hc hdeg hM hR (hη j) hE hδ hlam hs₀ n)

/-- **The set of the stop contains the states at which the clauses hold** (the `hF` of `le_stop_of_reached`). -/
theorem hF_stretchF (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A' : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar qmax : ℕ}
    (hL : 1 ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) (hη : ∀ j, 0 < M8.eta ℓ j)
    (hη1 : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 1) (hEA : |√(M8.finTime ℓ) * E| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3) {n : ℕ}
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hRi : (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin) (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10)
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ n)
    (hhL : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j)) :
    ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchF c E ℓ ℓin μ n sa sb := by
  intro u A A₀ g₀ hu hub hA hA₀ hinit hg₀ hcl
  refine mem_stretchF.2 fun j hj => ?_
  exact hF_squareSet hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj (param_eq_mk E ℓ j) (hη j) (hη1 j hj) hEA hA2 hμ hRb
    hRi hlog hθ hb1 (hhn j hj) (hhL j hj) u A A₀ g₀ hu hub hA hA₀ hinit hg₀ hcl

/-- **The Itô setting of every parameter** on a stretch whose stop stays in `stretchF` (`itoSetup_of_goodSet` with
`isUnit_of_goodSet`). -/
theorem itoSetup_of_stretchF (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E ℓ ℓin μ δ A' : ℝ} (hR : 0 < M8.radius ℓin) (hA : A' < 2) (hre : |√(M8.finTime ℓ) * E| ≤ A')
    (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin) (hE : (√(M8.finTime ℓ) * E) ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary (√(M8.finTime ℓ) * E) * mscBoundary (√(M8.finTime ℓ) * E))⁻¹ - 1 / 2‖)
    (hμδ : 2 * μ < δ) (hμ : μ ≤ 1 / 4) {n : ℕ} {sa sb : ℝ≥0} (hab : sa ≤ sb) (hs : M8.startTime ℓin ≤ sa)
    (hb1 : (sb : ℝ) ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω}
    {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hBr : IsBrownianFamily P ℱ W)
    (hWc : ∀ ω i, Continuous fun t => W i t ω) {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    (hσ : MeasureTheory.IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσb : ∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb)
    (hH0 : Measurable[ℱ sa] (H' sa)) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H' t))
    (hHerm : ∀ t ω, (H' t ω).IsHermitian) (hHc : ∀ ω, Continuous fun t => H' t ω)
    (hform : ∀ t ω, H' t ω = H' sa ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hη : 0 < M8.eta ℓ j) (hη1 : M8.eta ℓ j ≤ 1) :
    QD.Lib.M8Stretch.ItoSetup P ℱ W (walkMatrix c Λ) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ sa sb σ H'
      (branchProc c sa sb ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ H') :=
  itoSetup_of_goodSet hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hμδ hab hb1
    (isUnit_of_goodSet hstab hc0 hc1 hbox hc hdeg hM hA hre hη hη1 hLA hμ hs hb1) hBr hWc hσ hσb hH0 hHm hHerm hHc
    hform fun ω t h1 h2 => mem_stretchF.1 (hlive ω t h1 h2) j hj

end QD.M8Square
