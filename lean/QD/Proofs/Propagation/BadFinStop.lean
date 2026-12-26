module

public import QD.Proofs.Propagation.Strict
public import QD.Proofs.Propagation.Frame

/-!
# Proposition 11.1, Step 3: `σ = s_fin` from the step past each contact time

Source: ("Consequently every inequality that could cause an exit is strict ... continuity ... give
the assertion through `s_fin`"). The assembly has, along a path off the patch set, the tracked estimates up to the common stop
`σ = exitNN s_J s_fin (stateFrom s_J H) F` (`exists_commonStop`, with `F` the set of the common stop). At a contact time
`t < s_fin` up to which the state stays in `F` we have `t ≤ σ` (`le_exitNN`), hence `Tracked` up to `t` (`Tracked.mono`); the
step past `t` (`hcontact`: the state stays in `F` on `𝓝[≥] t`) then gives `σ = s_fin` by `exitNN_eq_of_eventually`
(`exitNN_eq_sF_of_contact`).
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J R R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T T' : ℝ≥0}

/-- Tracked up to `T'` gives tracked up to every `T ≤ T'`. -/
lemma Tracked.mono {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T' sF H) (h : T ≤ T') :
    Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H :=
  ⟨fun t h1 h2 => hT.1 t h1 (h2.trans h),
    fun k sa sb h1 h2 h3 h4 s₁ s₂ a b c d => hT.2.1 k sa sb h1 h2 h3 h4 s₁ s₂ a b c (d.trans h),
    fun t h1 h2 => hT.2.2.1 t h1 (h2.trans h),
    fun ε a b c t h1 h2 => hT.2.2.2.1 ε a b c t h1 (h2.trans h),
    fun t h1 h2 => hT.2.2.2.2.1 t h1 (h2.trans h),
    fun t h1 h2 => hT.2.2.2.2.2 t h1 (h2.trans h)⟩

/-- **`σ = s_fin`**, from the tracked estimates up to the exit and the step past each contact time before `s_fin`. -/
theorem exitNN_eq_sF_of_contact {Ω : Type} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    {F : Set (State (Λ × Fin M))} (hs : sJ ≤ sF) (hF : IsClosed F) (hcont : Continuous fun t => H t ω)
    (hstart : state sJ H sJ ω ∈ F)
    (hTr : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ (exitNN sJ sF (stateFrom sJ H) F ω) sF
      fun t => H t ω)
    (hcontact : ∀ t : ℝ≥0, sJ ≤ t → t < sF →
      Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ t sF (fun u => H u ω) →
      ∀ᶠ u in 𝓝[≥] t, pathState sJ u (fun u => H u ω) ∈ F) :
    exitNN sJ sF (stateFrom sJ H) F ω = sF := by
  have hc : ContinuousOn (fun u => stateFrom sJ H u ω) (Icc sJ sF) :=
    (continuous_state (sJ := sJ) hcont).continuousOn.congr fun u hu => stateFrom_of_le hu.1 ω
  have h0 : stateFrom sJ H sJ ω ∈ F := by rw [stateFrom_of_le le_rfl]; exact hstart
  refine exitNN_eq_of_eventually hs hF hc h0 fun t ht hlt hall => ?_
  have hle : t ≤ exitNN sJ sF (stateFrom sJ H) F ω := le_exitNN hs hlt.le hall
  filter_upwards [hcontact t ht hlt (hTr.mono hle), self_mem_nhdsWithin] with u hu hu'
  rw [stateFrom_of_le (ht.trans hu') ω]
  exact hu

end QD.Propagation
