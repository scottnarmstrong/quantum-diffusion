module

public import QD.Proofs.M8Tail.StretchIto
public import QD.Proofs.M8Tail.Delta
public import QD.Proofs.M8Tail.RowGlue

/-!
# `stretch_ito` on every stretch (proof of Lemma 13.9), plan item (P1)

"Along the continuous stretches the pair `X` solves … with `u_s = f + (s' - s)SX̄_{s'}f`." `StretchConcl` is the conclusion of
`stretch_ito` for given outputs `(τ, G₁, G₂, Nd)`, so that it can be passed around. `all_stretches`: a first call on stretch `0`
with `gd = 0` gives progressive `G₁f, G₂f`; the direction `gd = 1_{A₀}·S X̄_{s'}f`, with `X̄` the continuation of
`op 𝒳(G₁f, G₂f)` at `c₀` (`dualDir`), is `ℱ₊ c₀`-measurable (`measurable_dualDir`); then `stretch_ito` is called on every stretch
`[cᵢ, cᵢ₊₁]` with this `gd`. Off `A₀` the direction is `0`, so the dual vector stays `f` there (used for the rate bound).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of `stretch_ito` for the outputs `(τ, G₁, G₂, Nd)`. -/
def StretchConcl {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ) (c T : ℝ≥0)
    (Hc Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (F : Set (LiveState Λ M)) (f : Λ → ℂ) (gd : Ω → Λ → ℂ) (s' : ℝ)
    (tr : Bool) (τ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Nd : ℝ≥0 → Ω → Λ → ℂ) : Prop :=
  let X := stretchState S W c Hc Hr
  let A := {ω | X c ω ∈ F}
  IsStoppingTime ℱ.rightCont (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, c ≤ τ ω ∧ τ ω ≤ T) ∧
    (∀ ω, ω ∉ A → τ ω = c) ∧ (∀ ω ∈ A, ∀ s, s ≤ T → (∀ r, c ≤ r → r ≤ s → X r ω ∈ F) → s ≤ τ ω) ∧
    IsStronglyProgressive ℱ.rightCont (fun t ω => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) ∧
    IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice)
      (fun ι s ω => {ω' | c < s ∧ s ≤ τ ω'}.indicator
        (fun ω' => opM tr (pairNoise S s (G₁ s ω') (G₂ s ω') ι) *ᵥ (f + (s' - s) • gd ω')) ω) Nd ∧
    ∀ᵐ ω ∂P, ω ∈ A →
      ContinuousOn (fun t => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) (Set.Icc c (τ ω)) ∧
      ∀ t, c ≤ t → t ≤ τ ω → X t ω ∈ F ∧
        (∀ g, IsUpperSolution (X t ω).2.1 S t z g →
          G₁ t ω = shiftedResolvent (X t ω).2.1 S t z g ∧ G₂ t ω = (shiftedResolvent (X t ω).2.1 S t z g)ᴴ) ∧
        IntervalIntegrable (fun r : ℝ => Matrix.of.symm
          (M3.pairDriftOn S r.toNNReal (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) Finset.univ)) volume c t ∧
        opM tr (twoRes (G₁ t ω) (G₂ t ω)) *ᵥ (f + (s' - t) • gd ω) =
          opM tr (twoRes (G₁ c ω) (G₂ c ω)) *ᵥ (f + (s' - c) • gd ω) + Nd t ω +
            timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ
              (f + (s' - s) • gd ω) - opM tr (twoRes (G₁ s ω) (G₂ s ω)) *ᵥ gd ω) c t

/-- The direction of the dual vector: `S X̄_{s'}f` on `A₀`, `0` off it. -/
noncomputable def firstDir {Ω : Type} (S : Matrix Λ Λ ℝ) (c₀ : ℝ≥0) (s' : ℝ) (tr : Bool)
    (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) (A₀ : Set Ω) : Ω → Λ → ℂ :=
  A₀.indicator (dualDir S c₀ s' (fun t ω => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) f)

lemma firstDir_of_mem {Ω : Type} {S : Matrix Λ Λ ℝ} {c₀ : ℝ≥0} {s' : ℝ} {tr : Bool}
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ} {A₀ : Set Ω} {ω : Ω} (h : ω ∈ A₀) :
    firstDir S c₀ s' tr G₁ G₂ f A₀ ω = dirOf S (opM tr (twoRes (G₁ c₀ ω) (G₂ c₀ ω))) c₀ s' f := by
  rw [firstDir, Set.indicator_of_mem h]
  rfl

lemma firstDir_of_not_mem {Ω : Type} {S : Matrix Λ Λ ℝ} {c₀ : ℝ≥0} {s' : ℝ} {tr : Bool}
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ} {A₀ : Set Ω} {ω : Ω} (h : ω ∉ A₀) :
    firstDir S c₀ s' tr G₁ G₂ f A₀ ω = 0 := by
  rw [firstDir, Set.indicator_of_notMem h]

/-- **`stretch_ito` on every stretch.** -/
theorem all_stretches (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcl : ∀ x j, cstar ≤ cd x j) (hcd : ∀ x, cd.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {z : ℂ} (hz : z.re ∈ Set.Icc a b) (hz0 : 0 < z.im) (hz1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {k : ℕ} (hk : 0 < k) {c : ℕ → ℝ≥0} (hc : ∀ i < k, c i ≤ c (i + 1)) (hck : (c k : ℝ) ≤ 1)
    {Hc : ℕ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHc : ∀ i < k, Measurable[ℱ (c i)] (Hc i)) (hHr : Measurable[ℱ (c 0)] Hr)
    (hHerm : ∀ i < k, ∀ ω, (Hc i ω).IsHermitian) {F : ℕ → Set (LiveState Λ M)} (hF : ∀ i < k, IsClosed (F i))
    (hbr : ∀ i < k, ∀ p ∈ F i, ∃ g, BranchAt (walkMatrix cd Λ) z p g) (f : Λ → ℂ) (s' : ℝ) (tr : Bool) :
    let S := walkMatrix cd Λ
    ∃ (G₁f G₂f : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (τ : ℕ → Ω → ℝ≥0)
      (G₁ G₂ : ℕ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Nd : ℕ → ℝ≥0 → Ω → Λ → ℂ),
      (∃ τf Ndf, StretchConcl P ℱ W S z (c 0) (c 1) (Hc 0) Hr (F 0) f 0 s' tr τf G₁f G₂f Ndf) ∧
      ∀ i < k, StretchConcl P ℱ W S z (c i) (c (i + 1)) (Hc i) Hr (F i) f
        (firstDir S (c 0) s' tr G₁f G₂f f {ω | stretchState S W (c 0) (Hc 0) Hr (c 0) ω ∈ F 0}) s' tr
        (τ i) (G₁ i) (G₂ i) (Nd i) := by
  intro S
  have hmono : ∀ i ≤ k, c 0 ≤ c i ∧ c i ≤ c k := chain_bounds hc
  have hle1 : ∀ i < k, (c (i + 1) : ℝ) ≤ 1 := fun i hi =>
    (NNReal.coe_le_coe.2 (hmono (i + 1) (by omega)).2).trans hck
  obtain ⟨τf, G₁f, G₂f, Ndf, hf⟩ := stretch_ito hIto hFormula hExists hRC hc0 hc1 ha hab hb hΛ cd hcl hcd hM hz hz0
    hz1 hW (hc 0 hk) (hle1 0 hk) (hHc 0 hk) hHr (hHerm 0 hk) (hF 0 hk) (hbr 0 hk) f
    (measurable_const (a := (0 : Λ → ℂ))) s' tr
  set A₀ := {ω | stretchState S W (c 0) (Hc 0) Hr (c 0) ω ∈ F 0}
  set gd := firstDir S (c 0) s' tr G₁f G₂f f A₀
  have hgd : Measurable[ℱ.rightCont (c 0)] gd := by
    have hA : MeasurableSet[ℱ (c 0)] A₀ :=
      (measurable_stretchState hW.2.2.2.1 le_rfl (hHc 0 hk) hHr)
        (hF 0 hk).measurableSet
    exact (measurable_dualDir hf.2.2.2.2.1 S (c 0) s' f).indicator (Filtration.le_rightCont ℱ (c 0) _ hA)
  have hcall : ∀ i, ∃ (τ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (Nd : ℝ≥0 → Ω → Λ → ℂ), i < k →
      StretchConcl P ℱ W S z (c i) (c (i + 1)) (Hc i) Hr (F i) f gd s' tr τ G₁ G₂ Nd := by
    intro i
    by_cases hi : i < k
    · obtain ⟨τ, G₁, G₂, Nd, h⟩ := stretch_ito hIto hFormula hExists hRC hc0 hc1 ha hab hb hΛ cd hcl hcd hM hz hz0
        hz1 hW (hc i hi) (hle1 i hi) (hHc i hi) ((hHr.mono (ℱ.mono (hmono i hi.le).1) le_rfl))
        (hHerm i hi) (hF i hi) (hbr i hi) f (hgd.mono (ℱ.rightCont.mono (hmono i hi.le).1) le_rfl) s' tr
      exact ⟨τ, G₁, G₂, Nd, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun h => absurd h hi⟩
  choose τ G₁ G₂ Nd h using hcall
  exact ⟨G₁f, G₂f, τ, G₁, G₂, Nd, ⟨τf, Ndf, hf⟩, fun i hi => h i hi⟩

end QD.M8Tail
