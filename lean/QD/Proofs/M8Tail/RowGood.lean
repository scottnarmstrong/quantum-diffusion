module

public import QD.Proofs.M8Tail.RowStretches
public import QD.Proofs.M8Tail.Step1Jump
public import QD.Proofs.M8Tail.RowLive
public import QD.Lib.UpperUniqueHermitian

/-!
# Tools for one good sample (proof of Lemma 13.9), plan item (P3')

"… the path has not been stopped strictly earlier", "By (13.18) … the jumps of `X⁺` at the corrections …".
`StretchAt` is the almost-sure part of `StretchConcl` at one sample (`StretchConcl.ae`). `good_stretch`: if the states of a
stretch stay in `F` up to its end, then `τ = T` and the almost-sure clauses hold on all of `[c, T]`. `clause_twoRes`: the
resolvent clause identifies `𝒳(G₁, G₂)`. `exists_upper_of_live`, `live_ref_weight`: an upper solution at a live state, and the
reference weight `(2R²)⁻¹ ≤ Im g_r ≤ R² + 1` (`live_weight`). `jump_bound`: `jump_op` for a change that is either zero or bounded.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The almost-sure part of `StretchConcl` at one sample. -/
def StretchAt {Ω : Type} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ) (c : ℝ≥0)
    (Hc Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (F : Set (LiveState Λ M)) (f : Λ → ℂ) (gd : Ω → Λ → ℂ) (s' : ℝ)
    (tr : Bool) (τ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Nd : ℝ≥0 → Ω → Λ → ℂ) (ω : Ω) :
    Prop :=
  stretchState S W c Hc Hr c ω ∈ F →
    ContinuousOn (fun t => Matrix.of.symm (opM tr (twoRes (G₁ t ω) (G₂ t ω)))) (Set.Icc c (τ ω)) ∧
    ∀ t, c ≤ t → t ≤ τ ω → stretchState S W c Hc Hr t ω ∈ F ∧
      (∀ g, IsUpperSolution (stretchState S W c Hc Hr t ω).2.1 S t z g →
        G₁ t ω = shiftedResolvent (stretchState S W c Hc Hr t ω).2.1 S t z g ∧
        G₂ t ω = (shiftedResolvent (stretchState S W c Hc Hr t ω).2.1 S t z g)ᴴ) ∧
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm
        (M3.pairDriftOn S r.toNNReal (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) Finset.univ)) volume c t ∧
      opM tr (twoRes (G₁ t ω) (G₂ t ω)) *ᵥ (f + (s' - t) • gd ω) =
        opM tr (twoRes (G₁ c ω) (G₂ c ω)) *ᵥ (f + (s' - c) • gd ω) + Nd t ω +
          timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ
            (f + (s' - s) • gd ω) - opM tr (twoRes (G₁ s ω) (G₂ s ω)) *ᵥ gd ω) c t

lemma StretchConcl.ae {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ} {c T : ℝ≥0}
    {Hc Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {F : Set (LiveState Λ M)} {f : Λ → ℂ} {gd : Ω → Λ → ℂ} {s' : ℝ}
    {tr : Bool} {τ : Ω → ℝ≥0} {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Nd : ℝ≥0 → Ω → Λ → ℂ}
    (h : StretchConcl P ℱ W S z c T Hc Hr F f gd s' tr τ G₁ G₂ Nd) :
    ∀ᵐ ω ∂P, StretchAt W S z c Hc Hr F f gd s' tr τ G₁ G₂ Nd ω :=
  h.2.2.2.2.2.2

/-- **A stretch whose states stay live runs to its end.** -/
theorem good_stretch {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ} {c T : ℝ≥0}
    {Hc Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {F : Set (LiveState Λ M)} {f : Λ → ℂ} {gd : Ω → Λ → ℂ} {s' : ℝ}
    {tr : Bool} {τ : Ω → ℝ≥0} {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Nd : ℝ≥0 → Ω → Λ → ℂ}
    (h : StretchConcl P ℱ W S z c T Hc Hr F f gd s' tr τ G₁ G₂ Nd) {ω : Ω}
    (hω : StretchAt W S z c Hc Hr F f gd s' tr τ G₁ G₂ Nd ω) (hcT : c ≤ T)
    (hlive : ∀ r, c ≤ r → r ≤ T → stretchState S W c Hc Hr r ω ∈ F) :
    stretchState S W c Hc Hr c ω ∈ F ∧ τ ω = T ∧ (StretchAt W S z c Hc Hr F f gd s' tr τ G₁ G₂ Nd ω) := by
  obtain ⟨-, hτb, -, hexit, -⟩ := h
  have hA := hlive c le_rfl hcT
  exact ⟨hA, le_antisymm (hτb ω).2 (hexit ω hA T le_rfl hlive), hω⟩

/-- The resolvent clause identifies the two-resolvent matrix. -/
lemma clause_twoRes {S : Matrix Λ Λ ℝ} {z : ℂ} {t : ℝ} {H G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcl : ∀ g, IsUpperSolution H S t z g → G₁ = shiftedResolvent H S t z g ∧ G₂ = (shiftedResolvent H S t z g)ᴴ)
    {g : Λ → ℂ} (hg : IsUpperSolution H S t z g) :
    twoRes G₁ G₂ = twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ := by
  obtain ⟨h1, h2⟩ := hcl g hg
  rw [h1, h2]

/-- A live state has an upper solution. -/
lemma exists_upper_of_live {S : Matrix Λ Λ ℝ} {z m : ℂ} (hz : 0 < z.im) {tr R ε₂ υ b B t₀ t₁ : ℝ}
    {p : LiveState Λ M} (hp : p ∈ liveSet S z m tr R ε₂ υ b B t₀ t₁) : ∃ g, IsUpperSolution p.2.1 S p.1 z g := by
  obtain ⟨-, g, G, J, K, gr, Gr, hlive⟩ := hp
  exact ⟨g, (hlive.spec hz).2.2.2.2.1⟩

/-- The time of a live state lies in its window. -/
lemma time_of_live {S : Matrix Λ Λ ℝ} {z m : ℂ} {tr R ε₂ υ b B t₀ t₁ : ℝ} {p : LiveState Λ M}
    (hp : p ∈ liveSet S z m tr R ε₂ υ b B t₀ t₁) : p.1 ∈ Set.Icc t₀ t₁ :=
  hp.1

/-- **The reference weight at a live state.** -/
lemma live_ref_weight (hM : 0 < M) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {z m : ℂ}
    (hz : 0 < z.im) {tr R ε₂ υ b B t₀ t₁ : ℝ} (hR : 0 < R) (hb : b ≤ (R ^ 2)⁻¹ / 6) {p : LiveState Λ M}
    (hp : p ∈ liveSet (walkMatrix cf Λ) z m tr R ε₂ υ b B t₀ t₁) (hH : p.2.2.IsHermitian) (htr0 : 0 ≤ tr)
    (htr1 : tr ≤ 1) {gr : Λ → ℂ} (hgr : IsUpperSolution p.2.2 (walkMatrix cf Λ) tr z gr) (x : Λ) :
    (R ^ 2)⁻¹ / 2 ≤ (gr x).im ∧ (gr x).im ≤ R ^ 2 + 1 := by
  obtain ⟨-, g, G, J, K, gr', Gr, hlive⟩ := hp
  obtain ⟨-, -, -, -, -, hup, -⟩ := hlive.spec hz
  obtain rfl : gr' = gr := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hcf hdeg htr0 htr1 hup hgr
  obtain ⟨h1, h2, -⟩ := live_weight hR hb hlive.imLow hlive.imUp hlive.close x
  exact ⟨h1, h2⟩

/-- **A jump that is either zero or bounded**, in either orientation. -/
lemma jump_bound {σ : Type*} [Fintype σ] [Nonempty σ] (Yr Yl : Matrix σ σ ℂ) (tr : Bool) {J K d : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (h : Yr = Yl ∨ (normInfInf (Yr - Yl) ≤ J ∧ normOneOne (Yr - Yl) ≤ J)) {v : σ → ℂ} (hv : ∀ x, ‖v x‖ ≤ K)
    {w : σ → ℝ} (hd : 0 < d) (hw : ∀ y, d ≤ w y) (y : σ) :
    ‖((opM tr Yr - opM tr Yl) *ᵥ v) y‖ ≤ J * K / d * w y := by
  rcases h with rfl | ⟨h1, h2⟩
  · simp only [sub_self, Matrix.zero_mulVec, Pi.zero_apply, norm_zero]
    have := (hd.trans_le (hw y)).le
    positivity
  · rw [← opM_sub]
    exact jump_op _ tr h1 h2 hK hv hd hw y

end QD.M8Tail
