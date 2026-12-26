module

public import QD.Proofs.Persist.Chain
public import QD.Proofs.Persist.Partial

/-!
# Persistence: one test on one piece, with the derivatives of the drift lemmas

Proposition 8.11. The drift lemmas Lemma 8.17, Lemma 8.19, Lemma 8.20 state the Itô drift and
bracket of a test through the derivatives of `Z ↦ φ(Z, p)` at the oriented resolvent; `QD.Persist.piece_test` takes those of `φ`
in the directions `(v, 0)`. By `Partial` they agree, so `piece_test'` is `piece_test` with the hypotheses in the lemmas' form.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace QD.Persist

variable {E Pm : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Pm] [NormedSpace ℝ Pm]

/-- The Itô drift through the partial function. -/
lemma drift_partial {κ : Type*} [Fintype κ] {φ : E × Pm → ℝ} {Z : E} {p : Pm} (hφ : ContDiffAt ℝ 2 φ (Z, p)) (D : E)
    (Nf : κ → E) :
    fderiv ℝ φ (Z, p) (D, 0) + (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (Z, p) (Nf ι, 0) (Nf ι, 0) =
      fderiv ℝ (fun Z' => φ (Z', p)) Z D +
        (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z' => φ (Z', p)) Z (Nf ι) (Nf ι) := by
  rw [fderiv_partial_apply (hφ.differentiableAt (by norm_num)), smul_eq_mul]
  simp only [fderiv_fderiv_partial_apply hφ]

/-- The Itô bracket through the partial function. -/
lemma bracket_partial {κ : Type*} [Fintype κ] {φ : E × Pm → ℝ} {Z : E} {p : Pm} (hφ : DifferentiableAt ℝ φ (Z, p))
    (Nf : κ → E) :
    ∑ ι, fderiv ℝ φ (Z, p) (Nf ι, 0) ^ 2 = ∑ ι, fderiv ℝ (fun Z' => φ (Z', p)) Z (Nf ι) ^ 2 := by
  simp only [fderiv_partial_apply hφ]

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One test on one piece**, with the drift and the bracket of the partial function `Z ↦ φ(Z, p)`. -/
theorem piece_test' (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt) (hMax : QD.M2Maximal.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ}
    (ha₀ : -2 < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {z : ℂ} (hzre : z.re ∈ Set.Icc a₀ b₀)
    (hzim : 0 ≤ z.im) (hzim1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {a b : ℝ≥0} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : (b : ℝ) ≤ 1) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    {Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHs : Measurable[ℱ a] Hs) (hHerm : ∀ ω, (Hs ω).IsHermitian)
    {gp : ℝ≥0 → Ω → Λ → ℂ} (adj : Bool)
    {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {U : Set (((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm)} {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) {p : Ω → Pm} (hp : @StronglyMeasurable _ _ _ (ℱ a) p)
    {ξ r e v : ℝ → ℝ} {cf V x : ℝ} {cn : Ω → ℝ} (hcn : Measurable[ℱ a] cn) (hcn0 : ∀ ω, 0 < cn ω)
    (hξ0 : ∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) (hr0 : ∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) (hr : ContinuousOn r (Icc (a : ℝ) b))
    (hrate : ∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁))
    (hcf : 0 ≤ cf) (he : IntervalIntegrable e volume a b)
    (hv : IntervalIntegrable v volume a b) (hv0 : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) (hV : ∫ s in (a : ℝ)..b, v s ≤ V)
    (hV0 : 0 < V) (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    let S := walkMatrix c Λ
    let Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      Hs ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hp t ω) S t z (gp t ω)
    let live : ℝ≥0 → Ω → Prop := fun t ω => a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω
    let X : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (G t ω), p ω)
    (∀ᵐ ω ∂P, ∀ t, live t ω → LiveOK S z (Hp t ω) t (gp t ω)) →
    (∀ᵐ ω ∂P, ∀ t, live t ω → (oriL adj (G t ω), p ω) ∈ U) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventDrift S s (G s ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G s ω))
            (oriL adj (resolventNoise S s (G s ω) ι)) (oriL adj (resolventNoise S s (G s ω) ι)) ≤
        cn ω * ξ s * (cf * r s + e s)) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventNoise S s (G s ω) ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
        X a ω + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < X t ω}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S Hp G live X hlive hmem hDle hvar
  have hat : ∀ ω t, live t ω → (oriL adj (G t ω), p ω) ∈ U → ContDiffAt ℝ 2 φ (oriL adj (G t ω), p ω) :=
    fun ω t _ hU' => hφ.contDiffAt (hU.mem_nhds hU')
  refine piece_test hM2 hIto hMax hEx hc0 hc1 ha₀ hab₀ hb₀ hcube hc hdeg hM hzre hzim hzim1 hW ha0 hab hb1 hσ hHs
    hHerm adj hU hφ hp hcn hcn0 hξ0 hr0 hr hrate hcf he hv hv0 hV hV0 hx0 hx hA hlive hmem ?_ ?_
  · filter_upwards [hmem, hDle] with ω hm hd s h1 h2 h3
    have hl : live s ω := ⟨h1.le, h2.le, h3.le⟩
    rw [drift_partial (hat ω s hl (hm s hl))]
    exact hd s h1 h2 h3
  · filter_upwards [hmem, hvar] with ω hm hd s h1 h2 h3
    have hl : live s ω := ⟨h1, h2, h3.le⟩
    rw [bracket_partial ((hat ω s hl (hm s hl)).differentiableAt (by norm_num))]
    exact hd s h1 h2 h3

end QD.Persist
