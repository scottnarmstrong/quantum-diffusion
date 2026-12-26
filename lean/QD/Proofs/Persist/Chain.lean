module

public import QD.Proofs.Persist.PieceIto
public import QD.Proofs.Persist.Version
public import QD.Proofs.Persist.TestIto
public import QD.Proofs.Persist.TestTail
public import QD.Lib.Lattice

/-!
# Persistence: one test on one piece, from the input to the tail bound

Proposition 8.11 ((8.32)) and (Step 4), for one test `φ(ori G, p)` on one piece
`[a, b]` between corrections. The chain `piece_ito` → `form_of_version` → `test_ito` → `test_tail`, stated for the input
`H_t = H_a + ∑ (W_ι(t) - W_ι(a)) V_ι` and a trace field `g` with the live condition up to `σ`: given the drift bound
`D ≤ Ξ (c_f r + e)` (`D` the Itô drift of the test) and the variance bound `(Ξ)² v` of the noise strictly before `σ`, outside
an event of conditional probability at most `2 exp(-x²/(16V))` the test satisfies the damped comparison at every `t ≤ σ` of the
piece. Everything is stated with the resolvent of the input itself (the progressive versions are internal).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One test on one piece**: the chain from Lemma 6.1 to the tail bound. -/
theorem piece_test (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt) (hMax : QD.M2Maximal.Stmt)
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
      fderiv ℝ φ (oriL adj (G s ω), p ω) (oriL adj (resolventDrift S s (G s ω)), 0) +
          (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (oriL adj (G s ω), p ω) (oriL adj (resolventNoise S s (G s ω) ι), 0)
            (oriL adj (resolventNoise S s (G s ω) ι), 0) ≤
        cn ω * ξ s * (cf * r s + e s)) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      ∑ ι, fderiv ℝ φ (oriL adj (G s ω), p ω) (oriL adj (resolventNoise S s (G s ω) ι), 0) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
        X a ω + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < X t ω}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S Hp G live X hlive hmem hDle hvar
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨H₀, g₀, hH₀, hg₀, heq, NG, hNG, hform⟩ :=
    piece_ito hM2 hc0 hc1 ha₀ hab₀ hb₀ hcube hc hdeg hM hzre hzim hzim1 hW hab hb1 hσ hHs hHerm (gp := gp) hlive
  -- the resolvent of the versions
  let Gv : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z (g₀ t ω)
  have hGv : ∀ᵐ ω ∂P, ∀ t, live t ω → Gv t ω = G t ω := by
    filter_upwards [heq] with ω hω t ht
    obtain ⟨h1, h2⟩ := hω t ht
    simp only [Gv, h1, h2]
    rfl
  have hformv := form_of_version hGv hform
  have hmemv : ∀ᵐ ω ∂P, ∀ t, live t ω → (oriL adj (Gv t ω), p ω) ∈ U := by
    filter_upwards [hGv, hmem] with ω h1 h2 t ht
    rw [h1 t ht]
    exact h2 t ht
  obtain ⟨N, hN, hX⟩ := test_ito hIto hWc ha0 hσ hH₀ hg₀ adj hU hφ hp hNG hformv hmemv
  -- the drift of the test, for the input itself
  let D : ℝ≥0 → Ω → ℝ := fun s ω =>
    fderiv ℝ φ (oriL adj (G s ω), p ω) (oriL adj (resolventDrift S s (G s ω)), 0) +
      (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (oriL adj (G s ω), p ω) (oriL adj (resolventNoise S s (G s ω) ι), 0)
        (oriL adj (resolventNoise S s (G s ω) ι), 0)
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ σ ω →
      X t ω = X a ω + N t ω + timeIntegral (fun s => D s ω) a t := by
    filter_upwards [hGv, hX] with ω hG hXω t h1 h2 h3
    have ht : live t ω := ⟨h1, h2, h3⟩
    have ha : live a ω := ⟨le_rfl, hab, (WithTop.coe_le_coe.2 h1).trans h3⟩
    have hint : timeIntegral (fun s => fderiv ℝ φ (oriL adj (Gv s ω), p ω) (oriL adj (resolventDrift S s (Gv s ω)), 0) +
        (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (oriL adj (Gv s ω), p ω)
          (oriL adj (resolventNoise S s (Gv s ω) ι), 0) (oriL adj (resolventNoise S s (Gv s ω) ι), 0)) a t =
        timeIntegral (fun s => D s ω) a t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hs
      have hs0 : (0 : ℝ) ≤ s := a.2.trans hs.1
      have hl1 : a ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.1
      have hl2 : s.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.2
      have hl : live s.toNNReal ω := ⟨hl1, hl2.trans h2, (WithTop.coe_le_coe.2 hl2).trans h3⟩
      simp only [D, hG _ hl]
    have h := hXω t ht
    have e1 : Gv t ω = G t ω := hG t ht
    have e2 : Gv a ω = G a ω := hG a ha
    simp only [Gv] at e1 e2
    rw [hint, e1, e2] at h
    exact h
  have hβ0 : ∀ᵐ ω ∂P, ∀ i (s : ℝ≥0), σ ω < (s : WithTop ℝ≥0) →
      {ω' | live s ω'}.indicator
        (fun ω' => fderiv ℝ φ (oriL adj (Gv s ω'), p ω') (oriL adj (resolventNoise S s (Gv s ω') i), 0)) ω = 0 := by
    refine Filter.Eventually.of_forall fun ω i s hs => Set.indicator_of_notMem ?_ _
    exact fun hl => (not_le.2 hs) hl.2.2
  have hDle' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      D s ω ≤ cn ω * ξ s * (cf * r s + e s) := hDle
  have hvar' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      ∑ i, ({ω' | live s ω'}.indicator
        (fun ω' => fderiv ℝ φ (oriL adj (Gv s ω'), p ω') (oriL adj (resolventNoise S s (Gv s ω') i), 0)) ω) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s := by
    filter_upwards [hGv, hvar] with ω hG hv' s h1 h2 h3
    have hl : live s ω := ⟨h1, h2, h3.le⟩
    simp only [Set.indicator_of_mem (show ω ∈ {ω' | live s ω'} from hl), hG s hl]
    exact hv' s h1 h2 h3
  exact test_tail hMax hEx hWc hσ hab hN hβ0 hdec hcn hcn0 hξ0 hr0 hr hrate hcf he hDle' hv hv0 hV hV0 hvar' hx0 hx hA

end QD.Persist
