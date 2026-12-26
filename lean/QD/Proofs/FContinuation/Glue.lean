module

public import QD.Proofs.FContinuation.Interval
public import QD.Proofs.FContinuation.Hyp
public import QD.Proofs.FContinuation.RangeSet

/-!
# Proposition 11.5: the stop of one doubling interval with the conditions of the statement

On a doubling interval `[s_a, s_b]` the condition of the stop is the closed set
`okSet` (conditions read on the selected trace fields, tests read with the final time `s_b`, `isClosed_okSet`). On the event,
before `s_b` the tests of the statement (final time `s_fin`) are those read with `s_b` (`doublingStart_eq_of_lt`), and at
`s_b = s_fin` they agree trivially; so the hypotheses of the statement (through `okFC_of_hyp`) feed `exists_intervalStop`.
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal

namespace QD.FContinuation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Along a doubling interval with `h_a < h_b` (or a single point) the boxes read with the final time `s_b` do not change. -/
lemma doublingStart_const {η sJ sa sb sF : ℝ} {k : ℕ} (hJ0 : 0 < heightLength (1 - sJ) η) (hpos : 0 < 1 - sF + η)
    (hab : sa ≤ sb) (hsb : sb ≤ sF)
    (hak : heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η)
    (hbm : heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η)) :
    ∀ u, sa ≤ u → u ≤ sb →
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - u) η) =
        M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - sa) η) := by
  intro u hu1 hu2
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hposb : 0 < 1 - sb + η := by linarith
    have hlt' : heightLength (1 - sa) η < heightLength (1 - sb) η := heightLength_lt hlt hposb
    have hb2 : heightLength (1 - sb) η ≤ 2 * heightLength (1 - sa) η := hbm ▸ min_le_left _ _
    rw [doublingStart_closed hJ0 hak hlt' hb2 (heightLength_le hu1 (by linarith)),
      doublingStart_closed hJ0 hak hlt' hb2 le_rfl]
  · have e : u = sa := le_antisymm (heq ▸ hu2) hu1
    rw [e]

/-- **The stop of one doubling interval, with the conditions of the statement.** `hok` is the condition of the stop at the times
up to `σ` on the event, for every final time `s_b'` at which the boxes agree with those of `s_fin` (`okFC_of_hyp`). -/
theorem exists_intervalStop_ok (hstab : QD.Stability.Stmt) (hex : QD.ExitStopping.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {n : ℕ} {J η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ) (hε : 2 * ε₂ < δ) (hε0 : 0 < ε₂)
    {U : List ℂ}
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ ∧
      (η = 0 → z.re ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary z.re).im))
    (hU0 : η = 0 → ∀ z ∈ U, ∀ z₂ ∈ U, z = z₂)
    (𝒢 : Finpartition Λ) {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hCd : 0 < Cd) (hfur : ∀ F ∈ further, 0 < F.2)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {N : Set Ω}
    (hN : MeasurableSet N) (hN0 : P N = 0) (hW' : ∀ i t, Measurable[filt₂ P ℱ t] (W' i t))
    (hWc : ∀ ω i, Continuous fun t => W' i t ω) (hoff : ∀ ω, ω ∉ N → ∀ i t, W' i t ω = W i t ω)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ sa sb sF : ℝ≥0}
    (hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF) (hJa : sJ ≤ sa) (hab : sa ≤ sb) (hbF : sb ≤ sF)
    (hF1 : (sF : ℝ) ≤ 1) (hFη : η = 0 → (sF : ℝ) < 1) (hsmall : η = 0 → ε₂ + 2 * (1 - (sJ : ℝ)) < 1) {k : ℕ}
    (hJ0 : 0 < heightLength (1 - (sJ : ℝ)) η) (hpos : 0 < 1 - (sF : ℝ) + η)
    (hak : heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η)
    (hbm : heightLength (1 - (sb : ℝ)) η =
      min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσF : ∀ ω, σ ω ≤ sF) {B : Set Ω}
    (hok : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ sb' : ℝ,
      M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) (heightLength (1 - (t : ℝ)) η) =
        M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - sb') η) (heightLength (1 - (t : ℝ)) η) →
      okFC c n J R ε₂ η U 𝒢 sJ sb' qStar Cd further t (H' t ω) (H' sJ ω))
    (hr : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → IsRangeOne (H' t ω)) :
    (∀ ω ∈ B, ω ∉ N → σ ω < sa) ∨
    ∃ (Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (τ : Ω → ℝ≥0),
      IsStoppingTime (filt₂ P ℱ) (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) ∧
      (∀ t, sa ≤ t → Measurable[filt₂ P ℱ t] (Ht t)) ∧ Measurable[filt₂ P ℱ sa] Ht₀ ∧
      (∀ ω, Continuous fun t => Ht t ω) ∧
      (∀ t ω, Ht t ω = Ht sa ω +
        ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) ∧
      (∀ ω t, sa ≤ t → t ≤ τ ω →
        okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further t (Ht t ω) (Ht₀ ω) ∧ IsRangeOne (Ht t ω)) ∧
      (∀ ω ∈ B, ω ∉ N → sa ≤ σ ω →
        τ ω = min (σ ω) sb ∧ Ht₀ ω = H' sJ ω ∧ ∀ t, sJ ≤ t → t ≤ sF → Ht t ω = H' t ω) := by
  have habR : (sa : ℝ) ≤ sb := hab
  have hbFR : (sb : ℝ) ≤ sF := hbF
  have hJaR : (sJ : ℝ) ≤ sa := hJa
  have hclosed := isClosed_okSet (M := M) hstab hc0 hc1 hbox hc hdeg hM (n := n) (J := J) hR hη hδ hε hε0 hU hU0 𝒢
    (sJ := sJ) (sa := sa) (sb := sb) (qStar := qStar) hCd hfur sJ.2 hJa (hbFR.trans hF1)
    (fun h0 => hbFR.trans_lt (hFη h0)) hsmall (doublingStart_const hJ0 hpos habR hbFR hak hbm)
  have hmem : ∀ ω ∈ B, ω ∉ N → sa ≤ σ ω → ∀ t, sa ≤ t → t ≤ min (σ ω) sb → (t < sb ∨ sb = sF) →
      ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ), (H' sJ ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        okSet (M := M) c n J R ε₂ η U 𝒢 sJ sa sb qStar Cd further ∩ rangeSet Λ M := by
    intro ω hωB _ _ t hat htm hor
    have htσ : t ≤ σ ω := htm.trans (min_le_left _ _)
    have htb : t ≤ sb := htm.trans (min_le_right _ _)
    refine ⟨⟨hat, htb, hok ω hωB t (hJa.trans hat) htσ sb ?_⟩, hr ω hωB t (hJa.trans hat) htσ⟩
    rcases hor with hlt | heq
    · exact doublingStart_eq_of_lt hJ0 hpos hbFR hat hlt hak hbm
    · rw [heq]
  rcases exists_intervalStop hex hN hN0 hW' hWc hoff hBI hJa hab
      (lt_or_eq_final hJ0 hpos (habR.trans hbFR) hbFR hak hbm |>.imp (fun h => h) fun h => NNReal.coe_injective h)
      hσ hσF (hclosed.inter isClosed_rangeSet) hmem with h | ⟨Ht, Ht₀, τ, hτ, hτab, hHm, hH₀m, hHc, hfor, hin, hev⟩
  · exact Or.inl h
  · exact Or.inr ⟨Ht, Ht₀, τ, hτ, hτab, hHm, hH₀m, hHc, hfor, fun ω t h1 h2 => ⟨(hin ω t h1 h2).1.2.2, (hin ω t h1 h2).2⟩, hev⟩

end QD.FContinuation
