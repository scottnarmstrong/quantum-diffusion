module

public import QD.Proofs.Propagation.TrackedFacts
public import QD.Proofs.Propagation.ChainSame

/-!
# Proposition 11.1, Step 1: the equal-sign continuation error along a tracked path

proof of Proposition 11.1. The chain clause (D) of Proposition 5.9 (equal signs, upper parameters) along the
doubling times, with the steps of Proposition 11.5 (b) and the distances of the common stop (`QD.Propagation.chain_same`):
for `s_J ≤ x ≤ y ≤ T` the continuation from `x` to `y` exists and the continuation error is at most
`C (2^{0.2} h(x)^{-0.2}) / (1 - 2^{-0.2})`. The constants `R₀`, `C` are those of Proposition 5.9.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

/-- The radius `R₀` of Proposition 5.9 (opposite and equal signs). -/
noncomputable def contR0 (hy : Hyps) (B : Base) : ℝ :=
  (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose

/-- The constant `C` of Proposition 5.9. -/
noncomputable def contC (hy : Hyps) (B : Base) : ℝ :=
  (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose

lemma contR0_pos (hy : Hyps) (B : Base) : 0 < contR0 hy B :=
  (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.1

lemma contC_pos (hy : Hyps) (B : Base) : 0 < contC hy B :=
  (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.2.1

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The pair `X_t(z₁, z₂)` of the canonical branches, at a real time. -/
noncomputable def pairSame (c : Cond) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (t : ℝ) :
    Matrix Λ Λ ℂ :=
  twoRes (resOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₁) (resOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₂)

/-- **The equal-sign continuation error from `x` at `y`** along a tracked path. -/
theorem cont_same (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hJT : sJ ≤ T) (hTF : T ≤ sF)
    (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {x y : ℝ} (hx : (sJ : ℝ) ≤ x) (hxy : x ≤ y) (hyT : y ≤ T) :
    IsUnit (1 - ((y - x : ℝ) : ℂ) • (pairSame c H z₁ z₂ x * cplx (walkMatrix c Λ))) ∧
      distSame (1 - y) η (pairSame c H z₁ z₂ y) (continuation (walkMatrix c Λ) (y - x) (pairSame c H z₁ z₂ x)) ≤
        contC hy B * (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - x) η ^ (-(0.2 : ℝ))) /
          (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) := by
  obtain ⟨-, -, hall⟩ := (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec
  have hEq := (hall Λ hst.isBox c hst.hc hst.hdeg 𝒢).2 z₁.re z₂.re η (hst.re z₁ hz₁) (hst.re z₂ hz₂)
    hst.eta_nonneg hst.eta_le_one true
  simp only [ite_true] at hEq
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl (hst.im_eq z₁ hz₁).symm
  have e₂ : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl (hst.im_eq z₂ hz₂).symm
  obtain ⟨-, hD⟩ := hEq
  have hT1 : (T : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hTF).trans hst.sF_le_one
  have hTη : 0 < η + (1 - (T : ℝ)) := by
    have h := hst.pos_of_le (NNReal.coe_le_coe.2 hTF)
    linarith only [h]
  have hF : 0 < 1 - (sF : ℝ) + η := hst.pos_of_le le_rfl
  have hC := contC_pos hy B
  have key := chain_same (walkMatrix c Λ) (fun t => walkKernel (walkMatrix c Λ) t
    (if 0 < η then scStieltjes ⟨z₁.re, η⟩ else mscBoundary z₁.re)
    (if 0 < η then scStieltjes ⟨z₂.re, η⟩ else mscBoundary z₂.re)) hD hC.le (pairSame c H z₁ z₂)
    (sJ := sJ) (σ := T) (ε := εd) (c := 1) (p := 0.2)
  refine key sJ.2 hT1 hTη zero_le_one (by norm_num) ?_ ?_ hεR (fun k => by rw [one_mul]; exact hβ k) x y hx hxy hyT
  · intro k a b hka hab hbk hbT
    obtain ⟨hstp, hh, ha0⟩ := tracked_step rfl hT hF hJT hTF hka hab hbk hbT
    obtain ⟨a, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = a := ⟨a.toNNReal, Real.coe_toNNReal a (ha0)⟩
    obtain ⟨b, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = b := ⟨b.toNNReal, Real.coe_toNNReal b ((NNReal.coe_nonneg a).trans hab)⟩
    simp only [Real.toNNReal_coe] at hstp hh
    obtain ⟨-, hUs, hsame, -⟩ := hstp.2 z₁ hz₁ z₂ hz₂
    simp only [pairSame, Real.toNNReal_coe]
    refine ⟨hUs, ?_⟩
    rw [one_mul, ← hh]
    exact hsame
  · intro t ht1 ht2
    obtain ⟨t, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal t ((NNReal.coe_nonneg sJ).trans ht1)⟩
    have ht1' : sJ ≤ t := NNReal.coe_le_coe.1 ht1
    have ht2' : t ≤ T := NNReal.coe_le_coe.1 ht2
    obtain ⟨-, -, g, _, eg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (ht2'.trans hTF) (hT.1 t ht1' ht2')
    have hd := hQ.2.2.2.2.2.1 z₁ hz₁ z₂ hz₂
    rw [eg z₁ hz₁, eg z₂ hz₂] at hd
    simp only [pairSame, Real.toNNReal_coe]
    have hm₁ : mscOf z₁ = if 0 < η then scStieltjes ⟨z₁.re, η⟩ else mscBoundary z₁.re := by
      rw [mscOf, e₁, hst.im_eq z₁ hz₁]
    have hm₂ : mscOf z₂ = if 0 < η then scStieltjes ⟨z₂.re, η⟩ else mscBoundary z₂.re := by
      rw [mscOf, e₂, hst.im_eq z₂ hz₂]
    rw [hm₁, hm₂] at hd
    exact hd

end QD.Propagation
