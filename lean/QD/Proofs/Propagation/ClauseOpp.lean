module

public import QD.Proofs.Propagation.TrackedFacts
public import QD.Proofs.Propagation.ChainOpp
public import QD.Proofs.Propagation.ContSame
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.SolvesConj

/-!
# Proposition 11.1, Step 1: the opposite-sign continuation error along a tracked path

proof of Proposition 11.1. The chain clause (C) of Proposition 5.9 (opposite signs) along the doubling times, with
the steps of Proposition 11.5 (b), the distances of the common stop and the Ward identity (5.19) of the data at
every time (`WardPairClaim`, with `G_t(z̄₂) = G_t(z₂)^*` for the lower parameter): for `s_J ≤ x ≤ y ≤ T` the continuation
from
`x` to `y` exists and the continuation error is at most `C (2^{0.2} h(x)^{-0.2}) / (1 - 2^{-0.2})`
(`QD.Propagation.chain_opp`). This holds also at a real parameter (`Δ = 0`, `s_fin < 1`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The opposite pair `X_t(z₁, z̄₂) = 𝒳(G_t(z₁), G_t(z₂)^*)` of the canonical branches, at a real time. -/
noncomputable def pairOpp (c : Cond) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (t : ℝ) :
    Matrix Λ Λ ℂ :=
  twoRes (resOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₁) (resOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₂)ᴴ

/-- The trace difference `v_t = (g_t(z₁) - g_t(z̄₂))/(2i)` of the canonical branches, at a real time. -/
noncomputable def gapOpp (c : Cond) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (t : ℝ) : Λ → ℂ :=
  traceGap (branchOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₁)
    fun x => conj (branchOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal z₂ x)

/-- A branch solves the shifted equation. -/
lemma solves_of_branch {S : Matrix Λ Λ ℝ} {Hm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch Hm S t z g) : SolvesShifted Hm S t z g := by
  rcases h with h | h
  · exact h.2.1
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h.1])
    have h' := h.2.2.1
    rwa [e] at h'

/-- The lower parameter: `G_t(z̄) = G_t(z)^*` solves the shifted equation with the conjugate trace field. -/
lemma solves_conj_lower {S : Matrix Λ Λ ℝ} {Hm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Hm.IsHermitian) {t : ℝ} {z : ℂ}
    {g : Λ → ℂ} (h : SolvesShifted Hm S t z g) :
    SolvesShifted Hm S t (conj z) (fun x => conj (g x)) ∧
      shiftedResolvent Hm S t (conj z) (fun x => conj (g x)) = (shiftedResolvent Hm S t z g)ᴴ := by
  have hres : shiftedResolvent Hm S t (conj z) (fun x => conj (g x)) = (shiftedResolvent Hm S t z g)ᴴ := by
    rw [shiftedResolvent, shiftedResolvent, ← QD.Lib.SolvesConj.shiftedArg_conjTranspose S t Hm hH,
      Matrix.conjTranspose_nonsing_inv]
  refine ⟨⟨QD.Lib.SolvesConj.shiftedArg_conjTranspose S t Hm hH z g ▸ h.1.star, fun x => ?_⟩, hres⟩
  rw [hres]
  have e := congrFun (QD.Lib.siteTraces_conjTranspose (shiftedResolvent Hm S t z g)) x
  change conj (g x) = siteTraces _ x
  rw [e, h.2 x]
  rfl

/-- **The Ward identity of the data** (5.19) for the opposite pair `(z₁, z̄₂)` (`WardPairClaim`). -/
lemma ward_opp (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Hm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Hm.IsHermitian) {z₁ z₂ : ℂ}
    {g₁ g₂ : Λ → ℂ} (h₁ : M4.IsStabilityBranch Hm (walkMatrix c Λ) t z₁ g₁)
    (h₂ : M4.IsStabilityBranch Hm (walkMatrix c Λ) t z₂ g₂) :
    WardPair (walkMatrix c Λ) (1 - t) (specGap z₁ (conj z₂)) (traceGap g₁ fun x => conj (g₂ x))
      (twoRes (shiftedResolvent Hm (walkMatrix c Λ) t z₁ g₁) (shiftedResolvent Hm (walkMatrix c Λ) t z₂ g₂)ᴴ) := by
  obtain ⟨hs₂, hres⟩ := solves_conj_lower hH (solves_of_branch h₂)
  have h := ((hward B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg t ht0 ht1).1 M hM Hm hH z₁ (conj z₂) g₁ _
    (solves_of_branch h₁) hs₂).1
  rwa [hres] at h

/-- At the parameters of `U`, `Δ` of the step of Proposition 11.5 is `specGap z₁ z̄₂` (both vanish at a real parameter). -/
lemma gap_ite (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    (if 0 < η then specGap z₁ (conj z₂) else 0) = specGap z₁ (conj z₂) := by
  rcases hst.params with ⟨h0, E, hU⟩ | ⟨hη, -, -⟩
  · rw [hU, List.mem_singleton] at hz₁ hz₂
    subst hz₁ hz₂ h0
    simp [specGap]
  · exact ite_eq_left_iff.2 fun h => absurd hη h

/-- The trace difference at the reference parameters. -/
lemma mscLowOf_eq' {z : ℂ} {η : ℝ} (hz : z.im = η) :
    mscLowOf z = if 0 < η then scStieltjes ⟨z.re, -η⟩ else conj (mscBoundary z.re) := by
  have e : (⟨z.re, -η⟩ : ℂ) = conj z := Complex.ext rfl (by simp [hz])
  simp only [mscLowOf, hz, e]

/-- **The opposite-sign continuation error from `x` at `y`** along a tracked path. -/
theorem cont_opp (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hJT : sJ ≤ T) (hTF : T ≤ sF)
    (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {x y : ℝ} (hx : (sJ : ℝ) ≤ x) (hxy : x ≤ y) (hyT : y ≤ T) :
    IsUnit (1 - ((y - x : ℝ) : ℂ) • (pairOpp c H z₁ z₂ x * cplx (walkMatrix c Λ))) ∧
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - y) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
          (gapOpp c H z₁ z₂ y) (pairOpp c H z₁ z₂ y) (gapOpp c H z₁ z₂ x)
          (continuation (walkMatrix c Λ) (y - x) (pairOpp c H z₁ z₂ x)) ≤
        ENNReal.ofReal (contC hy B) * ENNReal.ofReal (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - x) η ^ (-(0.2 : ℝ))) /
          (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) := by
  obtain ⟨-, -, hall⟩ := (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec
  obtain ⟨-, hCc⟩ := (hall Λ hst.isBox c hst.hc hst.hdeg 𝒢).1 z₁.re z₂.re η (hst.re z₁ hz₁) (hst.re z₂ hz₂)
    hst.eta_nonneg hst.eta_le_one
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl (hst.im_eq z₁ hz₁).symm
  have e₂ : (⟨z₂.re, -η⟩ : ℂ) = conj z₂ := Complex.ext rfl (by simp [hst.im_eq z₂ hz₂])
  have hm₁ := mscOf_eq (hst.im_eq z₁ hz₁)
  have hm₂ := mscLowOf_eq' (hst.im_eq z₂ hz₂)
  have hΔ : specGap z₁ (conj z₂) = specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩ := by rw [e₁, e₂]
  have hv : vStarPair (mscOf z₁) (mscLowOf z₂) = vStarPair (if 0 < η then scStieltjes ⟨z₁.re, η⟩ else
      mscBoundary z₁.re) (if 0 < η then scStieltjes ⟨z₂.re, -η⟩ else conj (mscBoundary z₂.re)) := by rw [hm₁, hm₂]
  have hT1 : (T : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hTF).trans hst.sF_le_one
  have hTη : 0 < η + (1 - (T : ℝ)) := by
    have h := hst.pos_of_le (NNReal.coe_le_coe.2 hTF)
    linarith only [h]
  have hTΔ : 0 < ‖specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩‖ + (1 - (T : ℝ)) := by
    have h1 : η ≤ ‖specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩‖ := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [specGap, re_div_two_I]
      simp only [Complex.sub_im]
      ring
    linarith only [h1, hTη]
  have hF : 0 < 1 - (sF : ℝ) + η := hst.pos_of_le le_rfl
  have hC := contC_pos hy B
  have key := chain_opp (walkMatrix c Λ) (cellAverage 𝒢) (fun t => walkKernel (walkMatrix c Λ) t
    (if 0 < η then scStieltjes ⟨z₁.re, η⟩ else mscBoundary z₁.re)
    (if 0 < η then scStieltjes ⟨z₂.re, -η⟩ else conj (mscBoundary z₂.re))) hCc (gapOpp c H z₁ z₂) (pairOpp c H z₁ z₂)
    (sJ := sJ) (σ := T) (ε := εd) (c := 1) (p := 0.2) sJ.2 hT1 hTη hTΔ zero_le_one (by norm_num) ?_ ?_ ?_ ?_ hεR
    (fun k => by rw [one_mul]; exact hβ k) x y hx hxy hyT
  · rw [hΔ, hv]
    exact key
  · obtain ⟨-, -, g, _, -, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (hJT.trans hTF) (hT.1 sJ le_rfl hJT)
    have hd := hQ.2.2.2.2.2.1 z₁ hz₁ z₂ hz₂
    have hpos := hst.pos_of_le (NNReal.coe_le_coe.2 (hJT.trans hTF))
    exact le_trans (mul_nonneg (by linarith) (norm_nonneg _)) hd
  · intro t ht1 ht2
    obtain ⟨t, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal t ((NNReal.coe_nonneg sJ).trans ht1)⟩
    have ht1' : sJ ≤ t := NNReal.coe_le_coe.1 ht1
    have ht2' : t ≤ T := NNReal.coe_le_coe.1 ht2
    obtain ⟨hH, -, g, _, eg, -, hcore, -, -⟩ := mem_stopSet_branchOf hy hst hM (ht2'.trans hTF) (hT.1 t ht1' ht2')
    have hb₁ := (hcore z₁ hz₁).1
    have hb₂ := (hcore z₂ hz₂).1
    rw [eg z₁ hz₁] at hb₁
    rw [eg z₂ hz₂] at hb₂
    have h := ward_opp hward hst hM t.2 ((NNReal.coe_le_coe.2 (ht2'.trans hTF)).trans hst.sF_le_one) hH hb₁ hb₂
    simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe]
    rw [← hΔ]
    exact h
  · intro k a b hka hab hbk hbT
    obtain ⟨hstp, hh, ha0⟩ := tracked_step rfl hT hF hJT hTF hka hab hbk hbT
    obtain ⟨a, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = a := ⟨a.toNNReal, Real.coe_toNNReal a (ha0)⟩
    obtain ⟨b, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = b := ⟨b.toNNReal, Real.coe_toNNReal b ((NNReal.coe_nonneg a).trans hab)⟩
    simp only [Real.toNNReal_coe] at hstp hh
    obtain ⟨hUo, -, -, hopp, -⟩ := hstp.2 z₁ hz₁ z₂ hz₂
    rw [gap_ite hst hz₁ hz₂] at hopp
    simp only [pairOpp, gapOpp, Real.toNNReal_coe]
    refine ⟨hUo, ?_⟩
    rw [one_mul, ← hh, ← hΔ, ← hv]
    exact hopp
  · intro t ht1 ht2
    obtain ⟨t, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal t ((NNReal.coe_nonneg sJ).trans ht1)⟩
    have ht1' : sJ ≤ t := NNReal.coe_le_coe.1 ht1
    have ht2' : t ≤ T := NNReal.coe_le_coe.1 ht2
    obtain ⟨-, -, g, _, eg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (ht2'.trans hTF) (hT.1 t ht1' ht2')
    have hd := hQ.2.2.2.2.1 z₁ hz₁ z₂ hz₂
    rw [eg z₁ hz₁, eg z₂ hz₂] at hd
    simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe]
    rw [← hΔ, ← hv, ← hm₁, ← hm₂]
    exact hd

end QD.Propagation
