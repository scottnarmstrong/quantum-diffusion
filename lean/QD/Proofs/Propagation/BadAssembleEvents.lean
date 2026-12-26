module

public import QD.Proofs.Propagation.BadPersistInit
public import QD.Proofs.Propagation.BadPersist
public import QD.Proofs.Propagation.BadOrder

/-!
# Proposition 11.1, Step 3: the events of Proposition 8.11 and of the path norms

proof of Proposition 11.1. For the regularized input (`regInput`, a Brownian interval for the filtration of the common
stop) and each parameter `z`, the event `Ep z` of Proposition 8.11 (patched start, `persist_event`) and the event `En z` of the
path
norms of Lemma 11.2 (`ci_at`), with their conditional bounds `exp(-J^{0.00004})` and `Cn³exp(-kMJ²R⁴)`; off them, at
an initial start (at the order `q₀`, hence at `qMin q*` by `initAt_qMin`), the tests hold with `3/4` up to the exit of Definition
8.10
(`PersistOK`, at any threshold `0 < ε₂ ≤ εStop` of the stop) and the path norms are below `R²/2` on `[s_J, s_fin]`
(`side_events`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0} {Ω : Type} {mΩ : MeasurableSpace Ω}

lemma one_le_qStar {qStar : ℕ} (hq : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) : 1 ≤ qStar :=
  Nat.one_le_iff_ne_zero.2 fun h => by subst h; norm_num at hq

/-- **The events of Proposition 8.11 and of the path norms.** -/
theorem side_events (hy : Hyps) {qStar : ℕ} (hq0 : qStar0 hy B ≤ qStar)
    (hq : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) {Cd : ℝ}
    (hCd0 : cd0 hy B qStar ≤ Cd) (hCd : 100 ≤ Cd) {q₀ : ℕ}
    (hq₀ : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ cfam0 hy B qStar Cd F.1 ≤ F.2)
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {μ : ℝ}
    (hμ : 0 < μ) (hμ0 : μ ≤ mu0 hy B qStar Cd) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W')
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : IsBrownianInterval ℱ (walkMatrix c Λ) W' (regInput (walkMatrix c Λ) W' H' sJ) sJ sF)
    (hrk : ∀ ω, IsRangeOne (H' sJ ω)) {ε₂ : ℝ} (hε0 : 0 < ε₂) (hε : ε₂ ≤ εStop hy B qStar Cd) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ (|Real.log (4 * C)| + 4) / k ≤ J ∧ ∃ Ep En : ℂ → Set Ω,
      (∀ z ∈ U, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
        P (A ∩ Ep z) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00004 : ℝ)))) * P A) ∧
      (∀ z ∈ U, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
        P (A ∩ En z) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(k * M * J ^ 2 * (J ^ ν₀) ^ 4))) * P A) ∧
      ∀ ω, initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H' sJ ω) →
        (∀ z ∈ U, ω ∉ Ep z → PersistOK (walkMatrix c Λ) n J (J ^ ν₀) ε₂ η z sJ sF qStar Cd further
          (fun t => regInput (walkMatrix c Λ) W' H' sJ t ω)) ∧
        (∀ z ∈ U, ω ∉ En z → ∀ t : ℝ≥0, sJ ≤ t → t ≤ sF →
          matOpNorm (regInput (walkMatrix c Λ) W' H' sJ t ω) ≤ (J ^ ν₀) ^ 2 / 2 ∧
          matOpNorm (regInput (walkMatrix c Λ) W' H' sJ t ω -
            ∑ x, siteProj M x * regInput (walkMatrix c Λ) W' H' sJ t ω * siteProj M x) ≤ (J ^ ν₀) ^ 2 / 2) := by
  have hstart : ∀ ω, regInput (walkMatrix c Λ) W' H' sJ sJ ω = H' sJ ω :=
    fun ω => congrFun (regInput_start (walkMatrix c Λ) W' H' sJ) ω
  have hH0 : Measurable[ℱ sJ] (H' sJ) := by
    have := hH.1
    rwa [regInput_start] at this
  have hHerm : ∀ ω, (H' sJ ω).IsHermitian := fun ω => hstart ω ▸ hH.2.1 ω
  have hci : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar := ⟨(le_max_left _ _).trans hq0, hq⟩
  have hci' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd := ⟨(le_max_left _ _).trans hCd0, hCd⟩
  obtain ⟨C, k, hC, hk, hJk, hgood, hnorm⟩ := ci_at hy hst hci hci'
    (fun F hF => ⟨(hfur F hF).1, (hfur F hF).2.1, (le_max_right _ _).trans (hfur F hF).2.2⟩)
    (ciJ0_le_jZero.trans hJ) hμ (hμ0.trans (mu0_le_ciMu0 hy B qStar Cd))
  have hJk' : (|Real.log (4 * C)| + 4) / k ≤ J :=
    le_trans (div_le_div_of_nonneg_right (by linarith only) hk.le) hJk
  have hpe := fun z (hz : z ∈ U) => persist_event hy hst hM ((le_max_right _ _).trans hq0) (one_le_qStar hq)
    ((le_max_right _ _).trans hCd0) hCd (fun F hF => ⟨(hfur F hF).1, (hfur F hF).2.1,
      (le_max_left _ _).trans (hfur F hF).2.2⟩) (persistL0_le_jZero.trans hJ) hε0
    (hε.trans (εStop_le_persistEps hy B qStar Cd)) hW hH0 hHerm hrk hz
  classical
  refine ⟨C, k, hC, hk, hJk', fun z => if hz : z ∈ U then (hpe z hz).choose else ∅,
    fun z => normEvent (walkMatrix c Λ) B.Cpr (qMin qStar) J (J ^ ν₀) sJ sF (regInput (walkMatrix c Λ) W' H' sJ) z,
    fun z hz A hA => ?_, fun z hz A hA => hnorm Ω mΩ P ℱ W' hW _ hH z hz A hA, fun ω hI => ⟨fun z hz hω => ?_,
      fun z hz hω => ?_⟩⟩
  · have e : (4 / 10 ^ 5 : ℝ) = 0.00004 := by norm_num
    simp only [hz, ↓reduceDIte]
    refine ((hpe z hz).choose_spec.1 A hA).trans (le_of_eq ?_)
    rw [e]
  · simp only [hz, ↓reduceDIte] at hω
    exact (hpe z hz).choose_spec.2 ω hω (hgood _ (initAt_qMin (by linarith only [B.hCpr]) (by linarith only
      [hst.two_le]) hq₀ hI) z hz)
  · refine pathNorm_of_notMem hω ?_
    rw [hstart]
    exact init_branch_crude hst (initAt_qMin (by linarith only [B.hCpr]) (by linarith only [hst.two_le]) hq₀ hI) z hz

end QD.Propagation
