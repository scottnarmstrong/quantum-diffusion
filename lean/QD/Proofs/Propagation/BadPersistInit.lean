module

public import QD.Proofs.Propagation.BadPersistGood
public import QD.Proofs.Propagation.BadNorm
public import QD.Proofs.Propagation.Consts

/-!
# Proposition 11.1, Step 3: Lemma 11.2 at the start

proof of Proposition 11.1 ("For this step it suffices to add (P1), which follows from item (ii) by Lemma 11.2 ... The initial
ratios are below `1/8` by Lemma 11.2") and (the path
norms on the event of the lemma). Lemma 11.2 is applied at the least admissible order `qMin q*`, at `θ = 1/8` and at
`J ≥ J₀` of `QD.Propagation.ciJ0`. At an initial start (items (i)-(iii) of Definition 10.2) every parameter has a good start for
Proposition 8.11 (`StartGood`: the branch, the tests with `1/8` and (P1)); and the events of the path norms have conditional
probability at most `Cn³exp(-cMJ²R⁴)` (`ci_at`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

/-- **Lemma 11.2 at the standing data**: good starts for Proposition 8.11, and the events of the path norms. -/
theorem ci_at (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {qStar : ℕ}
    (h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) {Cd : ℝ}
    (h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hf : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ ciCfam hy B qStar Cd F.1 ≤ F.2)
    (hJ : ciJ0 hy B qStar Cd further ν₀ ≤ J) {μ : ℝ} (hμ : 0 < μ) (hμ0 : μ ≤ ciMu0 hy B qStar Cd) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ (|Real.log (4 * C)| + 5) / k ≤ J ∧
      (∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp (qMin qStar) J μ 𝒢 η U H →
        ∀ z ∈ U, StartGood (walkMatrix c Λ) n J η sJ sF qStar Cd (ciCw hy B) further z H) ∧
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
      ∀ z ∈ U, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
        P (A ∩ normEvent (walkMatrix c Λ) B.Cpr (qMin qStar) J (J ^ ν₀) sJ sF H' z) ≤
          ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(k * M * J ^ 2 * (J ^ ν₀) ^ 4))) * P A := by
  have hν : (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ ciCfam hy B qStar Cd F.1 ≤ F.2) ∧ 0 < ν₀ ∧
      ν₀ ≤ 10 ^ (-16 : ℝ) := ⟨hf, hst.setup.2.1, hst.setup.2.2.1⟩
  rw [ciJ0_of h h' hν] at hJ
  rw [ciMu0_of h h'] at hμ0
  have hci := (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp
    B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (ciCd0_le h h') h'.2 (qMin qStar)
    (lt_qMin qStar)).choose_spec.2.2.choose_spec further (ci_fam h h' hν.1) ν₀ hν.2.1 hν.2.2
  have hθ := (hci.choose_spec.choose_spec.2.2 (1 / 8) (by norm_num)).choose_spec M J ((le_max_left _ _).trans hJ) n
    hst.setup Λ hst.cube c hst.hc hst.hdeg 𝒢 hst.grid η U hst.params hst.re μ hμ hμ0 sJ sF hst.timeJ hst.timeF
  refine ⟨hci.choose, hci.choose_spec.choose, hci.choose_spec.choose_spec.1, hci.choose_spec.choose_spec.2.1,
    (le_max_right _ _).trans hJ, fun H hI z hz => ?_, hθ.2⟩
  unfold initAt at hI
  split_ifs at hI with h0
  · obtain ⟨E, rfl, hherm, hrk, g, hpb, hcr, hii, hd, hu, hrel, hrms, hdisp⟩ := hI
    rw [← hst.timeJ] at hpb hcr hii hd hu hrel hdisp
    have ht := (hθ.1 H hherm hrk).2 h0 E rfl g hpb ⟨hcr, hd, hu, hrel, hrms, hdisp⟩
    rw [List.mem_singleton] at hz
    subst hz
    subst h0
    exact ⟨hherm, g, Or.inr ⟨by simp, by simpa using hpb⟩, ht.1 _ (List.mem_singleton_self _), ht.2 hii⟩
  · obtain ⟨hherm, hrk, gU, hup, hcr, hii, hd, hdisp⟩ := hI
    rw [← hst.timeJ] at hup hcr hii hd hdisp
    have hη : 0 < η := lt_of_le_of_ne hst.eta_nonneg (Ne.symm h0)
    have ht := (hθ.1 H hherm hrk).1 hη gU hup ⟨hcr, hd, hdisp⟩
    exact ⟨hherm, gU z, Or.inl (hup z hz), ht.1 z hz, ht.2 hii z hz⟩

end QD.Propagation
