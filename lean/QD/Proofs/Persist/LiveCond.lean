module

public import QD.Lib.BranchRegularity.LeftLimit
public import QD.Lib.BranchRegularity.ClosedBounds

/-!
# Persistence: the live condition of Lemma 6.1 up to the exit

Proposition 8.11, Definition 8.10 and Lemma 8.20 (inputs: "the last two estimates in (8.9)
give (6.17)"). Lemma 6.1 asks, at every time up to its stopping time, the branch of Proposition 5.1 and the invertibility
of `1 - τ X⁺⁺ S`. Before the exit they follow from the bounds (`QD.Persist.liveOK_of_okAt`); at the exit, and at a correction
before which the bounds hold, from the left limit (`QD.Persist.liveOK_of_left`): the branch exists at the limit
(`QD.Persist.tendsto_left_of_okAt`) and the conditions of the evolution pass to it (`QD.Persist.evolutionCore_of_tendsto`). The
invertibility from the conditions of the evolution is the hypothesis `hunit` (`M4InputsClaim`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal ComplexConjugate

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The live condition of Lemma 6.1 at one time: the branch (upper solution for `Im z > 0`, positive branch at `Re z`
otherwise) and the invertibility of `1 - τ X⁺⁺ S`. -/
def LiveOK (S : Matrix Λ Λ ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (g : Λ → ℂ) : Prop :=
  (if 0 < z.im then IsUpperSolution H S t z g else IsPositiveBranch H S t z.re g) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S))

/-- The branch of Proposition 5.1 and the invertibility give the live condition. -/
lemma liveOK_of_branch {S : Matrix Λ Λ ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {g : Λ → ℂ}
    (hbr : M4.IsStabilityBranch H S t z g)
    (hunit : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S))) :
    LiveOK S z H t g := by
  refine ⟨?_, hunit⟩
  split_ifs with hz
  · rcases hbr with h | ⟨h0, -⟩
    · exact h
    · exact absurd hz (by rw [h0]; exact lt_irrefl 0)
  · rcases hbr with h | ⟨-, h⟩
    · exact absurd h.1 hz
    · exact h

/-- **The live condition before the exit**, from the bounds at the time. -/
lemma liveOK_of_okAt {cont : Bool} {n : ℕ} {L R ε₂ η : ℝ} {m z : ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {sIn sFin : ℝ≥0}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ}
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ} {t : ℝ≥0}
    (hok : okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g (t : ℝ))
    (hunit : M4.IsStabilityBranch (H' t) S t z (g t) →
      M4.EvolutionCore S t η m n R ε₂ (shiftedResolvent (H' t) S t z (g t)) (g t) →
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t) S t z (g t))
        (shiftedResolvent (H' t) S t z (g t)) * cplx S))) :
    LiveOK S z (H' t) t (g t) := by
  simp only [okAt, Real.toNNReal_coe] at hok
  exact liveOK_of_branch hok.1 (hunit hok.1 hok.2.2.2.1)

/-- **The live condition at a left limit** before which the bounds hold (the exit, or a correction reached before the exit). -/
theorem liveOK_of_left (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {cont : Bool} {n : ℕ} {L R ε₂ E η δ J : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ}
    (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    {t : ℝ≥0} (ht0 : 0 < t) (ht1 : (t : ℝ) ≤ 1) (htη : η = 0 → (t : ℝ) < 1)
    {Hp : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : Λ → ℂ} (hH : Tendsto H' (𝓝[<] t) (𝓝 Hp))
    (hHerm : Hp.IsHermitian)
    (hgp : (∃ g', M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ gp)
    (hok : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩
      (walkMatrix c Λ) J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g (u : ℝ))
    (hunit : M4.IsStabilityBranch Hp (walkMatrix c Λ) t ⟨E, η⟩ gp →
      M4.EvolutionCore (walkMatrix c Λ) t η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n R ε₂
        (shiftedResolvent Hp (walkMatrix c Λ) t ⟨E, η⟩ gp) gp →
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent Hp (walkMatrix c Λ) t ⟨E, η⟩ gp)
        (shiftedResolvent Hp (walkMatrix c Λ) t ⟨E, η⟩ gp) * cplx (walkMatrix c Λ)))) :
    LiveOK (walkMatrix c Λ) ⟨E, η⟩ Hp t gp := by
  obtain ⟨hbr, hg, hG⟩ := tendsto_left_of_okAt hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε ht0 ht1 htη hH hHerm
    hgp hok
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] t)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hok)
  have hv : Tendsto (fun k => u (k + N)) atTop (𝓝[<] t) := hu.comp (tendsto_add_atTop_nat N)
  have hv' : Tendsto (fun k => ((u (k + N) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.1 hv).1
  have hokv := fun k => hN (k + N) (Nat.le_add_left N k)
  simp only [okAt, Real.toNNReal_coe] at hokv
  have hpos : 0 < 1 - (t : ℝ) + η := by
    rcases hη.lt_or_eq with h | h
    · linarith
    · have := htη h.symm
      linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
  obtain ⟨hK, hK'⟩ := continuousAt_walkKernels (Λ := Λ) hc' hdeg hη hE hlam' t.2 ht1 htη
  have hcore := evolutionCore_of_tendsto (Gk := fun k => shiftedResolvent (H' (u (k + N))) (walkMatrix c Λ)
    (u (k + N) : ℝ) ⟨E, η⟩ (g (u (k + N)))) (gk := fun k => g (u (k + N))) hv' (hG.comp hv) (hg.comp hv) hpos hK hK'
    fun k => (hokv k).2.2.2.1
  exact liveOK_of_branch hbr (hunit hbr hcore)

end QD.Persist
