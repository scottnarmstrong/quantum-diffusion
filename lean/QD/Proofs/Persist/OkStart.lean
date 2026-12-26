module

public import QD.Lib.BranchRegularity.OkRight
public import QD.Proofs.Persist.Exit

/-!
# Persistence: the bounds at the start

Proposition 8.11, Definition 8.10 and the proof of Proposition 8.11. If no path satisfies the bounds at `s_in`, the exit is `s_in` on
every
path and no time of `(s_in, s_ex]` exists (`eq_empty_of_not_ok`); otherwise one path `ωo` gives the deterministic facts of
Step 3 at `s_in`: `log(n + M) ≤ R`, `h(s_in) ≥ L/2` (`okAt_facts`, at any time), and `ok` gives `h ≤ n`.
-/

public section

open scoped NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **No path with the bounds at `s_in`**: the event after `s_in` is empty. -/
lemma eq_empty_of_not_ok {Ω : Type*} {sIn sFin : ℝ≥0} (hsIF : sIn ≤ sFin) {ok : Ω → ℝ → Prop}
    (h : ∀ ω, ¬ ok ω sIn) (Q : ℝ≥0 → Ω → Prop) :
    {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ Q t ω} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
  obtain ⟨t, ht1, ht2, -⟩ := hω
  have hsIF' : (sIn : ℝ) ≤ sFin := hsIF
  rw [exitTime_eq_of_not_ok hsIF' (h ω)] at ht2
  exact (not_lt.2 (by exact_mod_cast ht2)) ht1

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The deterministic facts at a time with the bounds**: `log(n + M) ≤ R`, `L/2 ≤ h`, `h ≤ n`. -/
lemma okAt_facts {cont : Bool} {n : ℕ} {L R ε₂ η : ℝ} {m z : ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {sIn sFin : ℝ≥0}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ}
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ} {t : ℝ}
    (h : okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t) :
    Real.log ((n : ℝ) + M) ≤ R ∧ L / 2 ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ n :=
  ⟨h.2.1.1, h.2.1.2.1, h.2.2.2.1.2.2.2.2.1⟩

end QD.Persist
