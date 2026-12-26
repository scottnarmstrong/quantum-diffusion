module

public import QD.Proofs.Initial.PathDefs
public import QD.Proofs.Initial.PathClosed
public import QD.Proofs.Initial.PathOpenStep
public import QD.Proofs.Initial.Induction
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M1.Stability
public import QD.Statements.M6.M6PoleLevelClaim

/-!
# Proposition 10.3: the continuity argument along one path (§10.2

"All the bounds defining the stopping time are strict, including at a possible first equality. Continuity excludes this
equality." Deterministic form, along one path `u ↦ H_u` (for Proposition 10.3: `H_u = H^Λ_u(ω)` for a fixed `ω` with
continuous
paths and `W(0) = 0`) and a selection `gp` of the branch: if at every time `s` up to which the stopping bounds hold
(`Live s`) the bounds are strict (`StrictBounds`), then `Live s` holds at every time `s` of the range.

`Live` is literally the `Live` of `M6TraceClaim`, `M6DistanceClaim`, Lemma 10.9, Lemma 10.10, … with `H u ω := Hp u` and
`gp u ω := gp u`.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma mu_lt_half {M : ℕ} (hM : 17 ≤ M) : (M : ℝ) ^ (-0.49 : ℝ) < 1 / 2 := by
  have hM1 : (17 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hx : 2 < (M : ℝ) ^ (0.49 : ℝ) := by
    by_contra h
    push Not at h
    have h4 : ((M : ℝ) ^ (0.49 : ℝ)) ^ (4 : ℕ) ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) h 4
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le] at h4
    have h1 : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ ((0.49 : ℝ) * ((4 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    norm_num at h4
    linarith
  rw [Real.rpow_neg hM0.le, inv_eq_one_div]
  exact (one_div_lt_one_div (by linarith) two_pos).2 hx

/-- **The continuity argument** (§10.2, proof of Proposition 10.3): along a continuous Hermitian range-one path from `0`,
with a selection `gp`
of the branch, strict stopping bounds at every live time make every time of the range live. -/
theorem live_of_strict (hstop : QD.M6ToStopClaim.Stmt) (hstab : QD.Stability.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt)
    {a b' : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {A : ℝ} (hA : 0 < A) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {CH Cpos Cmom Cop : ℝ} (hCH : 0 < CH) (hCpos : 4 < Cpos)
    (hCmom : 4 < Cmom) (hCop : 16 < Cop) {q : ℝ} (hq : 10003 ≤ q) {b : ℝ} (hb : 0 < b) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
    ∀ (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ),
    Continuous Hp → Hp 0 = 0 → (∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t)) →
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let Branch : ℝ≥0 → (Λ → ℂ) → Prop := fun u g =>
      if 0 < η then IsUpperSolution (Hp u) S u z g else IsPositiveBranch (Hp u) S u E g
    let Live : ℝ≥0 → Prop := fun s => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) η ≤ min ((M : ℝ) ^ b) (A * n) ∧
      Branch u (gp u) ∧ M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u)
    (∀ u, (∃ g, Branch u g) → Branch u (gp u)) →
    (∀ s, Live s → StrictBounds S Cpr q CH Cpos Cmom Cop s η z m (Hp s) (gp s)) →
    ∀ s : ℝ≥0, (s : ℝ) ≤ 1 → (η = 0 → (s : ℝ) < 1) → heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n) → Live s := by
  obtain ⟨M₁, hM₁⟩ := hstop.2 a b' ha hab hb' cstar hc0 hc1 A hA Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  refine ⟨max M₁ 17, fun M hM n hn Λ hΛ cd hcd hdeg E haE hEb η hη Hp gp hHc hH0 hHerm => ?_⟩
  intro S z m Branch Live hsel hstrict s hs1 hs1' hsh
  have hM17 : 17 ≤ M := le_trans (le_max_right _ _) hM
  have hμ := mu_lt_half hM17
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · exact h.ge
    · exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) h.1
  have hE : E ^ 2 < 4 := sq_lt_four ha hb' haE hEb
  have hτs := tau_pos hη0 hs1 hs1'
  -- the conditions on the times follow from `u ≤ s`
  suffices hall : ∀ u : ℝ≥0, u ≤ s → Branch u (gp u) ∧ M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u) by
    intro u hu
    have hu' : (u : ℝ) ≤ s := hu
    exact ⟨hu'.trans hs1, fun h0 => lt_of_le_of_lt hu' (hs1' h0),
      (QD.Lib.BranchRegularity.heightLength_mono hτs hu').trans hsh, hall u hu⟩
  rcases isBox_or_isEmpty hΛ with hbox | hempty
  swap
  · intro u hu
    exact ⟨branchOf_of_isEmpty S hη0 (Hp u) (fun h0 => lt_of_le_of_lt hu (hs1' h0)) (gp u),
      stoppingBounds_of_isEmpty S hCH.le (Hp u) (gp u)⟩
  obtain ⟨hstart, hcont⟩ := hM₁ M (le_trans (le_max_left _ _) hM) n hn Λ hΛ cd hcd hdeg E haE hEb η hη
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM17
  have hq0 : 0 < q := by linarith
  set Q : ℝ → Prop := fun r => Branch r.toNNReal (gp r.toNNReal) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop r.toNNReal η z m (Hp r.toNNReal) (gp r.toNNReal) with hQ
  have hQu : ∀ u : ℝ≥0, Q u ↔ (Branch u (gp u) ∧ M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u)) :=
    fun u => by simp only [hQ, Real.toNNReal_coe]
  have hind := forall_Icc_of_closed_open (Q := Q) s.2 (fun t ht hQt => ?_) (fun t ht hQt => ?_)
  · exact fun u hu => (hQu u).1 (hind u ⟨u.2, hu⟩)
  · -- the closed step
    have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have ht1 : (t.toNNReal : ℝ) ≤ s := by rw [hcoe]; exact ht.2
    exact closed_step hstab hPL hc0 hc1 hbox hcd hdeg hM1 hE hη0 rfl rfl hCpr hq0 hCop hμ hcont ⟨hstart.1, hstart.2.2⟩
      hHc hH0 hHerm hsel (ht1.trans hs1) (fun h0 => lt_of_le_of_lt ht1 (hs1' h0))
      ((QD.Lib.BranchRegularity.heightLength_mono hτs ht1).trans hsh)
      (fun u hu => (hQu u).1 (hQt u ⟨u.2, by rw [← hcoe]; exact hu⟩))
  · -- the open step
    have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have hP : ∀ u : ℝ≥0, u ≤ t.toNNReal → Branch u (gp u) ∧
        M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u) := fun u hu =>
      (hQu u).1 (hQt u ⟨u.2, by rw [← hcoe]; exact hu⟩)
    have hlive : Live t.toNNReal := by
      intro u hu
      have hu' : (u : ℝ) ≤ s := (NNReal.coe_le_coe.2 hu).trans (by rw [hcoe]; exact ht.2.le)
      exact ⟨hu'.trans hs1, fun h0 => lt_of_le_of_lt hu' (hs1' h0),
        (QD.Lib.BranchRegularity.heightLength_mono hτs hu').trans hsh, hP u hu⟩
    have ht1 : (t.toNNReal : ℝ) < 1 := by rw [hcoe]; exact lt_of_lt_of_le ht.2 hs1
    have hev := open_step hstab hPL hc0 hc1 hbox hcd hdeg hM1 hE hη0 rfl rfl hCpr hq0 hCop hμ hHc
      (fun u => (hHerm u).1) hsel ht1 (hP _ le_rfl).1 (hstrict _ hlive)
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun u hu => hεP ?_⟩
    have hu0 : 0 ≤ u := ht.1.trans hu.1.le
    rw [NNReal.dist_eq, Real.coe_toNNReal u hu0, hcoe, abs_of_pos (by linarith [hu.1])]
    linarith [hu.2]

end QD.Initial
