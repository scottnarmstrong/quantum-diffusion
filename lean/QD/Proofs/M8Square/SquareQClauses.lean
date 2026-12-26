module

public import QD.Proofs.M8Square.SquareQ
public import QD.Lib.M8GoodSet.Clauses
public import QD.Lib.M8SquareShared

/-!
# Lemma 13.10, Step 1 setting: the clauses of the stop give `squareQ`

At a state where the clauses of the stop hold (`M8.StopClausesAt`), with the initial estimate of the frozen matrix `A₀`, the
condition `squareQ` holds with `L = ℓ_in`, `R_b = R(ℓ_in)` and `υ = ℓ_in^{-0.04}`: the basic bounds from the crude bounds of
the initial estimate (`R⁻¹ ⪯ Im G₀,ₓₓ ⪯ R`) and clause (i) (`‖(G - G₀)ₓₓ‖ < ℓ_in^{-0.01}`), the fourth-power hypothesis from
the fourth-power test with jumps (`∑ₓ pₓ² < ℓ_in^{-0.08} h²`, proof of Lemma 13.10). The numerical conditions
(`log(n + M) ≤ R`,
`ℓ_in/2 ≤ h`, `ℓ_in^{-0.01} ≤ R⁻²/10`) are hypotheses.

**Names.** `fourthPowerHyp_of_strictTests`, `squareQ_of_clauses`, `hF_squareSet`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.M8Square

open QD.Lib.M8GoodSet QD.Lib.BranchRegularity QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

variable {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin cstar : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {c : Cond}
  {qpol qstar qmax : ℕ}

/-- **The clauses of the stop give `squareQ`** (see the module docstring). -/
theorem squareQ_of_clauses (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {E' η : ℝ}
    (hz : M8.param E ℓ j = ⟨E', η⟩) {n : ℕ} {R : ℝ} (hRb : M8.radius ℓin ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹) (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin)
    (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hhL : ℓin / 2 ≤ heightLength (1 - u) η) {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian)
    (hA₀ : A₀.IsHermitian) (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀)
    {g₀ : ℕ → Λ → ℂ}
    (hg₀ : ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    (hcl : M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax) {g : Λ → ℂ}
    (hg : IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g) :
    squareQ c E' η ℓin (M8.radius ℓin) R (ℓin ^ (-(4 / 100 : ℝ))) (M8.startTime ℓin) n u A A₀ g := by
  obtain ⟨hblk0, him0⟩ := initial_bounds hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hA₀ hinit hj (hg₀ j hj)
  have hg0 := hg₀ j hj
  obtain ⟨g', hg', -, -, hb, -, htests, -⟩ := hcl j hj
  obtain ⟨-, hj'⟩ := hinit
  obtain ⟨g'', hg'', hcr, -⟩ := hj' j hj
  rw [hz] at hblk0 hg0 hg' hb htests hg'' hcr
  have hs0 := startTime_mem hL
  have e1 : g'' = g₀ j := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA₀ hs0.1 hs0.2 (Or.inl hg'') (Or.inl hg0)
  have e2 : g' = g := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA hu0 hu1 (Or.inl hg') (Or.inl hg)
  subst e1 e2
  obtain ⟨-, him, -⟩ := hcr
  have hR2 : 0 < ℓin := by linarith
  refine ⟨hA₀, g₀ j, Or.inl hg0, fun x => ?_, fun x => hRi.trans (him0 x), ?_, ?_⟩
  · rw [matOpNorm_eq_norm]
    exact (hblk0 x x).trans hRb
  · refine ⟨hlog, hhL, fun x => ⟨(him x).1, (him x).2, ?_⟩⟩
    have h1 := (hb x x).le.trans hθ
    rwa [block_sub'] at h1
  · exact fourthPowerHyp_of_strictTests hR2 (hhL.trans' (by linarith)) htests

/-- **The good set with `squareQ` contains the states at which the clauses of the stop hold** (the hypothesis `hF` of
`le_stop_of_reached`; the version of `hF_goodSet` for `squareQ`, which needs the initial estimate of `A₀`). -/
theorem hF_squareSet (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hL : 1 ≤ ℓin)
    (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {E' η A' : ℝ}
    (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 < η) (hη1 : η ≤ 1) (hEA : |E'| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3)
    {n : ℕ} {R : ℝ} (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ R ^ 2)
    (hRi : (R ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ)) (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin)
    (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10) {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ n)
    (hhL : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) η) :
    ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        goodSet c sa sb E' η n R μ
          (squareQ c E' η ℓin (M8.radius ℓin) R (ℓin ^ (-(4 / 100 : ℝ))) (M8.startTime ℓin) n) := by
  intro u A A₀ g₀ hsu hub hA hA₀ hinit hg₀ hcl
  have hu0 : (0 : ℝ) ≤ u := u.2
  have hu1 : (u : ℝ) ≤ 1 := hub.le.trans hb1
  have hsu' : (sa : ℝ) ≤ u := NNReal.coe_le_coe.2 hsu
  obtain ⟨g, hg, hev⟩ := liveAt_of_clauses hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz hη hη1 hEA hA2 hμ hRb hRi
    hu0 hu1 (hhn u hsu' hub.le) hA₀ hinit hg₀ hcl
  have hε : 0 ≤ ℓin ^ (-0.01 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨⟨hsu', hub.le⟩, hA, g, hg, hev, squareQ_of_clauses hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz
    (by linarith) (by linarith) hlog hθ hu0 hu1 (hhL u hsu' hub.le) hA hA₀ hinit hg₀ hcl hg⟩

end QD.M8Square
