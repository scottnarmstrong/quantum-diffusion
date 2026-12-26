module

public import QD.Proofs.M8Square.Drift
public import QD.Proofs.M8Square.PhiBox
public import QD.Lib.M8GoodSet.Set

/-!
# Lemma 13.10, Step 3 before `h_j` reaches `n_obs`: the operator bound on the good set

§13.6, proof of Lemma 13.10 ("For `h ≤ n_obs`, the bound `‖X⁺‖ ≤ 4h²` gives `b + Q_f ≤ 36 n_obs⁵` ... until `h` reaches
`n_obs` use the operator bound"). At a state of the good set (`‖X⁺‖ ≤ 4h²` is a clause of `M4.EvolutionCore`) with
`h ≤ n_obs` and `#Λ_obs ≤ n_obs³`: `b + Q_f ≤ 36 n_obs⁵` (`boxdata_le_of_good`) and `φ = b + C_f Q_f ≤ (1 + C_f) 36 n_obs⁵`
(`phi_le_of_good`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8GoodSet QD.Lib.BranchSel QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`b + Q_f ≤ 36 n_obs⁵` at a state of the good set with `h ≤ n_obs`.** -/
theorem boxdata_le_of_good (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η R ε₂ nobs : ℝ} {n : ℕ} {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) (hη : 0 < η)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q)
    (hhn : heightLength (1 - u) η ≤ nobs) (Λobs : Finset (Fin 3 → ℤ)) (hcard : (Λobs.card : ℝ) ≤ nobs ^ 3) :
    let G := shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)
    M8.boxdataMass Λobs G + M8.boxdataQf (heightLength (1 - u) η) Λobs G ≤ 36 * nobs ^ 5 := by
  intro G
  obtain ⟨-, -, hev, -⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp
  have hu1 : u ≤ 1 := hp.1.2.trans hb1
  have hh : 0 < heightLength (1 - u) η := Real.rpow_pos_of_pos (by linarith) _
  exact boxdata_le_of_height_le hh hhn Λobs hcard G hev.2.2.1

/-- **`φ ≤ (1 + C_f) 36 n_obs⁵` at a state of the good set with `h ≤ n_obs`.** -/
theorem phi_le_of_good (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η R ε₂ nobs Cf : ℝ} (hCf : 0 ≤ Cf) {n : ℕ} {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) (hη : 0 < η)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q)
    (hhn : heightLength (1 - u) η ≤ nobs) (Λobs : Finset (Fin 3 → ℤ)) (hcard : (Λobs.card : ℝ) ≤ nobs ^ 3) :
    let G := shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)
    phiV (QD.indicator Λobs) Cf (1 + η) (u, Matrix.of.symm (twoRes G Gᴴ)) ≤ (1 + Cf) * (36 * nobs ^ 5) := by
  intro G
  have hu1 : u ≤ 1 := hp.1.2.trans hb1
  have hpos : 0 < 1 - u + η := by linarith
  have hb := boxdata_le_of_good hstab hc0 hc1 hbox hc hdeg hM hb1 hη hp hhn Λobs hcard
  rw [phiV_twoRes Λobs G Cf hpos]
  have h1 := boxdataMass_nonneg Λobs G
  have h2 := zero_le_boxdataQf (heightLength (1 - u) η) Λobs G
  have h3 : M8.boxdataMass Λobs G + Cf * M8.boxdataQf (heightLength (1 - u) η) Λobs G ≤
      (1 + Cf) * (M8.boxdataMass Λobs G + M8.boxdataQf (heightLength (1 - u) η) Λobs G) := by
    nlinarith [mul_nonneg hCf h1]
  exact h3.trans (mul_le_mul_of_nonneg_left hb (by linarith))

end QD.M8Square
