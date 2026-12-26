module

public import QD.Proofs.M8Square.Drift
public import QD.Lib.DistWalkNorm
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Path

/-!
# Lemma 13.10: the left side of `s₀`

On `RL s₀` with the clauses failing at `s₀⁻`, the last reached side is `(s₀, false)` and the stopped value is `b + Q_f` of
`Ĥ_{s₀}` at its upper solution. The paper bounds it by the operator bound "For `h ≤ n_obs`, the bound `‖X⁺‖ ≤ 4h²` gives
`b + Q_f ≤ 36 n_obs⁵`" (§13.6, "until `h` reaches `n_obs` use the operator bound", proof of Lemma 13.10): `‖X⁺ - K⁺‖ ≤ μh²`
follows from
the distance of the conjugate pair alone (§13.2), and at `s₀` that distance is `≤ μ₀` by the initial estimate
(Definition 13.1 (ii) ), with no clause of the stop needed (`QD.Lib.DistWalkNorm.opNorm_twoRes_le`).
**`boxdata_le_initial`**: `b + Q_f ≤ 36 n_obs⁵` at the initial input for `μ₀ < 3`, `h_j(s₀) ≤ n_obs`, `#Λ_obs ≤ n_obs³`;
**`boxdata_le_startLeft`**: the same for the statement's value at the side `(s₀, false)` (input `comparisonPathLeft s₀ = Ĥ_{s₀}`,
`M8.comparisonPathLeft_startTime`, any upper solution there), on `RL s₀` (which carries the initial estimate).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma param_re (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).re = √(M8.finTime ℓ) * E := by simp [M8.param]

lemma param_im (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]

/-- **`b + Q_f ≤ 36 n_obs⁵` at the initial input** (`(s₀, false)`). -/
theorem boxdata_le_initial (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ E ℓ ℓin A' nobs : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H₀.IsHermitian)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    {g : Λ → ℂ} (hg : IsUpperSolution H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g) (hμ₀ : μ₀ < 3)
    (hA : A' < 2) (hre : |√(M8.finTime ℓ) * E| ≤ A') (hη : 0 < M8.eta ℓ j) (hη1 : M8.eta ℓ j ≤ 1)
    (hs0 : 0 ≤ M8.startTime ℓin) (hs1 : M8.startTime ℓin ≤ 1)
    (hhn : heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ≤ nobs) (hcard : (Λobs.card : ℝ) ≤ nobs ^ 3) :
    let G := shiftedResolvent H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) g
    M8.boxdataMass Λobs G + M8.boxdataQf (heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j)) Λobs G ≤
      36 * nobs ^ 5 := by
  intro G
  obtain ⟨g', hg', hcl⟩ := hinit.2 j hj
  rw [QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg hs0 hs1 hg' hg] at hcl
  have hd := hcl.2.1
  have hlt : distFromWalk (walkMatrix c Λ) 𝒬 (M8.startTime ℓin) (M8.param E ℓ j) (conj (M8.param E ℓ j))
      (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))) g (fun x => conj (g x)) (twoRes G Gᴴ) <
      ENNReal.ofReal 3 :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hμ₀)
  have hS : ‖QD.cplx (walkMatrix c Λ)‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm
      (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum
  have hX := QD.Lib.DistWalkNorm.opNorm_twoRes_le hS hA (by rwa [param_re]) (by rwa [param_im])
    (by rw [param_im]; exact hη1) hs0 hs1 le_rfl hlt
  rw [param_im] at hX
  have hh : 0 < heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) := Real.rpow_pos_of_pos (by linarith) _
  exact boxdata_le_of_height_le hh hhn Λobs hcard G hX

end QD.M8Square
