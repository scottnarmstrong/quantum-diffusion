module

public import QD.Defs.M9.Tests
public import QD.Defs.M9.Replacement
public import QD.Defs.M1.Transforms

/-!
# Lemma 14.15 (alternating slopes): the exact statement
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M9Slopes

open Classical in
/-- **Lemma 14.15** (construction §14.10; proof Lemma 14.15, proof of Lemma 14.14).

Clause map (paper clause; Lean form; difference and reason):

* Setting of §14.7 (as in `QD.M9Symmetric.Stmt`): `Λ = cube a₀ n`, `n ≥ J^{10}`, `τ = J^{-2}`, `S = walkMatrix c Λ`,
  `𝒫` real symmetric of range `≤ C_rg J` with `Id/2 ⪯ 𝒫 ⪯ 2Id`, `𝒰 = QD.generalMinForm S τ 𝒫`, the auxiliary product partition
  (`QD.IsAuxSidePartitions`), boxes `Q = QD.productBox I`, offsets `QD.IsBoxOffset`.
* The construction, all with the objects of the definitions: a real `f` with `fᵗ𝒰f = 1`; `w = QD.generalMinimizer S τ 𝒫 f`,
  `w' = f - w`; `q = (log J)^{12}`; a length `a ∈ [J^{1.02}, J^{1.04}]` (stated for every such `a`, uniformly); `w₁ = QD.bandLow`,
  `w₂ = QD.bandHigh`; cutoffs `ψᵢ` with centers `cᵢ` (`QD.IsSquareCutoffFamily Λ a C_cut ψ c`), `Q'ᵢ = QD.realBox cᵢ (5a)`,
  `uᵢ = QD.evenGradMean a₀ n w₁ Q'ᵢ`; `φ = QD.smoothedTriangle κ a q` for a fixed kernel `κ` (`QD.IsMollifierKernel`); phases `θᵢ`
  ("uniformly in the phases": all `θ`); `bᵢ = QD.slopeBump`, `tᵢ = QD.slopeMultiplier`; `f_i = QD.localTest bᵢ tᵢ w₂ w'`,
  `w̃ᵢ = QD.localTrial bᵢ tᵢ w₂`, `f' = w₁ + w₂ + w'`.
* "Use means `u_Q = (w₁ + w₂)_Q` and `u_{i,Q} = (w̃ᵢ)_Q` for `f'` and `fᵢ`, with corresponding residuals `r_Q, r_{i,Q}`": the means
  over the sites of `Q` in `Λ`; residuals `QD.cellResidual`.
* "Let `t_{i,Q}` be the value of `tᵢ` at a point of `Q` fixed before choosing the phases": a point `x_Q ∈ Q` for every box,
  quantified before `θ`.
* "with the multiplier at the initial point of each forward edge": gradients `QD.edgeGrad` (forward edges inside the cube), the
  multiplier `tᵢ(x)` at the initial point `x`.
* (14.24): both displayed inequalities with the lemma's `C` (`∃ C` after `c_*, C_rg, C_cut, κ`), `|k|` the maximum norm;
  `∃ J₀` (the construction is for large `J`, §14.10 "It suffices to work with large `J`").

Not vacuous: every object exists (existence statements for the partition, cutoffs and kernel).

Uses: Lemma 14.14 (proof). Words of the proof: the cuts (14.21), (14.22), the properties of `φ`, Poincaré on boxes,
summation over offsets. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Crg Ccut : ℝ, ∀ κ : ℝ → ℝ, IsMollifierKernel κ →
  ∃ C J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), J ^ (10 : ℝ) ≤ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let Λ := cube a₀ n
    let S := walkMatrix c Λ
    let τ := tauOf J
    let q := Real.log J ^ (12 : ℝ)
  ∀ Pm : Matrix Λ Λ ℝ, Pmᵀ = Pm → (∀ x y : Λ, Crg * J < supDist x.1 y.1 → Pm x y = 0) →
    (Pm - (1 / 2 : ℝ) • 1).PosSemidef → ((2 : ℝ) • 1 - Pm).PosSemidef →
  ∀ P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n)), IsAuxSidePartitions J a₀ n P →
    let boxes := Fintype.piFinset fun i => (P i).parts
    let mean : (Fin 3 → Finset ℤ) → (Λ → ℝ) → ℝ := fun I v =>
      (∑ x : Λ, if x.1 ∈ productBox I then v x else 0) / ((Finset.univ.filter fun x : Λ => x.1 ∈ productBox I).card : ℝ)
  ∀ f : Λ → ℝ, ((fun x => (f x : ℂ)) ⬝ᵥ (generalMinForm S τ (cplx Pm) *ᵥ fun x => (f x : ℂ))).re = 1 →
  ∀ A : ℝ, J ^ (1.02 : ℝ) ≤ A → A ≤ J ^ (1.04 : ℝ) →
    let w := generalMinimizer S τ Pm f
    let w' := f - w
    let w₁ := bandLow A q w
    let w₂ := bandHigh A q w
  ∀ (ι : Type) [Fintype ι] (ψ : ι → (Fin 3 → ℤ) → ℝ) (cen : ι → Fin 3 → ℝ), IsSquareCutoffFamily Λ A Ccut ψ cen →
    let u : ι → Fin 3 → ℝ := fun i => evenGradMean a₀ n w₁ (realBox (cen i) (5 * A))
    let φ := smoothedTriangle κ A q
  ∀ xQ : (Fin 3 → Finset ℤ) → Fin 3 → ℤ, (∀ I ∈ boxes, xQ I ∈ productBox I) →
  ∀ θ : ι → ℝ,
    let bb : ι → (Fin 3 → ℤ) → ℝ := fun i => slopeBump φ (ψ i) (u i) (θ i)
    let t : ι → (Fin 3 → ℤ) → ℝ := fun i => slopeMultiplier φ (ψ i) (u i) (θ i)
    let wt : ι → Λ → ℝ := fun i => localTrial (bb i) (t i) w₂
    let fi : ι → Λ → ℝ := fun i => localTest (bb i) (t i) w₂ w'
    let f' := w₁ + w₂ + w'
    let uQ : (Fin 3 → Finset ℤ) → ℝ := fun I => mean I (w₁ + w₂)
    let uiQ : ι → (Fin 3 → Finset ℤ) → ℝ := fun i I => mean I (wt i)
    J ^ 2 * ∑ i, ∑ x : Λ, ∑ k : Fin 3, (edgeGrad (wt i) x k - t i x.1 * edgeGrad (w₁ + w₂) x k) ^ 2 +
        ∑ i, ∑ I ∈ boxes, ∑ x : Λ,
          (cellResidual (productBox I) (fi i) (uiQ i I) x - t i (xQ I) * cellResidual (productBox I) f' (uQ I) x) ^ 2 ≤
      C * q ^ (-(2 / 3 : ℝ)) ∧
    ∀ kk : Fin 3 → ℤ,
      ∑ i, ∑ I ∈ boxes, ∑ I' ∈ boxes.filter (fun I' => IsBoxOffset P I I' kk),
          J ^ 3 * (uiQ i I' - uiQ i I - t i (xQ I) * (uQ I' - uQ I)) ^ 2 ≤
        C * (1 + ((Finset.univ.sup fun i => (kk i).natAbs : ℕ) : ℝ)) ^ 4 * q ^ (-(2 / 3 : ℝ))

end QD.M9Slopes
