module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Coefficients
public import QD.Defs.M11.Fields
public import QD.Defs.Setting.Lengths

/-!
# Lemma 16.9 (Approximate correctors and fluxes): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.M11Correctors

/-- **Lemma 16.9** (definitions §16.6; proof Lemma 16.9).

Clause map (paper clause; Lean form; difference and reason):

* Setting as in `QD.PHomog`: `IsAdmissibleLaw μ c_* R_dep`, `P = QD.inputLaw μ`, `I = [lo,hi]`, `E ∈ I`, `J = J_j`, `sol` any
  upper solution choice at `(s_J, E + iJ^{-10})`, `a_J` any matrix with `QD.IsCoeffMatrixJ` (unique), `ρ_J = QD.massJ`, `ϖ_J =
  QD.auxMass … · 0`, `B_J` applied to stationary fields by `QD.statApply`. The Theorem 3.3 prefix restricted to the
  L1 block (`p.B`), before the law.
* Constants: `∃ c_st > 0` and
  the structural `C` after the L1 prefix and before the law, uniform in the law; then `∀ R_dep, ∃ M₀` (the threshold may depend on
  `R_dep`, §16), then `∀ μ` admissible and `∀ M ≥ M₀`.
* `sol` is local in the conductances (added): `sol c Λ H'` depends on `c` only through the walk `walkMatrix
  c Λ`. Without it the statement is false: on inputs violating (C3) upper solutions need not be unique, and `sol` could choose
  among them by a conductance arbitrarily far away, so `ϖ_J` would have no finite input radius. The paper's `ϖ_J` is the unique
  solution of Proposition 5.1 on (C3) inputs (§16.3); such a `sol` exists, and all choices agree on (C3) inputs.
* "There exist … stationary fields `p̃^{(i)} = (e_i + ∂v^{(i)}, w^{(i)})`, antisymmetric tensors `Σ_i`, an edge field `Σ_0` and
  residuals `Y_0, …, Y_3`, all of input radius at most `J^{123}`, including the potentials": `∃ v w : Fin 3 → Input M → ℝ`, `Σ :
  Fin 3 → Input M → Fin 3 → Fin 3 → ℝ` (with `Σ_i^ᵗ = -Σ_i`), `Σ₀ : Input M → Fin 3 → ℝ`, `Y : Fin 3 → (4-component fields)`, `Y₀:
  Input M → ℝ`, all with `QD.HasInputRadius J^{123}` and square integrable (added: `‖·‖_st` below must not be junk); `∂ =
  QD.fieldGrad inputShift`, `∂*· = QD.tensorDiv inputShift` (tensors), `QD.fieldDiv inputShift` (edge fields, §16.6).
* (16.26): `B_Jp̃^{(i)} = (a_Je_i + ∂*·Σ_i, 0) + Y_i` and `ϖ_J - ρ_J = ∂*·Σ_0 + Y_0`, pointwise in the inputs.
* (16.27): `‖p̃^{(i)} - p^{(i)}‖_st + ∑_{i'=0}^3‖Y_{i'}‖_st ≤ CJ^{-c_st}` for every `i`, where `p^{(i)}` is the
  minimizer of (16.3) at `ξ = e_i` (`QD.IsCoeffMinimizer`; it equals the series (16.21), proof of Proposition 16.1; existence is
  in `QD.PHomog`), for every such minimizer.

Satisfiable: the fields are existential; Proposition 16.1 gives the minimizers.

Uses: Lemma 16.10 (the same fields), Proposition 16.3 (two-scale expansion with `p̃^{(i)}`, `Σ_i`, `Y_i`).

Words of the paper's proof: truncated series with `k_prj ≈ C log J` terms; `𝒫_R` with `R = ⌈J^{120}⌉` in place of `𝒫`; potentials
`v = Υ_R(𝓛)∂*` (16.24); tensors from the flux decomposition (16.29); Lemma 16.8 with `R_in =
J^{101}`; (16.22); input radii `C(k_prj+1)(R+J^{101}) ≤ J^{123}`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∃ cst C : ℝ, 0 < cst ∧ ∀ Rdep : ℕ, ∃ M₀ : ℕ, ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep →
  ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc lo hi, ∀ j : ℕ,
    let J := lengthJ M B j
    let P : Measure (Input M) := inputLaw μ
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    (∀ (c c' : Cond) (Λ : Finset Site) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      walkMatrix c Λ = walkMatrix c' Λ → sol c Λ H' = sol c' Λ H') →
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ P sol E J A →
    ∃ (v w : Fin 3 → Input M → ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ)
      (Y : Fin 3 → Input M → Option (Fin 3) → ℝ) (Y₀ : Input M → ℝ),
      let pt : Fin 3 → Input M → Option (Fin 3) → ℝ := fun i ω c =>
        match c with
        | some i' => (Pi.single i 1 : Fin 3 → ℝ) i' + fieldGrad inputShift (v i) ω i'
        | none => w i ω
      let R := J ^ (123 : ℝ)
      (∀ i, HasInputRadius R (v i) ∧ HasInputRadius R (w i) ∧ HasInputRadius R (Sig i) ∧ HasInputRadius R (Y i)) ∧
      HasInputRadius R Sig₀ ∧ HasInputRadius R Y₀ ∧
      (∀ i ω k l, Sig i ω k l = -Sig i ω l k) ∧
      (∀ i c, MemLp (fun ω => pt i ω c) 2 P ∧ MemLp (fun ω => Y i ω c) 2 P) ∧ MemLp Y₀ 2 P ∧
      -- (16.26)
      (∀ i ω c, statApply sol E J (pt i) ω c =
        (match c with
          | some i' => (A *ᵥ Pi.single i 1) i' + tensorDiv inputShift (Sig i) ω i'
          | none => 0) + Y i ω c) ∧
      (∀ ω, auxMass sol E J ω 0 - massJ P sol E J = fieldDiv inputShift Sig₀ ω + Y₀ ω) ∧
      -- (16.27)
      ∀ (i : Fin 3) (u : stGradClosure P) (w' : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w' →
        let p := edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w' : Input M → ℝ)
        stNorm P (fun ω c => pt i ω c - p ω c) + stNorm P (fun ω (_ : Unit) => Y₀ ω) + ∑ i' : Fin 3, stNorm P (Y i') ≤
          C * J ^ (-cst)

end QD.M11Correctors
