module

public import QD.Defs.M11.Coefficients
public import QD.Defs.M11.Fields
public import QD.Defs.Setting.Lengths

/-!
# Lemma 16.8: the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Projection

/-- **Lemma 16.8** (definitions §16.6; proof Lemma 16.8).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `IsAdmissibleLaw μ c_* R_dep`, `P = QD.inputLaw μ`. A stationary field is its value at the origin `Y : Input M →
  (Option (Fin 3) → ℝ)` (three edge components and a scalar), square integrable (each component `MemLp 2`), of input radius `R_in`
  (`QD.HasInputRadius`). "`R_in ≥ J^{101}`": `R_in ≥ J_j^{101}` for some level `j` and ratio `B > 1`; with `M ≥ M₀` this gives
  `R_in ≥ max{R_dep, 2}`, the only use. `C` is chosen after `c_*` and before the law, `M₀` after `R_dep` and before the law
  (§16), but `C` is uniform: the proof gives an
  absolute constant.
* `Φ_R(𝓛)` acts componentwise (`QD.phiROp inputShift R` on each component); `Y - 𝔼Y` subtracts the mean of each component; `𝒫` is
  `QD.gradProj P` on the edge part (as an element of `L²(P; ℝ³)`) and the identity on the scalar; `𝒫_R = QD.projR inputShift R`.
  So `(𝒫 - 𝒫_R)Y` has scalar part `0` and edge part `𝒫Y_e - (𝒫_RY)_e`.
* (16.25): `‖Φ_R(𝓛)(Y-𝔼Y)‖_st + ‖(𝒫-𝒫_R)Y‖_st ≤ C min{1, (R_in/R)^{3/2}}‖Y‖_st` for every integer `R ≥ 2`, with `‖·‖_st
  = QD.stNorm P`. Added (no junk integrals): the components of `Φ_R(𝓛)(Y-𝔼Y)` and of `𝒫_RY` are square integrable.
* "The first estimate also holds for scalar fields": the same for `Y : Input M → ℝ`.

Satisfiable: `Y = 0`.

Uses: Lemma 16.9 (Step 1, and `Y_0 = Φ_R(𝓛)(ϖ_J - ρ_J)` with `R_in = J^{101}`, `R = ⌈J^{120}⌉`).

Words of the paper's proof: covariances vanish beyond `2R_in + 2 + R_dep ≤ 4R_in` (Lemma 16.4); Fourier series bounded by
`CR_in³‖Y‖²_st`; symbol `Φ_R(2∑(1-cos ξ_i))`, `∫ min{1,(R|ξ|)^{-8}} ≤ CR^{-3}`; contraction; `𝒫 - 𝒫_R = 𝒫Φ_R(𝓛)` on edges. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, ∃ C : ℝ, ∀ Rdep : ℕ, ∃ M₀ : ℕ, ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep →
  ∀ M : ℕ, M₀ ≤ M →
    let P : Measure (Input M) := inputLaw μ
    ∀ (B Rin : ℝ) (j : ℕ), 1 < B → lengthJ M B j ^ (101 : ℝ) ≤ Rin → ∀ R : ℕ, 2 ≤ R →
    let bound : ℝ := C * min 1 ((Rin / R) ^ (3 / 2 : ℝ))
    -- edge and scalar fields
    (∀ Y : Input M → Option (Fin 3) → ℝ, HasInputRadius Rin Y → (∀ c, MemLp (fun ω => Y ω c) 2 P) →
      ∀ hYe : MemLp (fun ω => WithLp.toLp 2 fun i : Fin 3 => Y ω (some i)) 2 P,
      let Yc : Option (Fin 3) → Input M → ℝ := fun c ω => Y ω c - ∫ ω', Y ω' c ∂P
      let ΦY : Input M → Option (Fin 3) → ℝ := fun ω c => phiROp inputShift R (Yc c) ω
      let PRY : Input M → Option (Fin 3) → ℝ := projR inputShift R Y
      let PY : Input M → EuclideanSpace ℝ (Fin 3) :=
        ((gradProj P (hYe.toLp _) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      let diff : Input M → Option (Fin 3) → ℝ := fun ω c =>
        match c with
        | some i => WithLp.ofLp (PY ω) i - PRY ω (some i)
        | none => 0
      (∀ c, MemLp (fun ω => ΦY ω c) 2 P) ∧ (∀ c, MemLp (fun ω => PRY ω c) 2 P) ∧
      stNorm P ΦY + stNorm P diff ≤ bound * stNorm P Y) ∧
    -- scalar fields, the first estimate
    ∀ Y : Input M → ℝ, HasInputRadius Rin Y → MemLp Y 2 P →
      let ΦY : Input M → ℝ := phiROp inputShift R (fun ω => Y ω - ∫ ω', Y ω' ∂P)
      MemLp ΦY 2 P ∧
      stNorm P (fun ω (_ : Unit) => ΦY ω) ≤ bound * stNorm P (fun ω (_ : Unit) => Y ω)

end QD.M11Projection
