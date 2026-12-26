module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Coefficients
public import QD.Defs.M11.Fields
public import QD.Defs.M10.Coupling
public import QD.Defs.Setting.Lengths

/-!
# Lemma 16.10 (Spatial averages of the correctors): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.M11Averages

/-- **Lemma 16.10** (`‖·‖_{2,Q}` and the partition §16.7; proof Lemma 16.10).

Clause map (paper clause; Lean form; difference and reason):

* "the fields of Lemma 16.9": **Reading.** The lemma is about the fields constructed in the proof of
  Lemma 16.9, not about every family with its conclusion (an `L²` bound gives no bound on every sample). The statement
  therefore restates the existence of the fields with all the properties of `QD.M11Correctors` (same setting, L1 prefix, `c_st`,
  `C`) and adds the two new properties for the same fields.
* Constants: `∃ c_st > 0` and `C` before the law (Proposition 16.3 chooses `ν_h, c` from
  `c_av < c_st` uniformly in the law, §16.1); then `∀ R_dep, ∃ M₀ M₁ C_D`, then `∀ μ` admissible.
* `sol` is local in the conductances (added): `sol c Λ H'` depends on `c` only through the walk `walkMatrix
  c Λ`. Without it the statement is false: on inputs violating (C3) upper solutions need not be unique, and `sol` could choose
  among them by a conductance arbitrarily far away, so `ϖ_J` would have no finite input radius. The paper's `ϖ_J` is the unique
  solution of Proposition 5.1 on (C3) inputs (§16.3); such a `sol` exists, and all choices agree on (C3) inputs.
* (16.30) "On every sample, for every box `Q` of side lengths at least `J^{125}`": for every input `ω` whose field
  satisfies (C3) (the bounds rest on (16.18), which holds on such samples) and every box with sides `≥ J^{125}`,
  `∑_i(‖p̃^{(i)}‖_{2,Q} + R^{-1}‖v^{(i)}‖_{2,Q}) + ∑_{i=0}^3(‖Y_i‖_{2,Q} + R^{-1}‖Σ_i‖_{2,Q}) ≤ C` with `R = ⌈J^{120}⌉` (§16.6),
  `‖·‖_{2,Q} = QD.boxRms` of the lattice field `x ↦ F(τ_xω)`.
* "Fix `0 < c_av < c_st`. For every `D > 0`, outside an event of joint probability at most `C_Dr^{-D}`, on every cell `Q` of the
  fixed partition, `∑_{i=0}^3‖Y_i‖_{2,Q} ≤ CJ^{-c_av}`" (order `∀0<c_av<c_st ∀D>0 ∃C_D (M_0(D))`): the threshold and
  `C_D` are functions `M₁ c_av D`, `C_D c_av D` chosen before `M` (Skolem form, so that the fields do not depend on `c_av`, `D`);
  the joint law is `P = inputLaw μ`; `r` in the window, `Λ` of side `⌈r⁴⌉` centred within one site of `0`, and every deterministic
  partition of `Λ` into boxes with sides in `[J^{150}, 3J^{150}]` ("a fixed product partition"; the product structure is not
  needed for the claim, so it holds for every such partition).

Satisfiable: as for `QD.M11Correctors`.

Uses: Proposition 16.3 (residual averages on the cells, the sample bounds).

Words of the paper's proof: restriction to the enlargement of `Q` by `J^{123}`; `q^k|Q|^{1/2}` bounds; (16.24),
(16.29); subboxes of side `J^{125}`, eight parity classes, independence by Lemma 16.4; exponential bound for
independent bounded variables, `C exp(-cJ^{75-4c_av})`. -/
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
  ∃ cst C : ℝ, 0 < cst ∧ ∀ Rdep : ℕ, ∃ (M₀ : ℕ) (M₁ : ℝ → ℝ → ℕ) (CD : ℝ → ℝ → ℝ),
  ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep → ∀ M : ℕ, M₀ ≤ M →
  ∀ E ∈ Set.Icc lo hi, ∀ j : ℕ,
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
          C * J ^ (-cst) ∧
      -- (16.30), on every sample
      (let Rc : ℝ := ⌈J ^ (120 : ℝ)⌉₊
      ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
      ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
        let at₁ : (Input M → ℝ) → Site → Unit → ℝ := fun F x _ => F (inputShift x ω)
        (∑ i : Fin 3, (boxRms Q (fun x => pt i (inputShift x ω)) + Rc⁻¹ * boxRms Q (at₁ (v i)))) +
          (boxRms Q (at₁ Y₀) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
          (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
            Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ C) ∧
      -- (16.31), outside an event of joint probability `C_D r^{-D}`
      ∀ cav D : ℝ, 0 < cav → cav < cst → 0 < D → M₁ cav D ≤ M →
      ∀ r : ℝ, J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) →
      ∀ a₀ : Site, IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊) →
      ∀ Pt : Finpartition (cube a₀ ⌈r ^ 4⌉₊),
        (∀ Q ∈ Pt.parts, IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) Q ∧ IsBoxWithSidesAtMost (3 * J ^ (150 : ℝ)) Q) →
        P {ω | ¬ ∀ Q ∈ Pt.parts,
            boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤
              C * J ^ (-cav)} ≤ ENNReal.ofReal (CD cav D * r ^ (-D))

end QD.M11Averages
