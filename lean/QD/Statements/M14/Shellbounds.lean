module

public import QD.Defs.M14.Shells
public import QD.Defs.M13.Level
public import QD.Defs.M9.Parameters
public import QD.Defs.Setting.Boundary

/-!
# Proposition 19.4 (Shell bounds at one length): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.Shellbounds

/-- **Proposition 19.4** (standing text §19.1; proof Proposition 19.4).

Quantifier order: `c_*`, the structural
parameters, `l`, `I' ⊂ int I''`, `D`; `∃ M₀ C`; `∀ M ≥ M₀`, field, probability space, `i ≥ 1`, `x₀`. The exponents `ν₄ = 1/100`,
`ν₅`, `ν_e` are internal to the proof (they do not appear in the statement).

Clause map (paper clause; Lean form; difference and reason):

* "Assume (C3) for a deterministic field and (H)": `c : Cond` with `c_xy ≥ c_*`, `∑_y c_xy ≤ 1/2` (`0 < c_* ≤ 1/12`); `H : Ω → Mat M`
  measurable with law `hamLaw M c` under a probability measure `P` (the conditional law of (H) for the fixed field).
* The lengths `L = J_i` "of Theorem 3.3" (§18), and "We use the induction on `I''`" (proof of Lemma 18.4): `I'' = [a'', b'']`,
  `-2 < a'' < b'' < 2`, comes right after `c_*` (Theorem 3.3 quantifies its interval first), then the prefix of Theorem 3.3
  restricted to the items used, in its order: `∃ ν₀max γ₂max > 0`, `∃ Cemp₀ qStar₀ m₀` (threshold functions of the
  earlier items), `∀ p : M9.Params` with `p.Admissible`, the four orders integers, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max`,
  `∀ C_emp ≥ Cemp₀ p.ν₀ p.b p.b₃` with `qStar₀ C_emp ≤ p.qStar ≤ p.m`, `m₀ p.qStar ≤ p.m` (the lines of Theorem 3.3; `C_pr,
  C_bulk, C_G, D₀` chosen in the proof); `L = lengthJ M p.B i`. A user at the run on `I₀` (Corollary 19.5) takes `I'' = I₀`.
* "Fix `l ∈ ℕ₀` and bulk intervals `I' ⊂ int I''`": `I' = [a', b']` with `a'' < a' ≤ b' < b''`, after `p`.
* "For every `D > 0` there is `M₀` such that for every `M ≥ M₀`, every length `L = J_i` with `i ≥ 1` and every `x₀ ∈ ℤ³`, outside
  an event of probability at most `CL^{-D}`" and "Here `M₀` and `C` depend only on `D`, `l`, `I'`, `I''` and `c_*`": `∃ M₀ C`
  after these data (and the parameters) and before `M`, the field, `i`, `x₀`; `P {¬ …} ≤ C L^{-D}`.
* "the operator `H` satisfies the shell bounds of radius `l` about `x₀` with constant `K = L^{1/50}` on `I'`, with
  `Y(λ) = [Im G]_{𝖢⁺𝖢⁺}(λ+i0)`": a Borel calculus of the closure exists and for every one `Φ` there is `Y` with
  `ShellBoundsWith (H ω) Φ x₀ l (shellConst L) I' Y` and `IsImBoundaryMatrix Φ λ (shellBall x₀ (l+1)) (Y λ)` for `λ ∈ I'` (the
  limit exists and is `Y(λ)`). Definition 19.2 also requires the setting of Definition 19.1 for `H`: **Added conclusion**
  `IsShellSetting (H ω)` (the proof: "By Proposition 15.1, `H` is almost surely in the setting of Definition 19.1").

Not vacuous: the hypotheses are satisfiable (a constant field; `hamLaw` realized on its own space).

Uses: Corollary 19.5 (at `L = J_{j-j₀}` with confidence `D1lag`, each `|x₀| ≤ C_supp r`).

Words of the paper's proof: Lemma 19.6, Lemma 19.7, Lemma 19.8, Lemma 19.9 at `J = L` on the mesh; Proposition 15.1 and
Proposition 15.2 at `L`; (i) by the Neumann series from the mesh; (ii) by Stieltjes inversion and polarization; (iii) by four
comparisons and (19.8). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a'' b'' : ℝ, -2 < a'' → a'' < b'' → b'' < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ l : ℕ,
  ∀ a' b' : ℝ, a'' < a' → a' ≤ b' → b' < b'' →
  ∀ D : ℝ, 0 < D →
  ∃ (M₀ : ℕ) (C : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → Mat M),
    IsProbabilityMeasure P → Measurable H → P.map H = hamLaw M c →
  ∀ (i : ℕ) (x₀ : Site), 1 ≤ i →
    let L := lengthJ M p.B i
    P {w | ¬ (IsShellSetting (H w) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ →
        ∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          ShellBoundsWith (H w) Φ x₀ l (shellConst L) (Set.Icc a' b') Y ∧
          ∀ s ∈ Set.Icc a' b', IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s))} ≤
      ENNReal.ofReal (C * L ^ (-D))

end QD.Shellbounds
