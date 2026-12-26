module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.Model.Hamiltonian
public import QD.Defs.M13.Solution
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 3.7 (Evolution between two sites): the exact statement

Source: §3.5.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Evolution

/-- **Proposition 3.7**, with (3.4) (§3.5).

Clause map (paper clause; Lean form; difference and reason):
* Standing assumptions of §3.4: (C1)–(C3) (`IsAdmissibleLaw μc cstar R`) and (H): every probability space carrying
  `(cf, H)` with `P.map cf = μc` and `IsConditionalHamiltonian M P cf H`, and every family `Φ` of Borel calculi of the closures
  of `H w` (a.s.; such families exist, see `QD.Coefficients.Stmt`). `F(H) = Φ F`, `e^{-itH} = QD.evol Φ t`.
* "Let `F ∈ C^∞_c((-2,2))` be real": `F : ℝ → ℝ`, `ContDiff ℝ ∞ F`, `tsupport F ⊆ Ioo (-2) 2` (compact support follows).
* "There are `b, c > 0` and `M_0 < ∞`, depending only on `F` and the law of `c`, and for every `M ≥ M_0` a constant `C_M`":
  `∃ b c M₀, 0 < b ∧ 0 < c`, then `∃ CM : ℕ → ℝ` (one constant for each `M`), all after `μc` and `F`.
* "such that for all large integers `r`": `∀ M ≥ M₀, ∃ r₀ : ℕ, ∀ r ≥ r₀`, before the probability space (the threshold
  depends on `M` and the data only).
* `𝒟_M` ((3.4), §3.5): for `M ≥ M_0` "as in Proposition 3.6", `𝒟_M(λ) = 2v_*(λ) a_M(λ)/ρ_M(λ)` is characterized
  `QD.IsDiffusionMatrix P Φ λ`. The statement is for every `D : ℝ → Matrix` with `IsDiffusionMatrix P Φ λ (D λ)`
  for `λ ∈ supp F`. This is the reading of "it does not depend on the interval `I ∋ E` used in the construction" (the
  readers' watch item): no interval enters, and `𝒟_M` is unique (`QD.DMIndepClaim.Stmt`). It exists for `M` above the threshold of
  Proposition 3.6 on an interval containing `supp F` (`QD.Coefficients.Stmt`), and it is deterministic there.
* "with probability at least `1 - C_M r^{-3}`" (Proposition 3.7): the outer measure of the failure set is `≤ C_M r^{-3}`.
* "simultaneously for `|t| ≤ 1`, `|q| ≤ r^b` and `|x|, |y| ≤ r`": inside the event, `∀ t q x y` (`q : ℝ³`, Euclidean norm;
  `Site.norm`).
* "Here `G(λ+i0)` is given by Proposition 3.4 on a compact interval containing `supp F`" (§3.5): the event contains
  the existence of the boundary blocks `G_{xy}(λ+i0)` for all `x, y` and `λ ∈ supp F` (added: the integral below reads them; they
  exist a.s. by Proposition 3.4 (ii)), and the bound is stated for every family `G0` of them (unique).
  `[Im G]_{xy}(λ+i0) = (G_{xy} - G_{yx}^*)(λ+i0)/(2i)`, entrywise `(G0 x y λ o o' - conj (G0 y x λ o' o))/(2i)`.
* "`‖P_x F(H) e^{ir²tH} 𝗆_q e^{-ir²tH} F(H) P_y - (e^{iq·x/r}/π) ∫_{supp F} F(λ)² e^{-|t| q·𝒟_M(λ) q} [Im G]_{xy}(λ+i0) dλ‖
  ≤ C_M r^{-c}`" (Proposition 3.7): the block `QD.siteBlock M T x y` (`P_x T P_y` as an `M × M` matrix) of
  `T = F(H) e^{ir²tH} 𝗆_q e^{-ir²tH} F(H)` (`𝗆_q = QD.phaseMultiplier M q r` ), the integral taken entrywise
  (`Matrix.of`), `q·𝒟q = QD.quadForm 𝒟 q`, operator norm `QD.matOpNorm`. Added conjunct: the entries of the integrand are
  integrable on `supp F` (otherwise the Bochner integral would be the junk value `0`); they are, the boundary values being
  continuous and `𝒟_M` Hölder.

Uses: Theorem 1, Theorem 2 (for `F = F_0`; summable `C_M r^{-3}`, Borel–Cantelli, summed over the
finite support of `u`; (4.4)).

Not vacuous: constant conductances, any real `F ∈ C^∞_c((-2,2))`, e.g. `0` or a bump. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo (-2) 2 →
  ∃ b c M₀ : ℝ, 0 < b ∧ 0 < c ∧ ∃ CM : ℕ → ℝ, ∀ M : ℕ, M₀ ≤ M → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
    P.map cf = μc → IsConditionalHamiltonian M P cf H →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
    ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ s ∈ tsupport F, IsDiffusionMatrix P Φ s (D s)) →
      let FC : ℝ → ℂ := fun s => (F s : ℂ)
      let IsBV : Ω → (Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) → Prop := fun w G0 =>
        ∀ x y : Site, ∀ s ∈ tsupport F, IsBoundaryBlock (Φ w) s x y (G0 x y s)
      P {w | ¬ ((∃ G0, IsBV w G0) ∧
        ∀ G0, IsBV w G0 →
        ∀ t : ℝ, |t| ≤ 1 → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ b → ∀ x y : Site, Site.norm x ≤ r → Site.norm y ≤ r →
          let integrand : ℝ → Fin M → Fin M → ℂ := fun s o o' =>
            ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
              ((2 * Complex.I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o)))
          (∀ o o' : Fin M, IntegrableOn (fun s => integrand s o o') (tsupport F)) ∧
          matOpNorm (siteBlock M (Φ w FC * evol (Φ w) (-((r : ℝ) ^ 2 * t)) * phaseMultiplier M q r *
                evol (Φ w) ((r : ℝ) ^ 2 * t) * Φ w FC) x y -
              (Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
                Matrix.of fun o o' => ∫ s in tsupport F, integrand s o o') ≤
            CM M * (r : ℝ) ^ (-c))} ≤
        ENNReal.ofReal (CM M * (r : ℝ) ^ (-3 : ℝ))

end QD.Evolution
