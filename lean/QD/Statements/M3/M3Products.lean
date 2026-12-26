module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Lemma 7.6: the exact statement

Definitions
§7.3, proof Lemma 7.6.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Products

/-- **Lemma 7.6** (definitions (7.21), `u_f`, (7.22) at
§7.3; standing assumptions §7.1; proof Lemma 7.6).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt`. A pair: "`|Im z₁| = |Im z₂| = η`, with the upper parameter
first for opposite signs". It is given by two upper parameters `w₁ = E₁ + iη`, `w₂ = E₂ + iη` (`E₁, E₂ ∈ I`) and signs
`up₁, up₂`, with `up₁ = false → up₂ = false`; `z_i = w_i` or `w̄_i`. The trace fields at the upper parameters are one function
`gf : ℂ → Λ → ℂ` on the branch of Proposition 5.1, so equal parameters have equal fields; `G_s(w̄) = G_s(w)^*`.
`G_s(z_i) = Gi`. The constants of the lemma are numerical.

Clause map (paper clause; Lean form; difference and reason):
* "Under the block, trace and `X⁺` bounds of (7.2) for both parameters": `‖(G_w)_{xy}‖ ≤ R²`, `R⁻² ≤ Im g_x ≤ R²`,
  `‖X⁺(w)‖ ≤ 4h²` for `w ∈ {w₁, w₂}`, for any `R ≥ 1` (not only `R = L^{ν₀}` for large `L`). Difference: the paper's `R` is
  `L^{ν₀}`; any `R ≥ 1` is the reading of §7.3 ("we may take any `L ≥ 2` and `R ≥ 1` in the next lemma", whose hypotheses are
  those of this lemma); and also for `M3NoisealtClaim`.
* `Φ(f) = G_s(z₁) diag(f) G_s(z₂)`, `Φ̃(f) = G_s(z₂) diag(f) G_s(z₁)`: `QD.M3.productPhi G₁ G₂ f`, `productPhi G₂ G₁ f`.
* `u_f`: `QD.M3.uWeight {w₁, w₂} Xp f`, `Xp w = 𝒳(G_w, G_w^*)` ("over the distinct upper parameters underlying the pair").
* (7.23) "for every `f` and `x, y`": `‖Φ(f)‖_{2,M} ≤ R⁴h³‖f‖₂`, `‖Φ(f)_{xy}‖²_{2,M} ≤ M u_f(x) u_f(y)`,
  `‖u_f‖₂ ≤ 16h²‖f‖₂` (`‖·‖_{2,M} = QD.M3.normSchattenM M 2`).
* (7.24) "for `‖f‖_∞ ≤ 1`": `max(‖PₓΦ(f)‖_{2,M}, ‖Φ(f)Pₓ‖_{2,M}) ≤ R⁴h³` (as two bounds), `‖Φ(f)_{xy}‖ ≤ R⁴h²`.
* (7.25) "for the test of (7.22)" (a conjugate pair `z₂ = z̄₁`: `w₁ = w₂`, `up₁ = true`, `up₂ = false`;
  `f = 𝟙_𝒜`, `P_𝒜 = orbProjSet M 𝒜`): `‖Φ(f)‖_{2,M} = ‖GP_𝒜‖²_{4,M} ≤ R²h²√b_f` with `b_f = QD.M3.boxMass X⁺ f`.
* "The same estimates hold for `Φ̃`, with `P_𝒜G` in the last formula": all clauses for `Φ̃`.
* the identity `b_f = fᵗX⁺f = ‖P_𝒜GP_𝒜‖²_{2,M}` of (7.22) (stated in the definition; used by Lemma 7.9 and
  the proof of Lemma 13.10).

Uses: Lemma 7.7 (proof of Lemma 13.8: the two bounds of (7.23), (7.24), (7.25)), Lemma 7.8
(proof of Lemma 13.9), Lemma 7.9 ("both compressed products are dominated by `R²h²P_f Im G P_f`").

Not vacuous: at `H' = 0`, `g = msc(w)𝟙` (so `G = msc(w) Id`) the bounds hold for `R` large (`DataBounds` is exhibited in
`QD/Defs/M3/Examples.lean`).

Words of the paper's proof: `‖diag(f)G‖_{2,M} ≤ R²h‖f‖₂` by (7.6); Cauchy–Schwarz over the middle site; one-parameter norms
for `u_f`; restriction of (7.6); compression of (7.8) to `𝒜` and eigenvalue monotonicity. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) →
  ∀ gf : ℂ → Λ → ℂ,
    let S := walkMatrix c Λ
    let w₁ : ℂ := ⟨E₁, η⟩
    let w₂ : ℂ := ⟨E₂, η⟩
    (∀ w ∈ ({w₁, w₂} : Set ℂ), M4.IsStabilityBranch H' S s w (gf w)) →
    let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun w => shiftedResolvent H' S s w (gf w)
    let Xp : ℂ → Matrix Λ Λ ℂ := fun w => twoRes (Gf w) (Gf w)ᴴ
    let G₁ := if up₁ then Gf w₁ else (Gf w₁)ᴴ
    let G₂ := if up₂ then Gf w₂ else (Gf w₂)ᴴ
    let h : ℝ := heightLength (1 - s) η
    let n2 : (Λ → ℂ) → ℝ := fun f => √(M3.euclidNormSq f)
    ∀ R : ℝ, 1 ≤ R →
    (∀ w ∈ ({w₁, w₂} : Set ℂ), (∀ x y, matOpNorm (block (Gf w) x y) ≤ R ^ 2) ∧
      (∀ x, (R ^ 2)⁻¹ ≤ (gf w x).im ∧ (gf w x).im ≤ R ^ 2) ∧ matOpNorm (Xp w) ≤ 4 * h ^ 2) →
    let uf : (Λ → ℂ) → Λ → ℝ := M3.uWeight {w₁, w₂} Xp
    -- (7.23), (7.24) for `Φ` and `Φ̃`
    (∀ Φ ∈ ({M3.productPhi G₁ G₂, M3.productPhi G₂ G₁} : Set ((Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      (∀ f : Λ → ℂ,
        M3.normSchattenM M 2 (Φ f) ≤ R ^ 4 * h ^ 3 * n2 f ∧
        (∀ x y, M3.normSchattenM M 2 (block (Φ f) x y) ^ 2 ≤ M * uf f x * uf f y) ∧
        √(∑ x, uf f x ^ 2) ≤ 16 * h ^ 2 * n2 f) ∧
      ∀ f : Λ → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        (∀ x, M3.normSchattenM M 2 (siteProj M x * Φ f) ≤ R ^ 4 * h ^ 3 ∧
          M3.normSchattenM M 2 (Φ f * siteProj M x) ≤ R ^ 4 * h ^ 3) ∧
        ∀ x y, matOpNorm (block (Φ f) x y) ≤ R ^ 4 * h ^ 2) ∧
    -- (7.22), (7.25) for a conjugate pair
    (w₁ = w₂ → up₁ = true → up₂ = false → ∀ 𝒜 : Finset (Fin 3 → ℤ),
      let G := Gf w₁
      let f : Λ → ℂ := indicator 𝒜
      let P𝒜 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M 𝒜
      let bf := M3.boxMass (Xp w₁) f
      bf = M3.normSchattenM M 2 (P𝒜 * G * P𝒜) ^ 2 ∧
      M3.normSchattenM M 2 (M3.productPhi G Gᴴ f) = M3.normSchattenM M 4 (G * P𝒜) ^ 2 ∧
      M3.normSchattenM M 4 (G * P𝒜) ^ 2 ≤ R ^ 2 * h ^ 2 * √bf ∧
      M3.normSchattenM M 2 (M3.productPhi Gᴴ G f) = M3.normSchattenM M 4 (P𝒜 * G) ^ 2 ∧
      M3.normSchattenM M 4 (P𝒜 * G) ^ 2 ≤ R ^ 2 * h ^ 2 * √bf)

end QD.M3Products
