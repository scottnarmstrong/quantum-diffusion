module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Model.Conductance
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Claim `AvNormClaim` (the averaged norm of covariant random operators, (20.8)): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.AvNormClaim

/-- **Claim `AvNormClaim`**, proof of Lemma 20.4 (Step 2 of the proof of Lemma 20.4).

Paper: "The law of `(c, H)` is invariant under translations by (C1), since translating the conditional Gaussian law in (H)
translates its variance profile. For a bounded random operator `Φ` on `𝓗` let `‖Φ‖²_av := E M^{-1} ∑_x ‖Φ_{x0}‖²_HS`. We consider
operators for which translating the sample and both site indices by the same vector multiplies the blocks by a deterministic
character of that vector. Products and adjoints have this property. Since the character has modulus one, the starting site in
this norm can be chosen arbitrarily and `‖Φ^*‖²_av = … = ‖Φ‖²_av`. Consequently, for three such operators with `‖Φ_j‖ ≤ b_j`
almost surely for deterministic `b_j`, (20.8) `‖Φ₁ΦΦ₂‖_av ≤ b₁b₂‖Φ‖_av`. … This argument allows the factors to
depend on the same sample."

Clause map (paper clause; Lean form; difference and reason):

* The model: `IsAdmissibleLaw μc …`, `(Ω, P, c, H)` with `IsProbabilityMeasure P`, `P.map c = μc`, `IsConditionalHamiltonian`.
* "random operator", "translating the sample": an operator-valued function `T : Cond × Mat M → (𝓗 →L 𝓗)` of the sample `(c, H)`,
  evaluated at `(c ω, H ω)`, with measurable blocks (side condition: the paper's expectations presuppose measurability). The
  translation of a sample by `v` is `τ_v(c, H) = (translate v c, H((·.1 + v, ·.2), (·.1 + v, ·.2)))` (`(τ_v H)_{xy} = H_{x+v,y+v}`).
* "multiplies the blocks by a deterministic character of that vector" (covariance): `∃ θ : Site → ℂ`, `|θ v| = 1`, and for every
  `v`, `P`-a.s., `T(τ_v s)_{xy} = θ(v) T(s)_{x+v,y+v}` for all `x, y`.
* "`‖Φ‖²_av`": `avNormSq P (T ∘ (c, H))`; its side condition "the sum and the expectation are finite" is the predicate
  `Fin` (a.s. summability and integrability) and is a hypothesis on `Φ` and a conclusion for the products and adjoints.
* (a) "The law of `(c, H)` is invariant under translations": `P.map (τ_v ∘ (c, H)) = P.map (c, H)`.
* (b) "Products and adjoints have this property": covariance of `T^*` and of `T ∘ T'`.
* (c) "the starting site in this norm can be chosen arbitrarily and `‖Φ^*‖²_av = ‖Φ‖²_av`": for covariant `T` with `Fin T`, for
  every `y` the column at `y` has the same finite average, and `Fin T^*`, `avNormSq T^* = avNormSq T`.
* (d) (20.8): covariant `T₁, T, T₂` with `‖T_j‖ ≤ b_j` a.s.: `Fin (T₁TT₂)` and
  `√avNormSq(T₁TT₂) ≤ b₁b₂ √avNormSq T`.

Not vacuous: `T = 0` and `T = 1` are covariant (`θ = 1`) and satisfy `Fin`.

Uses: Lemma 20.4 (Step 3 ), Lemma 20.5 (Step 3 ).

Words of the paper's proof: translate by `-x` in each summand; left multiplication column by column, right multiplication by
adjoints. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ (M : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
    IsProbabilityMeasure P → P.map c = μc → IsConditionalHamiltonian M P c H →
  let smp : Ω → Cond × Mat M := fun w => (c w, H w)
  let τ : Site → Cond × Mat M → Cond × Mat M := fun v s => (translate v s.1, fun a b => s.2 (a.1 + v, a.2) (b.1 + v, b.2))
  let Meas : (Cond × Mat M → Hil M →L[ℂ] Hil M) → Prop := fun T =>
    ∀ x y : Site, Measurable fun s => siteBlock M (T s) x y
  let IsCov : (Cond × Mat M → Hil M →L[ℂ] Hil M) → Prop := fun T =>
    ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧
      ∀ v : Site, ∀ᵐ w ∂P, ∀ x y : Site, siteBlock M (T (τ v (smp w))) x y = θ v • siteBlock M (T (smp w)) (x + v) (y + v)
  let col : (Cond × Mat M → Hil M →L[ℂ] Hil M) → Site → Ω → ℝ := fun T y w =>
    (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T (smp w)) x y) ^ 2
  let FinAt : (Cond × Mat M → Hil M →L[ℂ] Hil M) → Site → Prop := fun T y =>
    (∀ᵐ w ∂P, Summable fun x : Site => hsNorm (siteBlock M (T (smp w)) x y) ^ 2) ∧ Integrable (col T y) P
  let av : (Cond × Mat M → Hil M →L[ℂ] Hil M) → ℝ := fun T => avNormSq P fun w => T (smp w)
  let adj : (Cond × Mat M → Hil M →L[ℂ] Hil M) → Cond × Mat M → Hil M →L[ℂ] Hil M := fun T s =>
    ContinuousLinearMap.adjoint (T s)
  -- (a)
  (∀ v : Site, P.map (fun w => τ v (smp w)) = P.map smp) ∧
  -- (b)
  (∀ T T' : Cond × Mat M → Hil M →L[ℂ] Hil M, IsCov T → IsCov T' →
    IsCov (adj T) ∧ IsCov fun s => T s ∘L T' s) ∧
  -- (c)
  (∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, Meas T → IsCov T → FinAt T 0 →
    (∀ y : Site, FinAt T y ∧ ∫ w, col T y w ∂P = av T) ∧ FinAt (adj T) 0 ∧ av (adj T) = av T) ∧
  -- (d)
  ∀ (T₁ T T₂ : Cond × Mat M → Hil M →L[ℂ] Hil M) (b₁ b₂ : ℝ),
    Meas T₁ → Meas T → Meas T₂ → IsCov T₁ → IsCov T → IsCov T₂ →
    (∀ᵐ w ∂P, ‖T₁ (smp w)‖ ≤ b₁) → (∀ᵐ w ∂P, ‖T₂ (smp w)‖ ≤ b₂) → FinAt T 0 →
      let T₃ : Cond × Mat M → Hil M →L[ℂ] Hil M := fun s => T₁ s ∘L T s ∘L T₂ s
      FinAt T₃ 0 ∧ Real.sqrt (av T₃) ≤ b₁ * b₂ * Real.sqrt (av T)

end QD.AvNormClaim
