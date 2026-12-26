module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Lemma 5.15: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1Grid

/-- **Lemma 5.15**.

Setting as in `QD.M1Recover.Stmt`: `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`; a real conjugate pair `(v, X)` at a
real energy `E` (`|E| < 2`) and time `s ∈ [0, 1)`, `τ = 1 - s`, `h = τ^{-1/2}` (`heightLength τ 0`), with defined transfer
(`IsUnit (1 + τX(1 - S))`). Constants: "the constants may depend also on the bound for `R/h`": `∀ c_* C₁, ∃ c₀ C`, `C₁` the bound in
`R ≤ C₁h`.

Clause map (paper clause; Lean form; difference and reason):
* "Keep `v, X` fixed at a real conjugate pair with defined transfer": as in the setting.
* "Let `T, T̃` correspond to two grids whose cells lie in boxes of largest side length at most `R`, with `1 ≤ R ≤ Ch`": grids
  `𝒢, 𝒢̃` (`Finpartition Λ`); every cell `Q` lies in a box `box lo hi` with every side `≤ R`; `1 ≤ R ≤ C₁h`;
  `T = transformT (cellAverage 𝒢) τ 0 v_* v`, `T̃` likewise.
* "If both transforms are within `c` of `Id`": `‖T - 1‖ ≤ c₀`, `‖T̃ - 1‖ ≤ c₀`.
* "`ε̃(τ) ≤ ε(τ) + C(R/h)(‖T - Id‖ + ‖T̃ - Id‖)(1 + ε(τ))`" ((5.53)): `ε = relError S τ T X`, `ε̃ = relError S τ T̃ X`, in
  `[0, ∞]`.
* Added conclusion (the estimate of the proof, proof of Lemma 5.15, used by Lemma 5.16 : "The argument for `[T]` in the proof
  of Lemma 5.15 gives `‖(T̃ - T)w‖ ≤ CR‖T̃ - T‖‖(Id - S)^{1/2}w‖`"): for every `R ≥ 1`, every complex site matrix `D` with
  `D𝟙 = 0` and range `R` (`SiteHasRange R D`), and every complex `w`:
  `‖Dw‖₂ ≤ C R ‖D‖ (Re⟨w, (Id - S)w⟩)^{1/2}`. The proof states it for `D = [T]` (range `≤ 2R` for grids with cells in boxes of
  side `≤ R`, `[T]𝟙 = 0`); Lemma 5.16 uses it for `D = T̃ - T` with general averages of range `R`; the general form is what the
  proof shows (only `D𝟙 = 0`, the range and the norm are used). It does not need `R ≤ C₁h`.

Uses: Lemma 5.16, Lemma 14.16 (§14.11), Proposition 12.4, Proposition 12.3
(proof of Proposition 12.4: "Lemma 5.15 at length `J`, with boxes of side `CJ^{0.6}`").

Not vacuous: the reference pair (`v = v_*𝟙`, `T = T̃ = Id`, `ε = 0`) and the singleton grid (cells of side `1 ≤ R`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ C₁ : ℝ, 1 ≤ C₁ →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let S := walkMatrix c Λ
    -- the estimate of the proof
    (∀ R : ℝ, 1 ≤ R → ∀ D : Matrix Λ Λ ℂ, D *ᵥ (fun _ => 1) = 0 → SiteHasRange R D → ∀ w : Λ → ℂ,
      √(∑ x, ‖(D *ᵥ w) x‖ ^ 2) ≤ C * R * matOpNorm D * √((star w ⬝ᵥ ((1 - cplx S) *ᵥ w)).re)) ∧
    -- (5.53)
    ∀ E : ℝ, -2 < E → E < 2 →
    ∀ s : ℝ, 0 ≤ s → s < 1 →
    ∀ (v : Λ → ℝ) (X : Matrix Λ Λ ℝ), (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) →
      let τ : ℝ := 1 - s
      let h : ℝ := heightLength τ 0
      let vc : Λ → ℂ := fun x => (v x : ℂ)
      WardPair S τ 0 vc (cplx X) →
      IsUnit (1 + (τ : ℂ) • (cplx X * (1 - cplx S))) →
      ∀ R : ℝ, 1 ≤ R → R ≤ C₁ * h →
      ∀ 𝒢 𝒢' : Finpartition Λ,
        (∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R) →
        (∀ Q ∈ 𝒢'.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R) →
        let T := transformT (cellAverage 𝒢) τ 0 (vStarReal E : ℂ) vc
        let T' := transformT (cellAverage 𝒢') τ 0 (vStarReal E : ℂ) vc
        matOpNorm (T - 1) ≤ c₀ → matOpNorm (T' - 1) ≤ c₀ →
        relError S τ T' (cplx X) ≤
          relError S τ T (cplx X) +
            ENNReal.ofReal (C * (R / h) * (matOpNorm (T - 1) + matOpNorm (T' - 1))) * (1 + relError S τ T (cplx X))

end QD.M1Grid
