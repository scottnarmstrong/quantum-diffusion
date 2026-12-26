module

public import QD.Defs.M9.Event
public import QD.Defs.M4.Setting

/-!
# The extra facts at the energy: the block of the event and the base level

 The proofs of Lemma 14.20 and Lemma 14.21 establish, besides their stated
conclusions, the small normalized conjugate error at `E` and the middle profile and the block tails at every branch within
`2J^{-10}` of `E` (proof of Lemma 14.20 and the proof of Lemma 14.21). At levels `j ≥ 1` this block `ExtraBlock` is the
conclusion
of the claim `M9FullextraClaim` (`QD.M9FullextraClaim.Stmt`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace QD.M9EventClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block for the input `H`, the positive branch `g` at `E`, the constant
`C`, the bound `ε` and the tail precision `N`: the normalized conjugate error `τ‖X⁺ - K⁺‖ ≤ ε` at `E`, and at every branch
`gz` at a parameter `z` with `Im z ≥ 0` within `2J^{-10}` of `E` (real only at `E`) the middle profile `‖(G_z)_{xy}‖ ≤
CJ^{γ₁}p_J(x, y)` of order `q_mid` and both absolute block sums of `G_z` beyond `J^{1+γ₄/4}` at most `n^{-N}`. -/
def ExtraBlock (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr J : ℝ) (n : ℕ) (E C ε N : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let s := timeOf J
  let τ := tauOf J
  let G := shiftedResolvent H S s (E : ℂ) g
  let m := mscBoundary E
  τ * matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ ε ∧
  ∀ (z : ℂ) (gz : Λ → ℂ), 0 ≤ z.im → ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) → (z.im = 0 → z = E) →
    M4.IsStabilityBranch H S s z gz →
    (∀ x y : Λ, matOpNorm (block (shiftedResolvent H S s z gz) x y) ≤ C * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
    BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) (shiftedResolvent H S s z gz)

/-- **The extra fact at level zero**: the prefix of `QD.M9Base.Stmt` with the block of
§1.3(a) at the positive branch at level zero, failure at most `δ n^{-D_raw}`. -/
def BaseExtra : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ Cbase : ℝ,
  ∀ Draw : ℝ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk 0 Λ n E 𝒢 [] →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B 0
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W (timeOf J).toNNReal ω) S (timeOf J) E g ∧
        ExtraBlock S p Cpr J n E Cbase ε N (hermitianBM S W (timeOf J).toNNReal ω) g} ≤
      ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw))

end QD.M9EventClaim
