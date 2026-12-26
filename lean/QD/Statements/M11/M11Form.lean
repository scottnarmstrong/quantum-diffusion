module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Cube
public import QD.Defs.Setting.Inputs

/-!
# Lemma 16.5 (The sliding averages): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M11Form

/-- **Lemma 16.5** (definitions §16.1, §16.2; proof Lemma 16.5).

Clause map (paper clause; Lean form; difference and reason):

* Parameters (§16 "Fix the structural parameters of Theorem 3.3"): **Reading (DET lemmas on `Good`).** The
  parameters of `QD.GoodAtLevel` (`C_pr, ν₀, C_emp, q₀, B, γ₃ = p.γ₃, C_G`) and `C_bulk` (for `I_j`) are quantified by the prefix
  of Theorem 3.3 through L1 item 15: `∃ C_pr⁰ C_bulk⁰, ∀ C_pr C_bulk ≥`; the L1 block of `QD.Induction.Stmt` (`p : M9.Params`
  admissible with its thresholds and `C_emp`); `∃ C_G⁰, ∀ C_G ≥ C_G⁰` (so `ν₀ ≤ 10^{-16}`, is in `p.Admissible`); and
  `∃ C M₀` comes after them (constants depend on `I, c_*` and the structural parameters; a threshold on `M` absorbs "for
  large `M`"). The error bounds `𝖺_j, 𝖾_j` of the run are replaced by any `a ≤ M^{-0.45}`, `e ≤ M^{-0.41}`: the proof uses only
  these consequences of (3.3) (proof of Lemma 16.5), and Theorem 3.3's bounds cannot be hypotheses (rule 2). This is more
  general than the paper.
* "Fix a field as in (C3)": `cf` with `c_* ≤ cf`, degree `≤ 1/2`. "On the event `Good_J(H^Λ_{s_J}; 𝔡; 𝖺_j, 𝖾_j)` for a datum `𝔡 =
  (Λ, E, 𝒢, ∅)`, at every level including `j = 0`": deterministic in the input: for every `H'` with `QD.GoodAtLevel … cf j E 𝒢 []
  a e H'` and `QD.IsDatumAtLevel I M B C_bulk j Λ n E 𝒢 []`, and every positive branch `g` at `E` (unique, Proposition 5.1; `Good`
  provides one).
* "the real form": `τ = J^{-2}`, `v_* = v_*(E)`, `G = G_{s_J}(E)`, `𝒬` the sliding average with radius `ℓ_J`, `T`, `ϖ = Tᵗ𝟙`, `𝒞 =
  QD.slidingComparison`, `𝓡 = 𝒞_s - ℰ_τ` (`QD.formRemainder`).
* (16.7): `𝒞𝟙 = 𝒞ᵗ𝟙 = 0`; `‖T - Id‖ + ‖ϖ - 𝟙‖_∞ + ‖𝓡‖_τ ≤ CM^{-0.40}` (sum taken in `ℝ≥0∞` because `‖·‖_τ = QD.relNorm
  (energyForm S τ 0)` may be `∞`; finiteness is part of the claim); `‖𝒞 - 𝒞ᵗ‖_τ ≤ CJ^{-3γ₃}`.
* (16.8): "For every product partition into boxes of side lengths in `[J, 3J+3]` … `Q + k` … whenever both boxes occur,
  `‖𝓡_{Q,Q+k}‖ ≤ C min{M^{-0.40}, (1+|k|)^{-200}}`": a product partition is given by three families `π i m` (`m ∈ ℤ`) of integer
  intervals, pairwise disjoint, ordered and consecutive in `m`, with lengths in `[J, 3J+3]`, whose products `Q_m` cover `Λ`
  exactly; `Q_m + k = Q_{m+k}`; the block norm is `matOpNorm` of `𝓡` restricted to `Q × Q'` (zero elsewhere); `|k|` Euclidean.
* (16.9) `sup_x ∑_y 𝒬_yx|υ_y - 1|² + ‖T_g - Id‖² ≤ CM^{-0.90}` with
  `T_g` the transform with the cell averages of `𝒢`; (16.11) `τ‖X⁺ - K⁺‖ ≤ CM^{-0.40}` with `K⁺ = (Id - s_JS)^{-1}`
  (`QD.walkKernel` at `m_sc(E+i0)` and its conjugate, `λ = 1`), and `Id + τX⁺(Id - S)` invertible with inverse of norm `≤ 2`
  (invertibility added: the paper's bound presupposes it, and it makes `ℱ` the true transfer).

Satisfiable: `Good` holds for suitable inputs at large `M` (Theorem 3.3); with no such input the lemma is empty but true.

Uses: Lemma 16.7 ("Lemma 16.5 applies"), Proposition 16.3 ((16.7), (16.8),
(16.9), (16.11)), Proposition 17.1 (proof of Lemma 17.3, the real form at time `s_J`).

Words of the paper's proof: (G2), (3.3), Jensen, Cauchy–Schwarz; (5.34) at `Δ = 0`; (G3), Lemma 5.13; Lemma 5.16 with `r = J`;
(G4), (5.45); commutators with `x_i/J` through order 200,
(5.11), Schur test, Fourier multipliers, Lemma 6.4. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  let γ₃ := p.γ₃
  -- L1 item 15 (Theorem 3.3 prefix)
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (j n : ℕ) (Λ : Finset Site) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [] →
  ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H' →
    let J := lengthJ M B j
    let S := walkMatrix cf Λ
    let τ := tauOf J
    let s := timeOf J
    let v := vStarReal E
    ∀ g : Λ → ℂ, IsPositiveBranch H' S s E g →
      let G := shiftedResolvent H' S s (E : ℂ) g
      let 𝒬 := slidingAverage Λ (ellOf J)
      let υ := massRatio g v
      let T := slidingTransform 𝒬 υ
      let ϖ := transposeSum T
      let 𝒞 := slidingComparison S 𝒬 τ v g G
      let 𝓡 := formRemainder S τ (symPart 𝒞)
      let Xp := twoRes G Gᴴ
      let Kp := walkKernel S s (mscBoundary E) (conj (mscBoundary E))
      let F := 1 + (τ : ℂ) • (Xp * (1 - cplx S))
      -- (16.7)
      𝒞 *ᵥ (fun _ => 1) = 0 ∧ 𝒞ᵀ *ᵥ (fun _ => 1) = 0 ∧
      ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖ϖ x - 1‖) + relNorm (energyForm S τ 0) 𝓡 ≤
        ENNReal.ofReal (C * (M : ℝ) ^ (-(0.40 : ℝ))) ∧
      relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal (C * J ^ (-(3 * γ₃))) ∧
      -- (16.8)
      (∀ π : Fin 3 → ℤ → Finset ℤ,
        (∀ i m₁ m₂, m₁ ≠ m₂ → Disjoint (π i m₁) (π i m₂)) →
        (∀ i m, π i m = ∅ ∨ ∃ l h : ℤ, π i m = Finset.Icc l h ∧ J ≤ ((h - l + 1 : ℤ) : ℝ) ∧ ((h - l + 1 : ℤ) : ℝ) ≤ 3 * J + 3) →
        (∀ i m, (π i m).Nonempty → (π i (m + 1)).Nonempty → ∃ l h l' h' : ℤ,
          π i m = Finset.Icc l h ∧ π i (m + 1) = Finset.Icc l' h' ∧ l' = h + 1) →
        (∀ i m m' m'', m ≤ m' → m' ≤ m'' → (π i m).Nonempty → (π i m'').Nonempty → (π i m').Nonempty) →
        (∀ x : Site, x ∈ Λ ↔ ∀ i, ∃ m, x i ∈ π i m) →
        let Q : Site → Finset Site := fun m => Fintype.piFinset fun i => π i (m i)
        ∀ m k : Site, (Q m).Nonempty → (Q (m + k)).Nonempty →
          matOpNorm (Matrix.of fun x y : Λ => if x.1 ∈ Q m ∧ y.1 ∈ Q (m + k) then 𝓡 x y else 0) ≤
            C * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))) ∧
      -- (16.9)
      (⨆ x : Λ, ∑ y : Λ, (𝒬 y x).re * |υ y - 1| ^ 2) + matOpNorm (slidingTransform (cellAverage 𝒢) υ - 1) ^ 2 ≤
        C * (M : ℝ) ^ (-(0.90 : ℝ)) ∧
      -- (16.11)
      τ * matOpNorm (Xp - Kp) ≤ C * (M : ℝ) ^ (-(0.40 : ℝ)) ∧ IsUnit F ∧ matOpNorm F⁻¹ ≤ 2

end QD.M11Form
