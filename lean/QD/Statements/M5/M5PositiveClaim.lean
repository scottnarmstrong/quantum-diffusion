module

public import QD.Defs.M5.Linear

/-!
# Text claim `M5PositiveClaim` ((9.10), (9.11)): the exact statement

Source: §9.2.
-/

@[expose] public section

open scoped Matrix

namespace QD.M5PositiveClaim

/-- **Text claim `M5PositiveClaim`**, §9.2, with the consequence (9.11).

Setting as in `QD.Products.Stmt`: `H'` Hermitian on a finite `ι`, `Im z > 0`, coordinates `𝓘`, `Y`, `𝒦 = Y⁻¹`, `Γ = -Im 𝒦`.

Clause map (paper clause; Lean form; difference and reason):

* ((9.10)) "We apply the first assertion [of Proposition 9.3] to `Y` and to `-𝒦`, obtaining `ς(Im Y) ≤ ς(Y)`,
  `ς(Γ) ≤ ς(𝒦)`": `QD.varsigma (Im Y) ≤ QD.varsigma Y` and `QD.varsigma Γ ≤ QD.varsigma 𝒦`.
* ((9.11), printed in the running text after the claim and used with it by Proposition 13.3, §9.6) "for every
  pair of integers `q, k` with `1 ≤ q ≤ k ≤ k_Ω`, `∏_{j=1}^k λ_j(Im Y) ≤ ς(Y)² ς(𝒦) λ_q(Γ)^{k-q+1}`": literally, with
  `k_Ω = |𝓘|` and `QD.eigDesc`.

Satisfiable and not vacuous: `H' = 0`, `z = i` (all matrices are multiples of `Id`).

Uses: Lemma 9.10 (`ς(Im Y) ≤ e^{Mb}`), Proposition 13.3 (§13, with (9.11) ).

Words of the paper: the first assertion of Proposition 9.3 (with `Im(-𝒦) = Γ ⪰ 0`, `M5ImaginaryClaim`); the product of the
first
`q - 1` eigenvalues of `Γ` is at most `ς(Γ)`, each later one at most `λ_q(Γ)`; (9.9). -/
def Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ), H.IsHermitian → ∀ z : ℂ, 0 < z.im → ∀ I : Finset ι,
    varsigma (matImPart (compressedResolvent H z I)) ≤ varsigma (compressedResolvent H z I) ∧
    varsigma (compressionGamma H z I) ≤ varsigma (compressionInverse H z I) ∧
    ∀ q k : ℕ, 1 ≤ q → q ≤ k → k ≤ I.card →
      ∏ j ∈ Finset.Icc 1 k, eigDesc (matImPart (compressedResolvent H z I)) j ≤
        varsigma (compressedResolvent H z I) ^ 2 * varsigma (compressionInverse H z I) *
          eigDesc (compressionGamma H z I) q ^ (k - q + 1)

end QD.M5PositiveClaim
