module

public import QD.Defs.M1.Matrices

/-!
# Inequalities for Schatten norms of complex matrices

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance
`Matrix.Norms.L2Operator`, `Matrix.l2_opNorm_def`), the paper's `‖·‖` (§1.2); for square matrices it is
`QD.matOpNorm` (checked: `‖A‖ = QD.matOpNorm A` by `rfl` after unfolding).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.SchattenInequalities

/-- **Schatten norms: triangle inequality, adjoint invariance, Hölder for products, trace Hölder, the ideal property, and
`‖Z‖ ≤ ‖Z‖_p`.**

Source: R. Bhatia, *Matrix Analysis* (Springer GTM 169, 1997), Ch. IV (unitarily invariant norms; the Schatten `p`-norms are
norms for `p ≥ 1`, symmetric gauge functions of the singular values, and satisfy Hölder's inequality
`‖AB‖_r ≤ ‖A‖_p ‖B‖_q` for `1/r = 1/p + 1/q`, and `|tr AB| ≤ ‖A‖_p ‖B‖_q` for conjugate exponents, including `p = 1`,
`q = ∞`); B. Simon, *Trace ideals and their applications* (2nd ed., AMS 2005), Ch. 2. The paper's norm is the unnormalized
`‖Z‖_p = (Tr |Z|^p)^{1/p}`, `|Z| = (Z^*Z)^{1/2}`, `1 ≤ p < ∞` (§6.3), which is `QD.schattenNorm p Z` (rectangular `Z`, through the
eigenvalues of `Z^*Z`).

The paper uses these as standard facts: (Lemma 6.4) "Let `‖·‖_⋆` be the operator norm or a Schatten norm" (the proof of
Lemma 6.4 uses that it is a norm, invariant under multiplication by unitaries on both sides, also on direct sums);
(proof of Lemma 6.7) "Trace Hölder with exponents `q/(q-1), q`"; (proof of Lemma 10.9) the nuclear norm of the gradient
paired against the bracket; (proof of Lemma 8.15) "the operator norm is at most the Schatten norm";
`‖PΦ₀P'‖_{2q} ≤ 𝖿^{1/20} R ‖G‖` (ideal property and rank); (proof of Lemma 10.8) "`M^{-1/8}‖Im G_xx‖_8 ≤ √Y_xx` by Hölder's
inequality" (adjoint invariance, triangle inequality, Hölder); (proof of Lemma 13.10) factoring `P_f ΔG P_f` with outer factors
`P_f Ψ_j^{1/2}` in normalized fourth norms (Hölder for products, `r = 2`, `p = q = 4`, with a middle operator-norm factor).

Clause map (source clause; Lean form; difference and reason). Index types `l m n : Type`, finite with decidable equality.
* triangle inequality, `p ≥ 1`: `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p` for `A, B : m × n`.
* `‖Z^*‖_p = ‖Z‖_p` (`Z^*Z` and `ZZ^*` have the same nonzero eigenvalues), `p ≥ 1`.
* Hölder for products: `‖AB‖_r ≤ ‖A‖_p ‖B‖_q` for `p, q ≥ 1`, `r > 0`, `1/r = 1/p + 1/q`, `A : l × m`, `B : m × n`. For `r < 1`,
  `‖·‖_r` (defined by the same formula) is a quasi-norm; Hölder still holds (Bhatia, Ch. IV). The paper's `p < ∞` is kept: the
  operator-norm endpoint is the ideal clause.
* trace Hölder: `|Tr(AB)| ≤ ‖A‖_p ‖B‖_q` for `1 < p, q`, `1/p + 1/q = 1`, `A : m × n`, `B : n × m`; and the endpoint
  `|Tr(AB)| ≤ ‖A‖_1 ‖B‖` (nuclear against operator norm).
* ideal property: `‖AZ‖_p ≤ ‖A‖ ‖Z‖_p` and `‖ZB‖_p ≤ ‖Z‖_p ‖B‖`, `p ≥ 1`; with unitary `A, B` this is the unitary invariance used in
  Lemma 6.4.
* `‖Z‖ ≤ ‖Z‖_p`, `p ≥ 1`.
* Not stated: the monotonicity `‖Z‖_q ≤ ‖Z‖_p` (`p ≤ q`) and `‖Z‖_p ≤ rank^{1/p - 1/q} ‖Z‖_q` (scalar inequalities on the singular
  values, used inside Lemma 6.7 and the proof of Lemma 10.8, which the paper proves by "Hölder's inequality over the nonzero
  singular values"); they are elementary once the singular values are in hand.

Uses: §6.4 (Lemma 6.4) (Lemma 6.7), proof of Lemma 8.15, proof of Lemma 8.18
(Lemma 8.15, Lemma 8.18), §10.2, proof of Lemma 10.9, proof of Lemma 13.10; through Lemma 6.7 and Lemma 6.4
every Schatten test of §§7–9.

Satisfiable and not vacuous: every clause quantifies over all matrices under exponent conditions that `p = q = 2`, `r = 1`
satisfy; the norms are defined for every matrix (`Real.rpow` of nonnegative eigenvalues), with no junk value at `p ≥ 1`. -/
def Stmt : Prop :=
  ∀ (l m n : Type) [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    (∀ p : ℝ, 1 ≤ p → ∀ A B : Matrix m n ℂ, schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ Z : Matrix m n ℂ, schattenNorm p Zᴴ = schattenNorm p Z) ∧
    (∀ p q r : ℝ, 1 ≤ p → 1 ≤ q → 0 < r → 1 / r = 1 / p + 1 / q → ∀ (A : Matrix l m ℂ) (B : Matrix m n ℂ),
      schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B) ∧
    (∀ p q : ℝ, 1 < p → 1 < q → 1 / p + 1 / q = 1 → ∀ (A : Matrix m n ℂ) (B : Matrix n m ℂ),
      ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B) ∧
    (∀ (A : Matrix m n ℂ) (B : Matrix n m ℂ), ‖(A * B).trace‖ ≤ schattenNorm 1 A * ‖B‖) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ (A : Matrix l m ℂ) (Z : Matrix m n ℂ), schattenNorm p (A * Z) ≤ ‖A‖ * schattenNorm p Z) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ (Z : Matrix l m ℂ) (B : Matrix m n ℂ), schattenNorm p (Z * B) ≤ schattenNorm p Z * ‖B‖) ∧
    ∀ p : ℝ, 1 ≤ p → ∀ Z : Matrix m n ℂ, ‖Z‖ ≤ schattenNorm p Z

/-- The exponent conditions are satisfiable: `p = q = 2`, `r = 1` for products, `p = q = 2` for the trace. -/
example : (1 : ℝ) / 1 = 1 / 2 + 1 / 2 ∧ (1 : ℝ) / 2 + 1 / 2 = 1 := by
  norm_num

end QD.SchattenInequalities
