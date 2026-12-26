module

public import QD.Proofs.M8Square.Sides
public import QD.Lib.M8Stretch.StopPath

/-!
# Lemma 13.10: the clauses of the stop on a stretch and the last reached side there

§13.2. On a stretch `[s_a, s_b]` without corrections strictly inside (`hcons`), the comparison
path is `Ĥ_u + C` (`C = H_{s_a} - Ĥ_{s_a}`) on `[s_a, s_b)` (right values) and on `(s_a, s_b]` (left limits), and the top
order is that of `s_a` (`QD.Lib.M8Stretch.comparisonPath(Left)_stretch`, `correctionsAfter/From_stretch`). So the clause
predicate of the stop on the stretch, `clauseAt` (the clauses at `u` for the input `Ĥ_u + C`), is `UnstoppedRight` on
`[s_a, s_b)` and `UnstoppedLeft` on `(s_a, s_b]` (`clauseAt_iff_right`, `clauseAt_iff_left`). With the first failure `τ` of
`clauseAt` and `RR s_a`, the last reached side `p*` below a target `(s, side)` of the stretch has time `min s τ`, input
`Ĥ_{p*} + C` (`last_stretch`), and is `(s_a, true)` if `τ = s_a`.
-/

@[expose] public section

namespace QD.M8Square

open QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clauses of the stop at `u` along the free path `Ĥ_u + C` of the stretch starting at `s_a`, with its top order. -/
def clauseAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ)
    (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (sa u : ℝ) : Prop :=
  M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hhat (M8.startTime ℓin)) g₀ u
    (Hhat u + (M8.comparisonPath ℓ ℓin Hhat Ytilde sa - Hhat sa)) (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa))

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
  {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {sa sb : ℝ}

lemma clauseAt_iff_right (hL : 1 ≤ ℓin) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {u : ℝ}
    (hu : sa ≤ u) (hub : u < sb) :
    clauseAt S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ sa u ↔ M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u := by
  rw [clauseAt, M8.UnstoppedRight, comparisonPath_stretch hL hcons hu hub, correctionsAfter_stretch hcons hu hub]

lemma clauseAt_iff_left (hL : 1 ≤ ℓin) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {u : ℝ}
    (hu : sa < u) (hub : u ≤ sb) :
    clauseAt S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ sa u ↔ M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u := by
  rw [clauseAt, M8.UnstoppedLeft, comparisonPathLeft_stretch hL hcons hu hub, correctionsFrom_stretch hcons hu hub]

lemma reachedLeft_iff (t : ℝ) :
    M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t ↔
      (M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat (M8.startTime ℓin)) ∧
        ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hhat (M8.startTime ℓin)) S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) ∧
      ∀ u, M8.startTime ℓin ≤ u → u < t → M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧
        M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u :=
  and_assoc.symm

end QD.M8Square
