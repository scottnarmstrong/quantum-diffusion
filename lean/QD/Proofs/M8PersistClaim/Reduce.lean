module

public import QD.Defs.M8.Stopping
public import QD.Proofs.M8PersistClaim.Crossing

/-!
# The three ways to fail (§13.5)

"By continuity on each open interval these improvements preclude a first crossing, and the estimates include both sides of a
correction." Along one sample path, a successful initialization that does not reach `s_fin` without a failure has a reached
side that is stopped (`BadReached`), or a time `t < s_fin` unstopped on both sides with no right neighbourhood of unstopped
times (`BadOpen`). This is `all_unstopped` applied to the left and right sides.
-/

@[expose] public section

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Some reached side of a time in `[s₀, s_fin]` is stopped. -/
def BadReached (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (sF : ℝ) : Prop :=
  ∃ t, M8.startTime ℓin ≤ t ∧ t ≤ sF ∧
    ((M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t ∧
        ¬ M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ t) ∨
      (M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t ∧
        ¬ M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ t))

/-- Some reached time `t < s_fin`, unstopped on both sides, has no right neighbourhood on which both sides are unstopped. -/
def BadOpen (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (sF : ℝ) : Prop :=
  ∃ t, M8.startTime ℓin ≤ t ∧ t < sF ∧
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t ∧
    M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ t ∧
    ¬ ∃ δ > 0, ∀ u, t < u → u < t + δ →
      M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧
        M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u

/-- A successful initialization that does not reach `s_fin` without a failure gives `BadReached` or `BadOpen`. -/
theorem bad_cases {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {qpol qstar : ℕ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {sF : ℝ}
    (hsF : M8.startTime ℓin ≤ sF)
    (h0 : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ (M8.startTime ℓin))
    (hfail : ¬ (M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF ∧
      M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ sF)) :
    BadReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF ∨
      BadOpen S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hR, hO⟩ := hne
  obtain ⟨hinit, hup, -⟩ := h0
  have hreach : ∀ t, (∀ u, M8.startTime ℓin ≤ u → u < t →
      M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧
        M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u) →
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t :=
    fun t h => ⟨hinit, hup, h⟩
  have hall := all_unstopped (sF := sF)
    (UL := M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀)
    (UR := M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀)
    (fun t h1 h2 hb => by
      by_contra hn
      exact hR ⟨t, h1, h2, Or.inl ⟨hreach t hb, hn⟩⟩)
    (fun t h1 h2 hb hl => by
      by_contra hn
      exact hR ⟨t, h1, h2, Or.inr ⟨⟨hreach t hb, hl⟩, hn⟩⟩)
    (fun t h1 h2 hb => by
      by_contra hn
      have hb' : ∀ u, M8.startTime ℓin ≤ u → u < t →
          M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧
            M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u :=
        fun u hu1 hu2 => hb u hu1 hu2.le
      exact hO ⟨t, h1, h2, ⟨hreach t hb', (hb t h1 le_rfl).1⟩, (hb t h1 le_rfl).2, hn⟩)
  have hbelow : ∀ u, M8.startTime ℓin ≤ u → u < sF →
      M8.UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧
        M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u :=
    fun u hu1 hu2 => hall u hu1 hu2.le
  exact hfail ⟨⟨hreach sF hbelow, (hall sF hsF le_rfl).1⟩, (hall sF hsF le_rfl).2⟩

end QD.M8PersistClaim
