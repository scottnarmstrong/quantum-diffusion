module

public import QD.Proofs.M9Transport.ChainStep

/-!
# Lemma 14.8, Step 3: the whole chain for one sample

"Start with Proposition 13.2 … Suppose at some step that `Y` is bounded by `L` times the current imaginary compression
plus `δ Id`, starting with `δ = 0`. By Step 2 and (14.8), `Y ⪯ Φ - LY''` … Lemma 9.12 … replaces `Y` by a
matrix below both `Φ` and `Y`."

`chain_det`: cubes `Λ'₀ ⊆ Λ'₁ ⊆ … ⊆ Λ'_K = Λ`, a family `Hs` of Hermitian matrices on all cubes (for one sample, the time-one
inputs), parameters `z_k` in the upper half plane. From a starting `Y₀` on `Λ'₀` below `L [Im G_{Λ'₀}(z₀)]_{QQ}`, the comparisons
of Step 2 and the decompositions of Lemma 14.7 at each step give `Y` on `Λ` below `Y₀` and below
`L [Im G_Λ(z_K)]_{QQ} + L ∑ (θ_k + ε_k) P_Q`, with the trace loss of `clip_iterate`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ}

/-- The hypotheses of one step `k` of the chain, for one sample: the comparison of Step 2 on `Λ'_{k+1}` at `z_k`, and the
decomposition of Lemma 14.7 on `Λ'_{k+1}` between `z_k` and `z_{k+1}`. -/
def StepGood (Hs : ∀ Λ' : Finset (Fin 3 → ℤ), Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (Q Λs Λb : Finset (Fin 3 → ℤ))
    (h : Λs ⊆ Λb) (z z' : ℂ) (θ ε : ℝ) (r : ℕ) : Prop :=
  ‖orbProjSet M Q * (matResolvent (Hs Λb) z - push h (matResolvent (Hs Λs) z)) * orbProjSet M Q‖ ≤ θ ∧
  ∃ Y₁ Y₂ : Matrix (Λb × Fin M) (Λb × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧ Y₂.rank ≤ r ∧
    matOpNorm Y₁ ≤ ε ∧
    orbProjSet M Q * (matImPart (matResolvent (Hs Λb) z') - matImPart (matResolvent (Hs Λb) z)) * orbProjSet M Q =
      Y₁ + Y₂

/-- One step, extended to the final cube: the step hypothesis of `clip_iterate`. -/
lemma step_of_good {Hs : ∀ Λ' : Finset (Fin 3 → ℤ), Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} {Q Λs Λb Λ : Finset (Fin 3 → ℤ)}
    (h : Λs ⊆ Λb) (hs : Λs ⊆ Λ) (hb : Λb ⊆ Λ) {z z' : ℂ} {θ ε : ℝ} {r : ℕ} (hg : StepGood Hs Q Λs Λb h z z' θ ε r) :
    ∃ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ((θ : ℂ) • orbProjSet (Λ := Λ) M Q -
        (orbProjSet M Q * matImPart (push hs (matResolvent (Hs Λs) z)) * orbProjSet M Q -
          orbProjSet M Q * matImPart (push hb (matResolvent (Hs Λb) z)) * orbProjSet M Q)).PosSemidef ∧
      orbProjSet (Λ := Λ) M Q * matImPart (push hb (matResolvent (Hs Λb) z')) * orbProjSet M Q =
        orbProjSet M Q * matImPart (push hb (matResolvent (Hs Λb) z)) * orbProjSet M Q + A + B ∧
      A.IsHermitian ∧ ‖A‖ ≤ ε ∧ B.IsHermitian ∧ B.rank ≤ r := by
  obtain ⟨hθ, Y₁, Y₂, hY₁, hY₂, hr, hε, hdec⟩ := hg
  exact ⟨push hb Y₁, push hb Y₂, step_clause h hb _ _ _ Y₁ Y₂ hθ hY₁ hY₂ hr hε hdec⟩

/-- **The chain for one sample** (proof of Lemma 14.8). -/
theorem chain_det (hclip : QD.M5Clipping.Stmt) {Λ Q : Finset (Fin 3 → ℤ)} (Λ' : ℕ → Finset (Fin 3 → ℤ))
    (hsub : ∀ k, Λ' k ⊆ Λ) (K : ℕ) (hmono : ∀ k < K, Λ' k ⊆ Λ' (k + 1)) (hK : Λ' K = Λ)
    (Hs : ∀ Λ'' : Finset (Fin 3 → ℤ), Matrix (Λ'' × Fin M) (Λ'' × Fin M) ℂ) (hHs : ∀ Λ'', (Hs Λ'').IsHermitian)
    (z : ℕ → ℂ) (hz : ∀ k, 0 < (z k).im) {L : ℝ} (hL : 0 ≤ L) (θ ε : ℕ → ℝ) (r : ℕ → ℕ)
    (hθ : ∀ k, 0 ≤ θ k) (hε : ∀ k, 0 ≤ ε k)
    (Y₀ : Matrix (Λ' 0 × Fin M) (Λ' 0 × Fin M) ℂ) (hY₀ : orbProjSet M Q * Y₀ * orbProjSet M Q = Y₀)
    (hY₀p : Y₀.PosSemidef)
    (hY₀le : ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent (Hs (Λ' 0)) (z 0)) * orbProjSet M Q) - Y₀).PosSemidef)
    (hstep : ∀ k (hk : k < K), StepGood Hs Q (Λ' k) (Λ' (k + 1)) (hmono k hk) (z k) (z (k + 1)) (θ k) (ε k) (r k)) :
    ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbProjSet M Q * Y * orbProjSet M Q = Y ∧ Y.PosSemidef ∧
      (push (hsub 0) Y₀ - Y).PosSemidef ∧
      ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent (Hs Λ) (z K)) * orbProjSet M Q) +
        ((L * ∑ k ∈ Finset.range K, (θ k + ε k) : ℝ) : ℂ) • orbProjSet M Q - Y).PosSemidef ∧
      (push (hsub 0) Y₀).trace.re -
        ∑ k ∈ Finset.range K, √(r k * (push (hsub 0) Y₀ * push (hsub 0) Y₀).trace.re) ≤ Y.trace.re := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  set X : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun k =>
    P * matImPart (push (hsub k) (matResolvent (Hs (Λ' k)) (z k))) * P with hX
  set X' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun k =>
    P * matImPart (push (hsub (k + 1)) (matResolvent (Hs (Λ' (k + 1))) (z k))) * P with hX'
  have hex : ∀ k, ∃ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, k < K →
      ((θ k : ℂ) • P - (X k - X' k)).PosSemidef ∧ X (k + 1) = X' k + A + B ∧
        A.IsHermitian ∧ ‖A‖ ≤ ε k ∧ B.IsHermitian ∧ B.rank ≤ r k := by
    intro k
    by_cases hk : k < K
    · obtain ⟨A, B, h⟩ := step_of_good (hmono k hk) (hsub k) (hsub (k + 1)) (hstep k hk)
      exact ⟨A, B, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose A B hAB using hex
  have hPh : P.IsHermitian := orbProjSet_conjTranspose Q
  have hPP : P * P = P := orbProjSet_mul_self Q
  have hXk : ∀ k, (X k).PosSemidef ∧ P * X k * P = X k := fun k =>
    compressed_im_push (hsub k) Q (hHs _) (hz k)
  have hY₀' : P * push (hsub 0) Y₀ * P = push (hsub 0) Y₀ := by
    rw [hP, push_compress, hY₀]
  have hY₀le' : ((L : ℂ) • X 0 - push (hsub 0) Y₀).PosSemidef := by
    have h := posSemidef_push (hsub 0) hY₀le
    rwa [push_sub, push_smul, ← push_compress, ← matImPart_push] at h
  obtain ⟨Y, hYc, hYp, hY₀Y, hYle, htr⟩ := clip_iterate hclip P hPh hPP hL X X' A B θ ε r hθ hε hXk
    (push (hsub 0) Y₀) hY₀' (posSemidef_push _ hY₀p) hY₀le' K (fun k hk => hAB k hk)
  have hXK : X K = P * matImPart (matResolvent (Hs Λ) (z K)) * P := by
    simp only [hX]
    rw [push_of_eq (fun Λ'' => matResolvent (Hs Λ'') (z K)) hK]
  rw [hXK] at hYle
  exact ⟨Y, hYc, hYp, hY₀Y, hYle, htr⟩

end QD.M9Transport
