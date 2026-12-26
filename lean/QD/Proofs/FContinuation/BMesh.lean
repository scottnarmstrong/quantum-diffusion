module

public import QD.Proofs.FContinuation.BErr
public import QD.Proofs.FContinuation.BMeshCore

/-!
# Proposition 11.5, part (b), Step 4: from the next mesh point back to the current time

proof of Proposition 11.5, deterministic. For the current time `s₂` and an earlier time `s₁ ≤ s₂` of the interval,
Steps 1–2 bound at the next mesh point `s' ≥ s₂` (spacing at most `(n+M)^{-k}`) the differences of the continuations
`𝒴₂ = 𝒴(s'-s₂) X_{s₂}`, `𝒴₁ = 𝒴(s'-s₁) X_{s₁}` with the data `v_{s₂}`, `v_{s₁}` held fixed, at `τ' = 1 - s'`. This file moves
both final times back to `s₂` and gives the error bounds `bErr` at `s₂`.

## Interface (for the assembly of part (b))

The exact type (namespace `QD.FContinuation`, `variable {Λ : Finset (Fin 3 → ℤ)}`; `MeshRealHyp` is defined below,
`InvBound` in `BMeshCore.lean`, `distOppCirc` and `circDiff` in `BMeshMove.lean`):

```
theorem bErr_of_mesh {M : ℕ} {c : Cond} {𝒢 : Finpartition Λ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ s' : ℝ≥0}
    {Δ vs : ℂ} {Xo₁ Xo₂ Xs₁ Xs₂ : Matrix Λ Λ ℂ} {v₁ v₂ : Λ → ℂ} {K Cs ρ e' dv : ℝ}
    (hΔdef : Δ = if 0 < η then specGap z₁ (conj z₂) else 0) (hvsdef : vs = vStarPair (mscF z₁) (mscLowF z₂))
    (hXo₁ : Xo₁ = twoRes (G z₁ s₁) (G z₂ s₁)ᴴ) (hXo₂ : Xo₂ = twoRes (G z₁ s₂) (G z₂ s₂)ᴴ)
    (hXs₁ : Xs₁ = twoRes (G z₁ s₁) (G z₂ s₁)) (hXs₂ : Xs₂ = twoRes (G z₁ s₂) (G z₂ s₂))
    (hv₁ : v₁ = traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x)) (hv₂ : v₂ = traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x))
    -- the walk and the cube gap
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 →
      ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re)
    -- the times and the constants
    (h2' : s₂ ≤ s') (h'1 : (s' : ℝ) ≤ 1) (hη : 0 ≤ η) (hK : 1 ≤ K) (he' : 0 ≤ e') (hdv : 0 ≤ dv)
    (hρ : 3000 * ((s' : ℝ) - s₂) * K ^ 13 ≤ ρ) (hρ1 : ρ ≤ 1) (hlow : 1 ≤ K * (1 - (s' : ℝ) + η))
    -- the scalar multipliers
    (hΔη : 0 < η → 1 ≤ K * ‖Δ‖) (hΔ : ‖Δ‖ ≤ K) (hvs : ‖vs‖ ≤ K)
    (hD₂ : 1 ≤ K * ‖Δ + ((1 - (s₂ : ℝ) : ℝ) : ℂ) * vs‖) (hD' : 1 ≤ K * ‖Δ + ((1 - (s' : ℝ) : ℝ) : ℂ) * vs‖)
    (hCs : ‖Δ‖ + (1 - (s₂ : ℝ)) ≤ Cs * ‖Δ + ((1 - (s₂ : ℝ) : ℝ) : ℂ) * vs‖)
    -- the traces
    (hvb₁ : ∀ x, ‖v₁ x - vs‖ ≤ K) (hvb₂ : ∀ x, ‖v₂ x - vs‖ ≤ K)
    (hq : ∀ x, ‖(cellAverage 𝒢 *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv)
    -- the data at `s₂`
    (hYo₂ : ‖Xo₂‖ ≤ K) (hYo₁ : ‖continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xo₁‖ ≤ K)
    (hYs₂ : ‖Xs₂‖ ≤ K) (hYs₁ : ‖continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xs₁‖ ≤ K)
    (huo : IsUnit (1 - (((s₂ : ℝ) - s₁ : ℝ) : ℂ) • (Xo₁ * cplx (walkMatrix c Λ))))
    (hus : IsUnit (1 - (((s₂ : ℝ) - s₁ : ℝ) : ℂ) • (Xs₁ * cplx (walkMatrix c Λ))))
    -- at a real parameter: zero sums and transfer inverses
    (hRH : η = 0 → MeshRealHyp (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s₂ : ℝ)) (1 - (s' : ℝ)) vs v₂ v₁ Xo₂
      (continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xo₁) (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂)
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) K)
    -- the estimates of Steps 1–2 at the mesh point `s'`
    (hsame : distSame (1 - (s' : ℝ)) η (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xs₂)
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xs₁) ≤ e')
    (hopp : distOppCirc (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) Δ vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e')
    (hreal : η = 0 → M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e') :
    bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂ G g s₁ s₂ ((1 + ρ) * e' + ρ + Cs ^ 2 * dv)
```

The opposite-sign estimate at `s'` is taken with the centred matrices `C°_τ` (`distOppCirc`, the form whose increments Steps 1–2
bound, with zero sums); the diagonal `α_τ diag(T_τᵗ𝟙)` is restored at `s₂` with `C_s² ‖𝒬(v_{s₂} - v_{s₁})‖_∞`. At a real
parameter the further differences `realDataDiff` are taken at `s'` whole; `T` does not depend on `τ` there.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)}

/-- At a real parameter (`η = 0`, so `Δ = 0`): the zero sums of the centred differences `[C°_τ]` and `[𝒞_τ]` at `τ₂ = 1 - s₂`
(data `Y₂`, `Y₁`) and at `τ' = 1 - s'` (data `𝒴₂`, `𝒴₁`), and the transfer inverses of the four data, of norm at most `K`
(proof of Proposition 11.5, "The two centered differences still have zero sums", "the inverses of Lemma 11.3,
Step 2, stay bounded"). -/
def MeshRealHyp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ₂ τ' : ℝ) (vs : ℂ) (v₂ v₁ : Λ → ℂ) (Y₂ Y₁ 𝒴₂ 𝒴₁ : Matrix Λ Λ ℂ)
    (K : ℝ) : Prop :=
  HasZeroSums (circDiff S 𝒬 τ₂ 0 vs v₂ Y₂ v₁ Y₁) ∧ HasZeroSums (circDiff S 𝒬 τ' 0 vs v₂ 𝒴₂ v₁ 𝒴₁) ∧
  HasZeroSums (comparisonC (transformT 𝒬 τ₂ 0 vs v₂) (transfer S τ₂ Y₂) -
    comparisonC (transformT 𝒬 τ₂ 0 vs v₁) (transfer S τ₂ Y₁)) ∧
  HasZeroSums (comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S τ' 𝒴₂) -
    comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S τ' 𝒴₁)) ∧
  InvBound S τ₂ Y₂ K ∧ InvBound S τ₂ Y₁ K ∧ InvBound S τ' 𝒴₂ K ∧ InvBound S τ' 𝒴₁ K

/-- **Step 4 of part (b)** (proof of Proposition 11.5): the error bounds `bErr` at the current time `s₂` from the estimates of
Steps 1–2
at the next mesh point `s' ≥ s₂`, holding the data `v_{s₂}`, `v_{s₁}` fixed. `Δ`, `v_*`, `X⁺ = Xo`, `X⁺⁺ = Xs` and `v` are those
of `bErr`. The error is `(1 + ρ) e' + ρ + C_s² dv` with `ρ ≥ 3000 (s' - s₂) K¹³`. -/
theorem bErr_of_mesh {M : ℕ} {c : Cond} {𝒢 : Finpartition Λ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ s' : ℝ≥0}
    {Δ vs : ℂ} {Xo₁ Xo₂ Xs₁ Xs₂ : Matrix Λ Λ ℂ} {v₁ v₂ : Λ → ℂ} {K Cs ρ e' dv : ℝ}
    (hΔdef : Δ = if 0 < η then specGap z₁ (conj z₂) else 0) (hvsdef : vs = vStarPair (mscF z₁) (mscLowF z₂))
    (hXo₁ : Xo₁ = twoRes (G z₁ s₁) (G z₂ s₁)ᴴ) (hXo₂ : Xo₂ = twoRes (G z₁ s₂) (G z₂ s₂)ᴴ)
    (hXs₁ : Xs₁ = twoRes (G z₁ s₁) (G z₂ s₁)) (hXs₂ : Xs₂ = twoRes (G z₁ s₂) (G z₂ s₂))
    (hv₁ : v₁ = traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x)) (hv₂ : v₂ = traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x))
    -- the walk and the cube gap
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 →
      ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re)
    -- the times and the constants
    (h2' : s₂ ≤ s') (h'1 : (s' : ℝ) ≤ 1) (hη : 0 ≤ η) (hK : 1 ≤ K) (he' : 0 ≤ e') (hdv : 0 ≤ dv)
    (hρ : 3000 * ((s' : ℝ) - s₂) * K ^ 13 ≤ ρ) (hρ1 : ρ ≤ 1) (hlow : 1 ≤ K * (1 - (s' : ℝ) + η))
    -- the scalar multipliers
    (hΔη : 0 < η → 1 ≤ K * ‖Δ‖) (hΔ : ‖Δ‖ ≤ K) (hvs : ‖vs‖ ≤ K)
    (hD₂ : 1 ≤ K * ‖Δ + ((1 - (s₂ : ℝ) : ℝ) : ℂ) * vs‖) (hD' : 1 ≤ K * ‖Δ + ((1 - (s' : ℝ) : ℝ) : ℂ) * vs‖)
    (hCs : ‖Δ‖ + (1 - (s₂ : ℝ)) ≤ Cs * ‖Δ + ((1 - (s₂ : ℝ) : ℝ) : ℂ) * vs‖)
    -- the traces
    (hvb₁ : ∀ x, ‖v₁ x - vs‖ ≤ K) (hvb₂ : ∀ x, ‖v₂ x - vs‖ ≤ K)
    (hq : ∀ x, ‖(cellAverage 𝒢 *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv)
    -- the data at `s₂`
    (hYo₂ : ‖Xo₂‖ ≤ K) (hYo₁ : ‖continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xo₁‖ ≤ K)
    (hYs₂ : ‖Xs₂‖ ≤ K) (hYs₁ : ‖continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xs₁‖ ≤ K)
    (huo : IsUnit (1 - (((s₂ : ℝ) - s₁ : ℝ) : ℂ) • (Xo₁ * cplx (walkMatrix c Λ))))
    (hus : IsUnit (1 - (((s₂ : ℝ) - s₁ : ℝ) : ℂ) • (Xs₁ * cplx (walkMatrix c Λ))))
    -- at a real parameter: zero sums and transfer inverses
    (hRH : η = 0 → MeshRealHyp (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s₂ : ℝ)) (1 - (s' : ℝ)) vs v₂ v₁ Xo₂
      (continuation (walkMatrix c Λ) ((s₂ : ℝ) - s₁) Xo₁) (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂)
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) K)
    -- the estimates of Steps 1–2 at the mesh point `s'`
    (hsame : distSame (1 - (s' : ℝ)) η (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xs₂)
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xs₁) ≤ e')
    (hopp : distOppCirc (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) Δ vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e')
    (hreal : η = 0 → M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e') :
    bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂ G g s₁ s₂ ((1 + ρ) * e' + ρ + Cs ^ 2 * dv) := by
  set S := walkMatrix c Λ
  obtain ⟨-, -, hS, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  set τ' : ℝ := 1 - (s' : ℝ) with hτ'def
  set δ : ℝ := (s' : ℝ) - s₂ with hδdef
  have hτ' : 0 ≤ τ' := by linarith
  have hδ : 0 ≤ δ := sub_nonneg.2 (by exact_mod_cast h2')
  have h1 : τ' + δ ≤ 1 := by
    have : (0 : ℝ) ≤ s₂ := s₂.2
    linarith
  have e2 : (1 : ℝ) - s₂ = τ' + δ := by ring
  have e1 : (s' : ℝ) - s₁ = δ + ((s₂ : ℝ) - s₁) := by ring
  have hK0 : 0 ≤ K := by linarith
  have hδK13 : δ * K ^ 13 ≤ 1 / 2 := by nlinarith [mul_nonneg hδ (pow_nonneg hK0 13)]
  have hδK1 : δ * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) hδ).trans hδK13
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hK13 : δ * K ≤ δ * K ^ 13 := mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) hδ
  rw [e1] at hsame hopp hreal hRH
  rw [e2] at hD₂ hCs hRH
  simp only [bErr, M7.contErrorSame, M7.contErrorOpp]
  rw [← hΔdef, ← hvsdef, ← hXo₁, ← hXo₂, ← hXs₁, ← hXs₂, ← hv₁, ← hv₂, e2]
  refine ⟨?_, ?_, fun hη0 => ?_⟩
  · refine (same_core hS hτ' hδ hη hδK1 hlow hYs₂ hYs₁ hus hsame).trans ?_
    have := mul_le_mul_of_nonneg_right (show 7 * δ * K ≤ ρ by linarith) he'
    nlinarith [sq_nonneg Cs]
  · have hw : 1 ≤ K * (τ' + ‖Δ‖) := by
      rcases hη.eq_or_lt with h0 | h0
      · have hΔ0 : Δ = 0 := by rw [hΔdef, ← h0]; simp
        rw [hΔ0, norm_zero, add_zero]
        rw [← h0, add_zero] at hlow
        exact hlow
      · nlinarith [hΔη h0]
    have hcase : 1 ≤ K * ‖Δ‖ ∨ (Δ = 0 ∧
        HasZeroSums (circDiff S (cellAverage 𝒢) (τ' + δ) Δ vs v₂ Xo₂ v₁ (continuation S ((s₂ : ℝ) - s₁) Xo₁)) ∧
        HasZeroSums (circDiff S (cellAverage 𝒢) τ' Δ vs v₂ (continuation S δ Xo₂) v₁
          (continuation S (δ + ((s₂ : ℝ) - s₁)) Xo₁)) ∧
        ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re) := by
      rcases hη.eq_or_lt with h0 | h0
      · have hΔ0 : Δ = 0 := by rw [hΔdef, ← h0]; simp
        obtain ⟨z₂', z', -⟩ := hRH h0.symm
        rw [hΔ0]
        exact Or.inr ⟨rfl, z₂', z', hgap⟩
      · exact Or.inl (hΔη h0)
    refine (opp_core hc hdeg 𝒢 hτ' hδ h1 hK he' hdv hδK13 hΔ hvs hD₂ hD' hCs hvb₂ hvb₁ hq hw hYo₂ hYo₁ huo
      hcase hopp).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_right (show 7 * δ * K ≤ ρ by linarith) he'
    linarith
  · have hΔ0 : Δ = 0 := by rw [hΔdef, hη0]; simp
    rw [hΔ0] at hD₂ hD'
    rw [hη0, add_zero] at hlow
    obtain ⟨-, -, z₂', z', i₂, i₁, i₂', i₁'⟩ := hRH hη0
    refine (real_core hc hdeg 𝒢 hτ' hδ h1 hK he' hδK13 hvs hD₂ hD' hvb₂ hvb₁ hlow hgap hYo₂ hYo₁ huo z₂' z' i₂ i₁ i₂'
      i₁' (hreal hη0)).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_right (show δ * K ≤ ρ by linarith) he'
    nlinarith [sq_nonneg Cs]

end QD.FContinuation
