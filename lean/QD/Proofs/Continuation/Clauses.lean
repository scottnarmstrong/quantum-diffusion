module

public import QD.Proofs.Continuation.Opp
public import QD.Proofs.Continuation.Same
public import QD.Proofs.Continuation.Chain

/-!
# The clauses (A)-(D) of the continuation (proof of Proposition 5.9)

Opposite signs: existence and the Lipschitz bound from `opp_stab`, and the chains (Step 5). Equal signs: `same_step` and the
chains.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The clauses (A) and (C) for opposite signs. -/
theorem opp_clause {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {m₁ m₂ Δ vs : ℂ} {c Cy Cs c₀ R C : ℝ}
    (hP : (cplx S).PosSemidef) (hL : (1 - cplx S).PosSemidef) (hSn : ‖cplx S‖ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hCy : 0 ≤ Cy) (hCs : 0 ≤ Cs) (hc₀ : 0 ≤ c₀) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs)
    (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖ ∧
        ‖walkLambda m₁ m₂ - t * u‖ ≤ Cy * (‖Δ‖ + (1 - t) + 1 - u))
    (hR0 : 0 ≤ R) (hR : R ≤ c ^ 4 / 4) (hRc : 4 * ((c ^ 2)⁻¹ * R) ≤ c₀) (hC : 48 * bigB c Cs c₀ Cy ^ 4 ≤ C)
    (hseg : ∀ s s' : ℝ, 0 ≤ s → s < 1 → s ≤ s' → s' ≤ 1 → 0 < ‖Δ‖ + (1 - s') → ∀ Φ Ψ : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
        IsUnit (interpW ((1 - s') / (1 - s)) Φ Ψ) ∧
          relNorm (interpUpsilon ((1 - s') / (1 - s)) (energyForm S (1 - s) ‖Δ‖))⁻¹
            (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ ≤ ENNReal.ofReal Cs)
    (hlip : ∀ s s' : ℝ, 0 ≤ s → s < 1 → s ≤ s' → s' ≤ 1 → 0 < ‖Δ‖ + (1 - s') → ∀ Φ Ψ Φ' Ψ' : Matrix n n ℂ,
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      ENNReal.ofReal (matOpNorm (Ψ' - 1)) + relNorm (energyForm S (1 - s) ‖Δ‖)
          (Φ' - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal c₀ →
      relNorm (energyForm S (1 - s') ‖Δ‖)
          (Φ * (interpW ((1 - s') / (1 - s)) Φ Ψ)⁻¹ * Ψ - Φ' * (interpW ((1 - s') / (1 - s)) Φ' Ψ')⁻¹ * Ψ') ≤
        ENNReal.ofReal Cs * (relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - Φ') + ENNReal.ofReal (matOpNorm (Ψ - Ψ'))))
    (hpres : ∀ (s s' : ℝ) (v : n → ℂ) (X : Matrix n n ℂ), WardPair S (1 - s) Δ v X →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) → WardPair S (1 - s') Δ v (continuation S (s' - s) X))
    (hcomp : ∀ (s s' s'' : ℝ) (X : Matrix n n ℂ), IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) →
      (IsUnit (1 - ((s'' - s' : ℝ) : ℂ) • (continuation S (s' - s) X * cplx S)) ↔
          IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S))) ∧
        (IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S)) →
          continuation S (s'' - s') (continuation S (s' - s) X) = continuation S (s'' - s) X)) :
    (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < ‖Δ‖ + (1 - s') →
      (∀ (v : n → ℂ) (X : Matrix n n ℂ), WardPair S (1 - s) Δ v X →
        distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (∀ (v v' : n → ℂ) (X X' : Matrix n n ℂ), WardPair S (1 - s) Δ v X → WardPair S (1 - s) Δ v' X' →
        distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        distOpp S 𝒬 (1 - s) Δ vs v' X' (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        distOpp S 𝒬 (1 - s') Δ vs v (continuation S (s' - s) X) v' (continuation S (s' - s) X') ≤
          ENNReal.ofReal C * distOpp S 𝒬 (1 - s) Δ vs v X v' X')) ∧
    (∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → n → ℂ) (X : ℕ → Matrix n n ℂ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < ‖Δ‖ + (1 - ss k) →
      (∀ j ≤ k, WardPair S (1 - ss j) Δ (v j) (X j)) →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
        distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (fun _ => vs)
          (walkKernel S (ss j) m₁ m₂) ≤ ENNReal.ofReal R ∧
        distOpp S 𝒬 (1 - ss j) Δ vs (v j) (X j) (fun _ => vs) (walkKernel S (ss j) m₁ m₂) ≤ ENNReal.ofReal R) →
      IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
        distOpp S 𝒬 (1 - ss k) Δ vs (v k) (X k) (v 0) (continuation S (ss k - ss 0) (X 0)) ≤
          ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
            distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (v j)
              (X j)) := by
  obtain ⟨U, μ, hU1, hU2, hμ, hS⟩ := exists_fc_of_psd hP hL
  have hA : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < ‖Δ‖ + (1 - s') →
      (∀ (v : n → ℂ) (X : Matrix n n ℂ),
        distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (∀ (v v' : n → ℂ) (X X' : Matrix n n ℂ),
        distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        distOpp S 𝒬 (1 - s) Δ vs v' X' (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R →
        distOpp S 𝒬 (1 - s') Δ vs v (continuation S (s' - s) X) v' (continuation S (s' - s) X') ≤
          ENNReal.ofReal C * distOpp S 𝒬 (1 - s) Δ vs v X v' X') := by
    intro s s' hs0 hss' hs'1 hpos
    have h := opp_stab (𝒬 := 𝒬) hU1 hU2 hS hμ hSn hc hc1 hCy hCs hc₀ hvs hlam hre hsym hR0 hR hRc hs0 hss' hs'1
      hpos (fun hs1 => hseg s s' hs0 hs1 hss' hs'1 hpos) (fun hs1 => hlip s s' hs0 hs1 hss' hs'1 hpos)
    exact ⟨h.1, fun v v' X X' hd hd' => (h.2 v v' X X' hd hd').trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)⟩
  refine ⟨fun s s' hs0 hss' hs'1 hpos => ⟨fun v X _ hd => (hA s s' hs0 hss' hs'1 hpos).1 v X hd,
    fun v v' X X' _ _ hd hd' => (hA s s' hs0 hss' hs'1 hpos).2 v v' X X' hd hd'⟩, ?_⟩
  intro k ss v X h0 hmono hk1 hadm hW hstep
  exact chain_generic (α := ℝ≥0∞) (fun t v X v' X' => distOpp S 𝒬 (1 - t) Δ vs v X v' X')
    (fun t v X => WardPair S (1 - t) Δ v X)
    (fun t v X => distOpp S 𝒬 (1 - t) Δ vs v X (fun _ => vs) (walkKernel S t m₁ m₂) ≤ ENNReal.ofReal R)
    (fun t => 0 < ‖Δ‖ + (1 - t)) (fun δ X => IsUnit (1 - ((δ : ℝ) : ℂ) • (X * cplx S)))
    (fun δ X => continuation S δ X) (ENNReal.ofReal C)
    (fun t _ v X => distOpp_self S 𝒬 (1 - t) Δ vs v X)
    (fun t ht v X v' X' v'' X'' => distOpp_triangle S 𝒬 Δ vs (by have := norm_nonneg Δ; linarith) v X v' X' v'' X'')
    (fun t _ v X v' X' => distOpp_comm S 𝒬 (1 - t) Δ vs v X v' X')
    (fun X => by rw [continuation, Complex.ofReal_zero, zero_smul, sub_zero, inv_one, Matrix.one_mul])
    (fun X => by rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact isUnit_one)
    (fun s s' hs0 hss' hs'1 hpos v X _ hd => (hA s s' hs0 hss' hs'1 hpos).1 v X hd)
    (fun s s' hs0 hss' hs'1 hpos v v' X X' _ _ hd hd' => (hA s s' hs0 hss' hs'1 hpos).2 v v' X X' hd hd')
    hpres hcomp k ss v X h0 hmono hk1 hadm hW hstep

/-- The clauses (B) and (D) for equal signs. -/
theorem same_clause {S : Matrix n n ℝ} {m₁ m₂ : ℂ} {c η R C : ℝ}
    (hP : (cplx S).PosSemidef) (hL : (1 - cplx S).PosSemidef)
    (hM1 : ∀ (δ : ℝ) (X : Matrix n n ℂ), IsUnit (1 - (δ : ℂ) • (X * cplx S)) →
      IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹)
    (hcomp : ∀ (s s' s'' : ℝ) (X : Matrix n n ℂ), IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) →
      (IsUnit (1 - ((s'' - s' : ℝ) : ℂ) • (continuation S (s' - s) X * cplx S)) ↔
          IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S))) ∧
        (IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S)) →
          continuation S (s'' - s') (continuation S (s' - s) X) = continuation S (s'' - s) X))
    (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) (hlamn : 1 + η ≤ ‖walkLambda m₁ m₂‖)
    (hre : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ((s : ℂ) / walkLambda m₁ m₂).re ≤ 1 - c) (hR : R ≤ c / 4)
    (hC : 16 / c ^ 2 ≤ C) :
    (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < η + (1 - s') →
      (∀ X : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (∀ X X' : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R →
        distSame (1 - s) η X' (walkKernel S s m₁ m₂) ≤ R →
        distSame (1 - s') η (continuation S (s' - s) X) (continuation S (s' - s) X') ≤
          C * (((1 - s') + η) / ((1 - s) + η)) * distSame (1 - s) η X X')) ∧
    (∀ (k : ℕ) (ss : ℕ → ℝ) (X : ℕ → Matrix n n ℂ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < η + (1 - ss k) →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
        distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (walkKernel S (ss j) m₁ m₂) ≤ R ∧
        distSame (1 - ss j) η (X j) (walkKernel S (ss j) m₁ m₂) ≤ R) →
      IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
        distSame (1 - ss k) η (X k) (continuation S (ss k - ss 0) (X 0)) ≤
          C * ∑ j ∈ Finset.Icc 1 k,
            distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (X j)) := by
  obtain ⟨U, μ, hU1, hU2, hμ, hS⟩ := exists_fc_of_psd hP hL
  have hB : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < η + (1 - s') →
      (∀ X : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (∀ X X' : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R →
        distSame (1 - s) η X' (walkKernel S s m₁ m₂) ≤ R →
        distSame (1 - s') η (continuation S (s' - s) X) (continuation S (s' - s) X') ≤
          C * (((1 - s') + η) / ((1 - s) + η)) * distSame (1 - s) η X X') := by
    intro s s' hs0 hss' hs'1 hpos
    have h := same_step hU1 hU2 hS hμ hM1 hc hc1 hη hs0 hss' hs'1 hpos hlamn (hre s' (hs0.trans hss') hs'1) hR
    refine ⟨h.1, fun X X' hd hd' => (h.2 X X' hd hd').trans ?_⟩
    have hr : 0 ≤ ((1 - s') + η) / ((1 - s) + η) := div_nonneg (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hr)
      (distSame_nonneg (by linarith) X X')
  refine ⟨hB, ?_⟩
  intro k ss X h0 hmono hk1 hadm hstep
  have hlip : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < η + (1 - s') → ∀ (_ _ : Unit) (X X' : Matrix n n ℂ),
      True → True → distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R →
      distSame (1 - s) η X' (walkKernel S s m₁ m₂) ≤ R →
      distSame (1 - s') η (continuation S (s' - s) X) (continuation S (s' - s) X') ≤ C * distSame (1 - s) η X X' := by
    intro s s' hs0 hss' hs'1 hpos _ _ X X' _ _ hd hd'
    refine ((hB s s' hs0 hss' hs'1 hpos).2 X X' hd hd').trans ?_
    have hC0 : 0 ≤ C := le_trans (by positivity) hC
    have hr : ((1 - s') + η) / ((1 - s) + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hd0 := distSame_nonneg (τ := 1 - s) (η := η) (by linarith) X X'
    calc C * (((1 - s') + η) / ((1 - s) + η)) * distSame (1 - s) η X X' ≤ C * 1 * distSame (1 - s) η X X' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0) hd0
      _ = C * distSame (1 - s) η X X' := by rw [mul_one]
  exact chain_generic (α := ℝ) (V := Unit) (fun t _ X _ X' => distSame (1 - t) η X X') (fun _ _ _ => True)
    (fun t _ X => distSame (1 - t) η X (walkKernel S t m₁ m₂) ≤ R)
    (fun t => 0 < η + (1 - t)) (fun δ X => IsUnit (1 - ((δ : ℝ) : ℂ) • (X * cplx S)))
    (fun δ X => continuation S δ X) C
    (fun t _ _ X => distSame_self (1 - t) η X)
    (fun t ht _ X _ X' _ X'' => distSame_triangle (by linarith) X X' X'')
    (fun t _ _ X _ X' => distSame_comm (1 - t) η X X')
    (fun X => by rw [continuation, Complex.ofReal_zero, zero_smul, sub_zero, inv_one, Matrix.one_mul])
    (fun X => by rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact isUnit_one)
    (fun s s' hs0 hss' hs'1 hpos _ X _ hd => (hB s s' hs0 hss' hs'1 hpos).1 X hd)
    hlip (fun _ _ _ _ _ _ => trivial) hcomp k ss (fun _ => ()) X h0 hmono hk1 hadm (fun _ _ => trivial) hstep

end QD.Continuation
