module

public import QD.Proofs.M8Tail.Step2Path
public import QD.Proofs.M8Tail.Step2Tail

/-!
# Step 2 of Lemma 13.9 at one row, from a Ward pair and the tests

`step2_row` puts the parts of Step 2 together for a nonnegative Ward pair `X(c + τ₁Sv) = v` (`X = X⁺_{s₁}` or its transpose,
`v = Im g_{s₁}`, `τ₁ = 1 - s₁`), the continuation `X̄ = 𝒴(X)` over `0 ≤ δ < τ₁` and `𝒫 = δXS`:
* (13.25) (`continuation_split`) and the row sums `V/d` of the powers (`wMass_one_le`);
* the path count: the one-step far bound at radius `b + 1` from the tests of order `qeᵢ` (`far_one_step_le`), `𝒫v ≤ v`
  (`step_wMass_le`), so the row `y` of `𝒫^m` has far mass `≤ mφ₁V/d` at radius `a = m(b + 1)` (`wMass_pow_far_one`);
* `xbar_far_le` at radius `ρ ≥ 2a`, with the Euclidean bound `L₂` of the row of `𝒫^m` and the separation bound of `X̄`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Step 2 at one row** (proof of Lemma 13.9). The bound is `m·(V/d)K₁ + K₂·mφ₁V/d + C_sh²L₂·12√((5ρ)³)(2h/ρ)^{200}` with
the
one-step far bound `φ₁ = 3KTδγ_q²h_T²/b^{2q}`. -/
theorem step2_row {lo hi : Fin 3 → ℤ} (hΛ : Λ = box lo hi) (hM : 0 < M) {S : Matrix Λ Λ ℝ}
    (hS : ∀ u x, 0 ≤ S u x) (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) {X : Matrix Λ Λ ℂ}
    (hX : IsNonneg X) {c v : Λ → ℂ} (hc : 0 ≤ c) (hv : ∀ x, 0 < v x) {τ₁ δ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ < τ₁)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) {d V : ℝ} (hd : 0 < d) (hvd : ∀ x, d ≤ (v x).re)
    (hvV : ∀ x, (v x).re ≤ V)
    {g₀ : Λ → ℂ} (hwF : 0 ≤ QD.M4.weightField S g₀) {G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hXG : ∀ x₀ x, ∑ a, ∑ b, ‖G' (x, b) (x₀, a)‖ ^ 2 = M * (X x₀ x).re) {γ : ℕ → ℝ} {hT : ℝ} {q : ℕ}
    (hγ : 0 < γ q)
    (htest : ∀ (i : Fin 3) (x₀ : Λ) (a : Fin M), ∑ x, QD.M4.weightField S g₀ x *
      QD.M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) G') x₀ (Pi.single a 1) x <
        hT ^ 2 * QD.M4.testU G₀ x₀ (Pi.single a 1))
    {K T : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, (S *ᵥ fun x => (v x).re) u ≤ K * QD.M4.weightField S g₀ u) (hT0 : 0 ≤ T)
    (hTr : ∀ z, (siteTrace G₀ z).im ≤ T * (v z).re)
    {K₁ K₂ : ℝ} (hK₁ : ∀ z, wMass X (fun _ => 1) z Finset.univ ≤ K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : ∀ z, wMass (continuation S δ X) (fun _ => 1) z Finset.univ ≤ K₂) (hK₂0 : 0 ≤ K₂)
    (y : Λ) {m b ρ Nm : ℕ} (hb : 0 < b) (hρ : 1 ≤ ρ) (ha : 2 * (m * (b + 1)) ≤ ρ)
    (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm) {L₂ Cs h : ℝ}
    (hL₂ : nv ((((δ : ℂ) • (X * cplx S)) ^ m) y) ≤ L₂) (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * continuation S δ X * Matrix.diagonal (indicator Λ'')‖ ≤
        Cs * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)) :
    wMass (continuation S δ X) (fun _ => 1) y (farSet y.1 ρ) ≤
      m * (V / d * K₁) + K₂ * (m * (3 * K * T * δ * γ q ^ 2 * hT ^ 2 / (b : ℝ) ^ (2 * q)) * V / d) +
        Cs * h ^ 2 * L₂ * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) := by
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  have hθ0 : 0 ≤ δ / τ₁ := div_nonneg hδ hτ.le
  have hθ1 : δ / τ₁ < 1 := (div_lt_one hτ).2 hδτ
  have hv0 : 0 ≤ v := fun x => (hv x).le
  obtain ⟨hP, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  have hU := isUnit_one_sub hP hv hθ0 hθ1 hPv
  have hser := continuation_split S δ X hU m
  have hPk := wMass_one_le hP hv0 hθ1.le hPv hd hvd hvV
  have hXb : IsNonneg (continuation S δ X) := isNonneg_mul (inv_one_sub_nonneg hP hU hv hθ0 hθ1 hPv) hX
  have hw : 0 ≤ fun x => (v x).re := fun x => hd.le.trans (hvd x)
  have hφ1 := far_one_step_le hM hS hSloc hwF hX hXG hγ htest hw hK0 hK hTr hδ hb
  have hAw := step_wMass_le hX hS hc hv0 hτ hδ hδτ.le hW
  have hφ0 : 0 ≤ 3 * K * T * δ * γ q ^ 2 * hT ^ 2 / (b : ℝ) ^ (2 * q) := by positivity
  have hpow := wMass_pow_far_one hP hw hAw hφ0 hφ1 hd hvd m y
  have hφ : wMass (((δ : ℂ) • (X * cplx S)) ^ m) (fun _ => 1) y (farSet y.1 (m * (b + 1))) ≤
      m * (3 * K * T * δ * γ q ^ 2 * hT ^ 2 / (b : ℝ) ^ (2 * q)) * V / d :=
    hpow.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvV y) (by positivity)) hd.le)
  exact xbar_far_le hΛ hP hX hXb m hser hPk hK₁ hK₁0 hK₂ y hρ ha hNm hφ hK₂0 hL₂ hCs hh hsep

/-- The column tests of order `q_*eᵢ` read off the strict tests with jumps at time `t` (`M8.JumpTestsStrict`, clause (iii) of
the stopping rule), for `G' ∈ {G, G^*}` and the orbital basis, with `γ = jumpDenominators ℓ_in h̃(t) q_*`, `h = h(t)`. -/
lemma column_tests_of {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t : ℝ}
    {qpol qstar qmax : ℕ} (hJ : M8.JumpTestsStrict S g₀ G₀ G L η t qpol qstar qmax) (hq : qstar ≤ qmax)
    {G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG' : G' = G ∨ G' = Gᴴ) (i : Fin 3) (x₀ : Λ) (a : Fin M) :
    ∑ x, QD.M4.weightField S g₀ x * QD.M3.columnWeight
        (orbDisplaceNorm (QD.M3.jumpDenominators L (heightLength (1 - t) 0) qstar) (Pi.single i qstar) G') x₀
        (Pi.single a 1) x <
      heightLength (1 - t) η ^ 2 * QD.M4.testU G₀ x₀ (Pi.single a 1) := by
  have hmem : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hG' with rfl | rfl
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl]
  have hk : multiIndexAbs (Pi.single i qstar) = qstar := by simp [multiIndexAbs]
  have hp : (QD.M3.jumpDenominators L (heightLength (1 - t) 0) qstar, Pi.single i qstar) ∈
      QD.M4.jumpTested L (heightLength (1 - t) 0) qstar qmax := by
    simp only [QD.M4.jumpTested, Set.mem_ofPred_eq, hk]
    exact ⟨trivial, le_rfl, hq⟩
  unfold M8.JumpTestsStrict M8.OrbitalTestsStrictAt at hJ
  have h1 := ((hJ G' hmem).1 x₀ (Pi.single a 1) (QD.Lib.isUnitVec_single a)).2
  have h2 := h1 _ hp
  dsimp only at h2
  exact h2

end QD.M8Tail
