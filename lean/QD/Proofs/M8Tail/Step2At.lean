module

public import QD.Proofs.M8Tail.Step2Row
public import QD.Proofs.M8Tail.Step2Walk

/-!
# Step 2 at one row with the bounds of the setting (proof of Lemma 13.9)

`step2_at` is `step2_row` with every hypothesis that is not a clause of the stopping rule discharged:
* the Ward pair has a real weight `w = Im g` with `R⁻² ≤ w ≤ R²` (`im_trace_bounds`) and constant `c = η`, and the initial trace
  `g₀ = ⟨G₀⟩` has `R⁻¹ ≤ Im g₀ ≤ R` (crude bounds), so `V/d = R⁴`, `K = T = R³` (`S Im g ≤ R³ S Im g₀`, `Im g₀ ≤ R³ Im g`);
* the row sums of `X` and of `X̄` from their Ward identities (`wMass_univ_le_ward`): `R⁴/(τ₁ + η)` and `R⁴/(τ₁ - δ + η)`
  ("its row and column sums are bounded by `R⁴h(s)²`");
* the Euclidean row bound `L₂ = μ^m + δR⁴L/(1 - μ)` of `𝒫^m` from `nv_row_pow_le`, with `X = K_r + (X - K_r)`,
  `δ‖X - K_r‖ ≤ μ < 1` and rows of `K_r` of Euclidean norm `≤ L` ((5.12)), the `ℓ¹` row norms of the powers being
  their row masses (`sum_norm_eq_wMass`).
The orientation is generic: `X = X⁺` (`G' = G^*`) or `X = (X⁺)ᵀ` (`G' = G`).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The `ℓ¹` norm of a row of a nonnegative matrix is its row mass. -/
lemma sum_norm_eq_wMass {A : Matrix Λ Λ ℂ} (hA : IsNonneg A) (y : Λ) :
    ∑ x, ‖A y x‖ = wMass A (fun _ => 1) y Finset.univ := by
  unfold wMass
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : A y x = ((A y x).re : ℂ) := Complex.ext rfl (by simp [im_zero_of hA y x])
  rw [e, Complex.norm_real, Real.norm_of_nonneg (re_nonneg_of hA y x), Complex.ofReal_re, mul_one]

/-- The vector `η + τSw` of a Ward identity, as a real vector. -/
lemma ward_vec_eq (S : Matrix Λ Λ ℝ) (η τ : ℝ) (w : Λ → ℝ) :
    ((fun _ => (η : ℂ)) + ((τ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w x : ℂ))) =
      fun y => ((η + τ * ∑ x, S y x * w x : ℝ) : ℂ) := by
  funext y
  simp [Matrix.mulVec, dotProduct, cplx]

/-- **Row sums from a Ward identity**: `X(η + τSw) = w`, `R⁻² ≤ w ≤ R²`, `S ≥ 0` stochastic give row sums
`≤ R⁴/(τ + η)`. -/
lemma wMass_univ_le_ward {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y)
    (hSrow : ∀ x, ∑ y, S x y = 1) {η τ R : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hητ : 0 < τ + η) (hR : 1 ≤ R)
    {w : Λ → ℝ} (hlo : ∀ x, (R ^ 2)⁻¹ ≤ w x) (hhi : ∀ x, w x ≤ R ^ 2)
    (hW : X *ᵥ ((fun _ => (η : ℂ)) + ((τ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w x : ℂ))) = fun x => (w x : ℂ))
    (z : Λ) : wMass X (fun _ => 1) z Finset.univ ≤ R ^ 4 / (τ + η) := by
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR20 : 0 < R ^ 2 := by positivity
  have hd : 0 < (τ + η) / R ^ 2 := div_pos hητ hR20
  have hSw : ∀ y, (R ^ 2)⁻¹ ≤ ∑ x, S y x * w x := fun y => by
    calc (R ^ 2)⁻¹ = ∑ x, S y x * (R ^ 2)⁻¹ := by rw [← Finset.sum_mul, hSrow, one_mul]
      _ ≤ ∑ x, S y x * w x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo x) (hS y x)
  rw [ward_vec_eq] at hW
  have hw : ∀ y, (((τ + η) / R ^ 2 : ℝ) : ℂ) ≤ ((η + τ * ∑ x, S y x * w x : ℝ) : ℂ) := fun y => by
    rw [Complex.real_le_real, div_eq_mul_inv, add_mul]
    have h1 : η * (R ^ 2)⁻¹ ≤ η := mul_le_of_le_one_right hη (inv_le_one_of_one_le₀ hR2)
    nlinarith [mul_le_mul_of_nonneg_left (hSw y) hτ]
  have h := rowSum_le hX hW hd hw z
  have e : wMass X (fun _ => 1) z Finset.univ = (∑ y, X z y).re := by simp [wMass, Complex.re_sum]
  rw [e]
  refine h.trans ?_
  rw [Complex.ofReal_re, div_div_eq_mul_div]
  have h4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
  rw [h4]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hhi z) hR20.le) hητ.le

/-- **Step 2 at one row** with the bounds of the setting: the far row mass of `X̄ = 𝒴_δ(X)` at radius `ρ ≥ 2m(b + 1)` is at most
`m R⁸/(τ₁ + η) + R⁴/(τ₁ - δ + η) · mφ₁R⁴ + C_sh²L₂·12√((5ρ)³)(2h/ρ)^{200}` with `φ₁ = 3R⁶δγ_q²h_T²/b^{2q}` and
`L₂ = μ^m + δR⁴L/(1 - μ)`. -/
theorem step2_at {lo hi : Fin 3 → ℤ} (hΛ : Λ = box lo hi) (hM : 0 < M) {S : Matrix Λ Λ ℝ}
    (hS : ∀ u x, 0 ≤ S u x) (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) (hSrow : ∀ x, ∑ y, S x y = 1)
    (hSn : ‖cplx S‖ ≤ 1) {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {η τ₁ δ R : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hδτ : δ < τ₁) (hR : 1 ≤ R) {w : Λ → ℝ} (hlo : ∀ x, (R ^ 2)⁻¹ ≤ w x) (hhi : ∀ x, w x ≤ R ^ 2)
    (hW : X *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w x : ℂ))) = fun x => (w x : ℂ))
    {g₀ : Λ → ℂ} {G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hg₀ : ∀ x, g₀ x = siteTrace G₀ x)
    (hg₀lo : ∀ x, R⁻¹ ≤ (g₀ x).im) (hg₀hi : ∀ x, (g₀ x).im ≤ R)
    (hXG : ∀ x₀ x, ∑ a, ∑ b, ‖G' (x, b) (x₀, a)‖ ^ 2 = M * (X x₀ x).re) {γ : ℕ → ℝ} {hT : ℝ} {q : ℕ}
    (hγ : 0 < γ q)
    (htest : ∀ (i : Fin 3) (x₀ : Λ) (a : Fin M), ∑ x, QD.M4.weightField S g₀ x *
      QD.M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) G') x₀ (Pi.single a 1) x <
        hT ^ 2 * QD.M4.testU G₀ x₀ (Pi.single a 1))
    {Kr : Matrix Λ Λ ℂ} {μ L : ℝ} (hD : δ * ‖X - Kr‖ ≤ μ) (hμ1 : μ < 1) (hKr : ∀ z, nv (Kr z) ≤ L) (hL : 0 ≤ L)
    (y : Λ) {m b ρ Nm : ℕ} (hb : 0 < b) (hρ : 1 ≤ ρ) (ha : 2 * (m * (b + 1)) ≤ ρ)
    (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm) {Cs h : ℝ} (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * continuation S δ X * Matrix.diagonal (indicator Λ'')‖ ≤
        Cs * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)) :
    wMass (continuation S δ X) (fun _ => 1) y (farSet y.1 ρ) ≤
      m * (R ^ 4 * (R ^ 4 / (τ₁ + η))) +
        R ^ 4 / (τ₁ - δ + η) * (m * (3 * R ^ 3 * R ^ 3 * δ * γ q ^ 2 * hT ^ 2 / (b : ℝ) ^ (2 * q)) * R ^ 4) +
        Cs * h ^ 2 * (μ ^ m + δ * (R ^ 4 * L) / (1 - μ)) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) := by
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hR20 : 0 < R ^ 2 := by positivity
  have hRinv : 0 < (R ^ 2)⁻¹ := inv_pos.2 hR20
  set v : Λ → ℂ := fun x => (w x : ℂ) with hv
  have hvpos : ∀ x, 0 < v x := fun x => Complex.zero_lt_real.2 (hRinv.trans_le (hlo x))
  have hc : (0 : Λ → ℂ) ≤ fun _ => (η : ℂ) := fun _ => Complex.zero_le_real.2 hη.le
  have hvd : ∀ x, (R ^ 2)⁻¹ ≤ (v x).re := fun x => by simpa [hv] using hlo x
  have hvV : ∀ x, (v x).re ≤ R ^ 2 := fun x => by simpa [hv] using hhi x
  have hVd : R ^ 2 / (R ^ 2)⁻¹ = R ^ 4 := by field_simp
  -- the weight bounds `K = T = R³`
  have hwF : 0 ≤ QD.M4.weightField S g₀ := fun u => by
    unfold QD.M4.weightField
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hS u x) (((inv_pos.2 hR0).le).trans (hg₀lo x))
  have hK : ∀ u, (S *ᵥ fun x => (v x).re) u ≤ R ^ 3 * QD.M4.weightField S g₀ u := fun u => by
    unfold QD.M4.weightField
    simp only [Matrix.mulVec, dotProduct, hv, Complex.ofReal_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : w x ≤ R ^ 3 * (g₀ x).im := by
      have := mul_le_mul_of_nonneg_left (hg₀lo x) (by positivity : (0 : ℝ) ≤ R ^ 3)
      have e : R ^ 3 * R⁻¹ = R ^ 2 := by field_simp
      linarith [hhi x]
    nlinarith [hS u x]
  have hTr : ∀ z, (siteTrace G₀ z).im ≤ R ^ 3 * (v z).re := fun z => by
    rw [← hg₀ z]
    have h1 := mul_le_mul_of_nonneg_left (hvd z) (by positivity : (0 : ℝ) ≤ R ^ 3)
    have e : R ^ 3 * (R ^ 2)⁻¹ = R := by field_simp
    linarith [hg₀hi z]
  -- the row sums of `X` and of `X̄`
  have hK₁ := wMass_univ_le_ward hX hS hSrow hη.le hτ.le (by linarith) hR hlo hhi hW
  obtain ⟨hU, -, -, hXb, hWb⟩ := continuation_pos hX hS hc hvpos hδ hδτ hW
  have hK₂ := wMass_univ_le_ward hXb hS hSrow hη.le (by linarith) (by linarith) hR hlo hhi hWb
  -- the Euclidean row bound
  obtain ⟨hP, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  have hPk := wMass_one_le hP (fun x => (hvpos x).le) ((div_lt_one hτ).2 hδτ).le hPv hRinv hvd hvV
  have hκ : ∀ i, ∑ x, ‖(((δ : ℂ) • ((Kr + (X - Kr)) * cplx S)) ^ i) y x‖ ≤ R ^ 4 := fun i => by
    rw [add_sub_cancel, sum_norm_eq_wMass (isNonneg_pow hP i), ← hVd]
    exact hPk i y
  have hL₂ := nv_row_pow_le hδ hSn hD hμ1 hKr hL y hκ m
  rw [add_sub_cancel] at hL₂
  have hfin := step2_row hΛ hM hS hSloc hX hc hvpos hδ hδτ hW hRinv hvd hvV hwF hXG hγ htest
    (by positivity) hK (by positivity) hTr hK₁ (by positivity) hK₂ (by positivity) y hb hρ ha hNm hL₂ hCs hh hsep
  simp only [div_inv_eq_mul] at hfin
  refine hfin.trans (le_of_eq ?_)
  ring

end QD.M8Tail
