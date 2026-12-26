module

public import QD.Proofs.M8Tail.Step2Sum
public import QD.Proofs.M8Tail.Step2Walk

/-!
# Step 2 of Lemma 13.9: the far mass of the deterministic continuation

The three parts of Step 2 put together, for one row `y`, in units where the bounds are given:
`X̄ = ∑_{i<m}𝒫ⁱX + 𝒫^mX̄` ((13.25)), and the far mass of `X̄` at radius `ρ` is at most
* the total row mass of the first sum, `mκK₁` (`wMass_first_sum_le`: row sums of `𝒫ⁱ` at most `κ = R⁴`, of `X` at most `K₁`);
* the outside part of `𝒫^m` (`φ`, the far mass of its row at radius `a`, from the path count) times the row sums `K₂` of `X̄`
  ("On multiplying by `X̄_{s'}` we lose at most a further `R⁴`");
* the inner part against the shells (`inner_shell_le`), with `‖ξ_m‖₂ ≤ L₂` (`nv_row_pow_le`).

`far_split`: the split of `wMass (AB)` into the rows of `B` near `y` and those beyond `a`; `xbar_far_le`: the bound.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The rows of `B` near `y` and beyond `a`: for `A ≥ 0` and row masses of `B` at most `K`,
`wMass (AB) 1 y T ≤ ∑_{|z-y| ≤ a} Re A_{yz} ∑_{x ∈ T} Re B_{zx} + K wMass A 1 y (far y a)`. -/
lemma far_split {A B : Matrix Λ Λ ℂ} (hA : IsNonneg A) {K : ℝ} (hK : ∀ z, wMass B (fun _ => 1) z Finset.univ ≤ K)
    (hB : IsNonneg B) (y : Λ) (a : ℕ) (T : Finset Λ) :
    wMass (A * B) (fun _ => 1) y T ≤
      ∑ z ∈ Finset.univ.filter (fun z : Λ => supDist z.1 y.1 ≤ a), (A y z).re * ∑ x ∈ T, (B z x).re +
        K * wMass A (fun _ => 1) y (farSet y.1 a) := by
  rw [wMass_mul hA, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Λ => supDist z.1 y.1 ≤ a)]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) ?_
  · simp only [wMass, mul_one]
  · have e : Finset.univ.filter (fun z : Λ => ¬ supDist z.1 y.1 ≤ a) = farSet y.1 a := by
      ext z
      simp [farSet]
    rw [e, wMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hT : wMass B (fun _ => 1) z T ≤ K :=
      (wMass_mono hB (fun _ => zero_le_one) z (Finset.subset_univ T)).trans (hK z)
    rw [mul_one, mul_comm K]
    exact mul_le_mul_of_nonneg_left hT (re_nonneg_of hA y z)

lemma sqrt_sum_re_sq_le (ξ : Λ → ℂ) (N : Finset Λ) : Real.sqrt (∑ z ∈ N, (ξ z).re ^ 2) ≤ nv ξ := by
  rw [nv_eq_sqrt]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N)
    fun _ _ _ => sq_nonneg _).trans (Finset.sum_le_sum fun z _ => ?_))
  rw [sq_le_sq, abs_norm]
  exact Complex.abs_re_le_norm _

/-- **The far mass of `X̄`** (Step 2, proof of Lemma 13.9) at one row `y`, radius `ρ ≥ 2a`, `ρ ≥ 1`.
-/
theorem xbar_far_le {lo hi : Fin 3 → ℤ} (hΛ : Λ = box lo hi) {P X Xb : Matrix Λ Λ ℂ} (hP : IsNonneg P)
    (hX : IsNonneg X) (hXb : IsNonneg Xb) (m : ℕ)
    (hser : Xb = ∑ i ∈ Finset.range m, P ^ i * X + P ^ m * Xb)
    {κ K₁ K₂ φ L₂ Cs h : ℝ} (hPk : ∀ i z, wMass (P ^ i) (fun _ => 1) z Finset.univ ≤ κ)
    (hK₁ : ∀ z, wMass X (fun _ => 1) z Finset.univ ≤ K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : ∀ z, wMass Xb (fun _ => 1) z Finset.univ ≤ K₂) (y : Λ) {ρ a Nm : ℕ} (hρ : 1 ≤ ρ) (ha : 2 * a ≤ ρ)
    (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm)
    (hφ : wMass (P ^ m) (fun _ => 1) y (farSet y.1 a) ≤ φ) (hK₂0 : 0 ≤ K₂)
    (hL₂ : nv ((P ^ m) y) ≤ L₂) (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * Xb * Matrix.diagonal (indicator Λ'')‖ ≤ Cs * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)) :
    wMass Xb (fun _ => 1) y (farSet y.1 ρ) ≤
      m * (κ * K₁) + K₂ * φ + Cs * h ^ 2 * L₂ * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) := by
  have hPm := isNonneg_pow hP m
  have e : wMass Xb (fun _ => 1) y (farSet y.1 ρ) = ∑ i ∈ Finset.range m, wMass (P ^ i * X) (fun _ => 1) y
      (farSet y.1 ρ) + wMass (P ^ m * Xb) (fun _ => 1) y (farSet y.1 ρ) := by
    conv_lhs => rw [hser]
    rw [wMass_add, wMass_sum]
  have h1 := wMass_first_sum_le hP (T := farSet y.1 ρ) (fun z => (wMass_mono hX (fun _ => zero_le_one) z
    (Finset.subset_univ _)).trans (hK₁ z)) hPk hK₁0 m y
  have h2 := far_split hPm hK₂ hXb y a (farSet y.1 ρ)
  have h3 := inner_shell_le hΛ hXb hCs hh hsep (ξ := fun z => ((P ^ m) y z).re)
    (fun z => re_nonneg_of hPm y z) y hρ ha hNm
  have h4 := sqrt_sum_re_sq_le ((P ^ m) y) (Finset.univ.filter fun z : Λ => supDist z.1 y.1 ≤ a)
  have hS0 : 0 ≤ 12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200) := by positivity
  have h5 : Cs * h ^ 2 * Real.sqrt (∑ z ∈ Finset.univ.filter (fun z : Λ => supDist z.1 y.1 ≤ a),
      ((P ^ m) y z).re ^ 2) * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) ≤
      Cs * h ^ 2 * L₂ * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h4.trans hL₂) (by positivity)) hS0
  have h6 := mul_le_mul_of_nonneg_left hφ hK₂0
  rw [e]
  linarith

end QD.M8Tail
