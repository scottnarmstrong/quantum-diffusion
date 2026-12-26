module

public import QD.Proofs.M6Rows.Orient
public import QD.Proofs.M6Rows.Moment

/-!
# Lemma 10.11: the bound of one row, for one orientation

`orient_rows` combines Step 1 (`step_one_cont`) and Step 2 (`step_two_bound`) for a path `P` (the rows of `X⁺`, or the rows of
its transpose) on `[s_a, s]`, from the bounds read at the times of the interval: the entries `|P_u| ≤ C_pos f_u` and
`|K_{s_a}| ≤ C_K f_{s_a}` ((10.10), `M6RefboundClaim`), the sums of the profile ((10.5)), the continued error
((10.41)), the signed sum of the first row of `Z_{s_a}` ((10.44)), and the oscillation of the rows of `K_s`
((10.43), with the weight `(1 + |x - y|_∞)^ϑ`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The weighted sum of the coefficients of the last term of (10.42). -/
lemma weighted_term {S : Matrix Λ Λ ℝ} (hSrow : ∀ y, ∑ w, ‖cplx S y w‖ ≤ 1)
    (hSloc : ∀ u y : Λ, cplx S u y ≠ 0 → supDist u.1 y.1 ≤ 1) {Z K' : Matrix Λ Λ ℂ} {fa : Λ → Λ → ℝ}
    {Cz Co ϑ Fm : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hCo : 0 ≤ Co) (x : Λ) (hZ : ∀ u, ‖Z x u‖ ≤ Cz * fa x u)
    (hm : ∑ u, fa x u * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ ≤ Fm)
    (hosc : ∀ y, √(∑ w, ‖K' y w - K' x w‖ ^ 2) ≤ Co * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ) (hCz : 0 ≤ Cz) :
    ∑ y, ‖(Z * cplx S) x y‖ * √(∑ w, ‖K' y w - K' x w‖ ^ 2) ≤ 2 * Co * Cz * Fm := by
  have hw := sum_mul_weight_le Z (cplx S) (fun y => Co * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ)
    (fun u => 2 * Co * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ)
    (fun y => mul_nonneg hCo (Real.rpow_nonneg (by positivity) _))
    (fun u => mul_nonneg (mul_nonneg (by norm_num) hCo) (Real.rpow_nonneg (by positivity) _)) (fun u y h => by
      have hd : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 u.1 + 1 := by
        have h1 := QD.Lib.Walk.supDist_triangle x.1 u.1 y.1
        have h2 := hSloc u y h
        exact_mod_cast (h1.trans (Nat.add_le_add_left h2 _))
      have := mul_le_mul_of_nonneg_left (rpow_step_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd hϑ0 hϑ1) hCo
      linarith) hSrow x
  calc ∑ y, ‖(Z * cplx S) x y‖ * √(∑ w, ‖K' y w - K' x w‖ ^ 2)
      ≤ ∑ y, ‖(Z * cplx S) x y‖ * (Co * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hosc y) (norm_nonneg _)
    _ ≤ ∑ u, ‖Z x u‖ * (2 * Co * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ) := hw
    _ ≤ ∑ u, Cz * fa x u * (2 * Co * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hZ u)
          (mul_nonneg (mul_nonneg (by norm_num) hCo) (Real.rpow_nonneg (by positivity) _))
    _ = 2 * Co * Cz * ∑ u, fa x u * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 2 * Co * Cz * Fm := mul_le_mul_of_nonneg_left hm (by positivity)

lemma sqrt_sum_mul_sq {C : ℝ} (hC : 0 ≤ C) (a : Λ → ℝ) : √(∑ w, (C * a w) ^ 2) = C * √(∑ w, a w ^ 2) := by
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- A row bounded by a multiple of the profile. -/
lemma rowNorm_le_profile {Z : Matrix Λ Λ ℂ} {fa : Λ → Λ → ℝ} {C F : ℝ} (hC : 0 ≤ C) (x : Λ)
    (hZ : ∀ w, ‖Z x w‖ ≤ C * fa x w) (hF : √(∑ w, fa x w ^ 2) ≤ F) : rowNorm Z x ≤ C * F := by
  refine (rowNorm_le_of_le Z x _ hZ).trans ?_
  rw [sqrt_sum_mul_sq hC]
  exact mul_le_mul_of_nonneg_left hF hC

/-- **The row of `Z_s = P_s - K_s`** for one orientation. -/
lemma orient_rows [Nonempty Λ] {S : Matrix Λ Λ ℝ} (hSrow : ∀ y, ∑ w, ‖cplx S y w‖ ≤ 1)
    (hSsum : ∀ u, ∑ y, cplx S u y = 1) (hSn : ‖cplx S‖ ≤ 1) (hSloc : ∀ u y : Λ, cplx S u y ≠ 0 → supDist u.1 y.1 ≤ 1)
    {P K : ℝ → Matrix Λ Λ ℂ} {f : ℝ → Λ → Λ → ℝ} {sa s ε₁ Cpos CK D₁ D₂ D₃ Ff₁ Ff₂ Fa₂ Fm μ b₃ Co ϑ : ℝ}
    (hss : sa ≤ s) (hε₁ : 0 ≤ ε₁) (hCpos : 0 ≤ Cpos) (hCK : 0 ≤ CK) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hFf₁ : 0 ≤ Ff₁)
    (hCo : 0 ≤ Co) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hP : ∀ p q, ContinuousOn (fun u => P u p q) (Icc sa s))
    (hunit : ∀ u ∈ Icc sa s, IsUnit (1 - ((u - sa : ℝ) : ℂ) • (P sa * cplx S)))
    (hcont : ∀ u ∈ Icc sa s, ‖continuation S (u - sa) (P sa) - K u‖ ≤ D₁) (hK : ∀ u ∈ Icc sa s, ‖K u‖ ≤ D₂)
    (hcs : ‖continuation S (s - sa) (P sa) - K s‖ ≤ D₃)
    (hforce : ∀ u ∈ Icc sa s, ∀ p q, ‖(P u - P sa) p q - ∫ v in sa..u, (P v * cplx S * P v) p q‖ ≤ ε₁ * f u p q)
    (hf₁ : ∀ u ∈ Icc sa s, ∀ p, ∑ w, f u p w ≤ Ff₁) (hf₂ : ∀ u ∈ Icc sa s, ∀ p, √(∑ w, f u p w ^ 2) ≤ Ff₂)
    (hPe : ∀ u ∈ Icc sa s, ∀ p q, ‖P u p q‖ ≤ Cpos * f u p q) (x : Λ)
    (hfa : √(∑ w, f sa x w ^ 2) ≤ Fa₂) (hm : ∑ u, f sa x u * (1 + (supDist x.1 u.1 : ℝ)) ^ ϑ ≤ Fm)
    (hKe : ∀ q, ‖K sa x q‖ ≤ CK * f sa x q) (hK3 : rowNorm (K s) x ≤ b₃)
    (hKc : K s = K sa + ((s - sa : ℝ) : ℂ) • (K sa * cplx S * K s)) (hμ : ‖∑ u, (P sa - K sa) x u‖ ≤ μ)
    (hosc : ∀ y, √(∑ w, ‖K s y w - K s x w‖ ^ 2) ≤ Co * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ) :
    rowNorm (P s - K s) x ≤ ε₁ * Ff₂ * Real.exp ((Cpos * Ff₁ + (D₂ + D₁)) * (s - sa)) + (Cpos + CK) * Fa₂ +
      (s - sa) * (Cpos * Fa₂ * D₃) + (s - sa) * (μ * b₃ + 2 * Co * (Cpos + CK) * Fm) := by
  have hmem : sa ∈ Icc sa s := ⟨le_rfl, hss⟩
  have h1 := step_one_cont (f := f) (c₀ := ε₁ * Ff₂) (B₁ := Cpos * Ff₁) (B₂ := D₂ + D₁) hss hSrow hSn hP hunit hforce
    (fun u hu p => by
      rw [sqrt_sum_mul_sq hε₁]
      exact mul_le_mul_of_nonneg_left (hf₂ u hu p) hε₁)
    (mul_nonneg hCpos hFf₁) (add_nonneg hD₂ hD₁)
    (fun u hu p => (Finset.sum_le_sum fun w _ => hPe u hu p w).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf₁ u hu p) hCpos))
    (fun u hu => by
      have h := norm_add_le (continuation S (u - sa) (P sa) - K u) (K u)
      rw [sub_add_cancel] at h
      linarith [hcont u hu, hK u hu]) x
  have hZ : ∀ q, ‖(P sa - K sa) x q‖ ≤ (Cpos + CK) * f sa x q := fun q => by
    rw [Matrix.sub_apply, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hPe sa hmem x q) (hKe q))
  have h2 := step_two_bound hSsum hSn (sub_nonneg.2 hss) (hunit s ⟨hss, le_rfl⟩) hKc x
    (rowNorm_le_profile (add_nonneg hCpos hCK) x hZ hfa)
    (rowNorm_le_profile hCpos x (hPe sa hmem x) hfa) hcs hμ hK3
    (weighted_term hSrow hSloc hϑ0 hϑ1 hCo x hZ hm hosc (add_nonneg hCpos hCK))
  have e : P s - K s = (P s - continuation S (s - sa) (P sa)) + (continuation S (s - sa) (P sa) - K s) := by abel
  rw [e]
  refine (rowNorm_add_le _ _ x).trans ?_
  linarith

end QD.M6Rows
