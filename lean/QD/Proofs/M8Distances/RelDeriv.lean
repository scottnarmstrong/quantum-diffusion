module

public import QD.Lib.BoxEntries
public import QD.Lib.RelNormForms
public import QD.Lib.ZeroSums
public import QD.Lib.RelNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lemma 13.8: the relative change along the insertion path (proof of Lemma 13.8)

"By Lemma 5.8 the centered matrix `C°_τ` for the conjugate pair has zero sums. Hence the same holds for each group
derivative. ... Apply Corollary 6.11 with one enlargement, `ℰ = ℰ_{τ,η_j}` and `r = h_in`, allowed by (5.30).
... Integrate the derivative."

* `hasZeroSums_of_hasDerivAt`: the derivative of a path of matrices with zero sums has zero sums (the group derivatives of `C°`).
* `relNorm_sub_le_of_deriv`: the mean value inequality for a relative norm. If a path `C u`, `u ∈ [0, 1]`, has derivatives `D u`
  (in the entries) with `‖D u‖_Φ ≤ K`, then `‖C 1 - C 0‖_Φ ≤ K`: pair with `f, w` and apply the scalar mean value inequality.
* `relNorm_sub_le_of_boxDeriv`: with `ℰ_{τ,η}` and derivatives split into group derivatives with zero sums, the bound `K` is the
  one of Corollary 6.11 (`QD.Lib.BoxEntries.relNorm_sum_boxes_le`, moved from Lemma 10.7), uniformly in `u`.
-/

@[expose] public section

open Set
open scoped Matrix ENNReal

namespace QD.M8Distances

variable {σ : Type*} [Fintype σ]

/-- An entry of a path differentiable in the entries. -/
lemma hasDerivAt_entry {C : ℝ → Matrix σ σ ℂ} {D : Matrix σ σ ℂ} {u : ℝ}
    (h : HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm D) u) (x y : σ) :
    HasDerivAt (fun v => C v x y) (D x y) u :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 h x) y

/-- **Zero sums pass to the derivative.** -/
lemma hasZeroSums_of_hasDerivAt {C : ℝ → Matrix σ σ ℂ} {D : Matrix σ σ ℂ} {u : ℝ}
    (h : HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm D) u) (hC : ∀ v, HasZeroSums (C v)) :
    HasZeroSums D := by
  constructor
  · funext x
    have hd : HasDerivAt (fun v => ∑ y, C v x y) (∑ y, D x y) u :=
      HasDerivAt.fun_sum fun y _ => hasDerivAt_entry h x y
    have e : (fun v => ∑ y, C v x y) = fun _ => 0 := by
      funext v
      have := congrFun (hC v).1 x
      simpa [Matrix.mulVec, dotProduct] using this
    rw [e] at hd
    have := hd.unique (hasDerivAt_const u (0 : ℂ))
    simpa [Matrix.mulVec, dotProduct] using this
  · funext y
    have hd : HasDerivAt (fun v => ∑ x, C v x y) (∑ x, D x y) u :=
      HasDerivAt.fun_sum fun x _ => hasDerivAt_entry h x y
    have e : (fun v => ∑ x, C v x y) = fun _ => 0 := by
      funext v
      have := congrFun (hC v).2 y
      simpa [Matrix.vecMul, dotProduct] using this
    rw [e] at hd
    have := hd.unique (hasDerivAt_const u (0 : ℂ))
    simpa [Matrix.vecMul, dotProduct] using this

/-- The pairing `f^* C w` along a path differentiable in the entries. -/
lemma hasDerivAt_pairing {C : ℝ → Matrix σ σ ℂ} {D : Matrix σ σ ℂ} {u : ℝ}
    (h : HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm D) u) (f w : σ → ℂ) :
    HasDerivAt (fun v => star f ⬝ᵥ (C v *ᵥ w)) (star f ⬝ᵥ (D *ᵥ w)) u := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
    ((hasDerivAt_entry h x y).mul_const (w y)).const_mul (star f x)

/-- **The mean value inequality for a relative norm.** -/
lemma relNorm_sub_le_of_deriv (Φ : Matrix σ σ ℂ) {C D : ℝ → Matrix σ σ ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm (D u)) u)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, relNorm Φ (D u) ≤ ENNReal.ofReal K) :
    relNorm Φ (C 1 - C 0) ≤ ENNReal.ofReal K := by
  refine QD.Lib.RelNormForms.relNorm_le_of_norm_form_le hK fun f w => ?_
  set k := K * QD.Lib.RelNormForms.formLen Φ f * QD.Lib.RelNormForms.formLen Φ w
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => star f ⬝ᵥ (C v *ᵥ w))
    (f' := fun v => star f ⬝ᵥ (D v *ᵥ w)) (C := k)
    (fun u hu => (hasDerivAt_pairing (hd u hu) f w).hasDerivWithinAt)
    (fun u hu => QD.Lib.RelNormForms.norm_form_le_of_relNorm_le hK (hb u (Ico_subset_Icc_self hu)) f w) 1
    ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, mul_one] at hmv
  simpa only [Matrix.sub_mulVec, dotProduct_sub] using hmv

/-- **The relative change along the insertion path** (Corollary 6.11 with `ℰ_{τ,η}`, `r = h₀`): if the derivative of `C` at
every `u ∈ [0, 1]` is a sum of group derivatives with zero sums, bounded in norm by `ε₀`, in the middle by `ε₁` per group and
outside by `ε₂` in total, then `‖C 1 - C 0‖_{τ,η}` is at most the bound of Corollary 6.11. -/
theorem relNorm_sub_le_of_boxDeriv (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (ι : Type) [Fintype ι] (C : ℝ → Matrix Λ Λ ℂ) (Y : ℝ → ι → Matrix Λ Λ ℂ),
      (∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm (∑ i, Y u i)) u) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, HasZeroSums (Y u i)) →
    ∀ (U₁ U₂ : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
      (∀ i, U₁ i ⊆ U₂ i ∧ (o i).1 ∈ U₁ i) →
      (∀ i, IsBoxWithSidesAtMost n₁ (U₁ i) ∧ IsBoxWithSidesAtMost n₂ (U₂ i)) →
      HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → h₀ ≤ n₁ → n₁ ≤ n₂ →
    ∀ ε₀ ε₁ ε₂ : ℝ, 0 ≤ ε₀ → 0 ≤ ε₁ → 0 ≤ ε₂ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, matOpNorm (Y u i) ≤ ε₀) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∑ p : Λ × Λ with (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i),
        ‖Y u i p.1 p.2‖ ≤ ε₁) →
      (∀ u ∈ Icc (0 : ℝ) 1, (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i), ‖Y u i p.1 p.2‖) ≤ ε₂) →
      relNorm (energyForm (walkMatrix cd Λ) τ η) (C 1 - C 0) ≤
        ENNReal.ofReal (K * m₁ * (n₁ / h₀) ^ 2 * (ε₀ + ε₁ + ε₂) + K * m₂ * (n₂ / h₀) ^ 2 * ε₁ +
          K * (1 + τ * n ^ 2) * ε₂) := by
  obtain ⟨K, hK, h⟩ := QD.Lib.BoxEntries.relNorm_sum_boxes_le hEnt hFl hc0 hc1
  refine ⟨K, hK, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι _ C Y hd hz U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂
    hr hn₁₂ ε₀ ε₁ ε₂ hε₀ hε₁ hε₂ h0 h1 h2 => ?_⟩
  have hτ0 : 0 ≤ τ := hτ.le
  refine relNorm_sub_le_of_deriv _ (by positivity) hd fun u hu => ?_
  exact h n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι (Y u) (hz u hu) U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂
    ε₀ ε₁ ε₂ hε₀ hε₁ (h0 u hu) (h1 u hu) (h2 u hu)

/-- The change of `C_τ` splits into the change of `C°_τ` and of the diagonal removed in centring. -/
lemma relNorm_centredC_sub_le (Φ : Matrix σ σ ℂ) (S : Matrix σ σ ℝ) (τ : ℝ) (Δ vs : ℂ) (X X' T T' : Matrix σ σ ℂ)
    [DecidableEq σ] :
    relNorm Φ (centredC S τ X' T' - centredC S τ X T) ≤
      relNorm Φ (centredCirc S τ Δ vs X' T' - centredCirc S τ Δ vs X T) +
        relNorm Φ ((centredC S τ X' T' - centredCirc S τ Δ vs X' T') - (centredC S τ X T - centredCirc S τ Δ vs X T)) := by
  have e : centredC S τ X' T' - centredC S τ X T =
      (centredCirc S τ Δ vs X' T' - centredCirc S τ Δ vs X T) +
        ((centredC S τ X' T' - centredCirc S τ Δ vs X' T') - (centredC S τ X T - centredCirc S τ Δ vs X T)) := by abel
  rw [e]
  exact QD.Lib.RelNorm.relNorm_add_le _ _ _

end QD.M8Distances
