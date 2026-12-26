module

public import QD.Lib.RowsTestCore.Pair
public import QD.Lib.RowsTestCore.Algebra
public import QD.Lib.RowsTestCore.Norms
public import QD.Lib.Walk

/-!
# Lemma 18.6, Step 2: the cancellation and the sizes of the drift and the variance (proof of Lemma 18.6)

* `drift_eq` (18.15): on the last interval the drift of `Y_s f̃_s` is `Y_s S (X_s - X̄_s) f̃_s + Y^d_s f̃_s`, from the
  continuation identity `X̄_s f̃_s = X̄₁ f_r` (`cont_adapted`);
* `norm_drift_le`: `|drift| ≤ ‖Y‖₂ ‖X - X̄_s‖ ‖f̃‖₂ + ‖Y^d‖₁ ‖f̃‖_∞` (`‖S‖ ≤ 1` through the Schur test);
* `var_le`: the variance density is at most `V₀ ‖f̃‖₂²` when `∑_ι |Y^m_ι u|² ≤ V₀` for unit `u`;
* `ft_sup_le`, `ft_l2_le`: the norms (18.14) of the adapted test from those of `f_r` and the absolute row and column
  sums of `X̄₁`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The walk has absolute row sums one. -/
lemma walk_rowSum {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Λ) :
    ∑ y, ‖cplx (walkMatrix c Λ) x y‖ ≤ 1 := by
  refine le_of_eq ?_
  rw [← QD.Lib.Walk.walkMatrix_row_sum (cf := c) x]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [cplx, abs_of_nonneg (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)]

/-- The walk has absolute column sums one. -/
lemma walk_colSum {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (y : Λ) :
    ∑ x, ‖cplx (walkMatrix c Λ) x y‖ ≤ 1 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (walk_rowSum hc hdeg y)
  simp only [cplx, Matrix.map_apply, QD.Lib.Walk.walkMatrix_symm (cf := c) x y]

/-- `‖A u‖₂ ≤ ‖A‖ ‖u‖₂`. -/
lemma sqrt_mulVec_le_matOpNorm (A : Matrix Λ Λ ℂ) (u : Λ → ℂ) :
    √(∑ x, ‖(A *ᵥ u) x‖ ^ 2) ≤ matOpNorm A * √(∑ x, ‖u x‖ ^ 2) := by
  have e : ∀ v : Λ → ℂ, √(∑ x, ‖v x‖ ^ 2) = ‖WithLp.toLp 2 v‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
  rw [e, e, matOpNorm, ← Matrix.toEuclideanCLM_toLp (𝕜 := ℂ)]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

namespace Pair

variable (D : Pair Λ M) (G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

/-- **The cancellation** (18.15): on `[s_b, 1]` the drift is `Y S (X - X̄_s) f̃ + Y^d f̃`. -/
lemma drift_eq (s : ℝ≥0)
    (h₁ : IsUnit (1 - ((s - D.sb : ℝ) : ℂ) • (twoRes (G₂ D.sb) (G₁ D.sb) * cplx D.S)))
    (h₂ : IsUnit (1 - ((1 - D.sb : ℝ) : ℂ) • (twoRes (G₂ D.sb) (G₁ D.sb) * cplx D.S))) :
    D.drift G₂ G₁ s = rowPair (D.Y G₂ G₁ s ᵥ* cplx D.S)
        ((twoRes (G₂ s) (G₁ s) - continuation D.S (s - D.sb) (twoRes (G₂ D.sb) (G₁ D.sb))) *ᵥ D.ft G₂ G₁ s) +
      rowPair (rowDrift D.S s (G₂ s) (G₁ s) D.ψ₂ D.ψ₁) (D.ft G₂ G₁ s) := by
  have e : ((s - D.sb : ℝ) + (1 - s : ℝ) : ℝ) = 1 - D.sb := by ring
  have h₂' : IsUnit (1 - ((((s - D.sb : ℝ) + (1 - s : ℝ)) : ℝ) : ℂ) • (twoRes (G₂ D.sb) (G₁ D.sb) * cplx D.S)) := by
    rw [e]
    exact h₂
  have hc := cont_adapted h₁ h₂' D.fr
  rw [e] at hc
  have hb : rowPair (D.Y G₂ G₁ s) (D.bvec G₂ G₁) = rowPair (D.Y G₂ G₁ s ᵥ* cplx D.S)
      (continuation D.S (s - D.sb) (twoRes (G₂ D.sb) (G₁ D.sb)) *ᵥ D.ft G₂ G₁ s) := by
    rw [rowPair_vecMul]
    unfold bvec ft Xb
    rw [hc]
  unfold drift
  rw [hb, Matrix.sub_mulVec, rowPair_sub, rowPair_vecMul (D.Y G₂ G₁ s ᵥ* cplx D.S) (twoRes (G₂ s) (G₁ s))]
  ring

end Pair

/-- **The size of the drift**: `|Y S (X - X̄) f̃ + Y^d f̃| ≤ ‖Y‖₂ ‖X - X̄‖ ‖f̃‖₂ + ‖Y^d‖₁ ‖f̃‖_∞` for a walk `S`. -/
lemma norm_drift_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (Y Yd f : Λ → ℂ)
    (A : Matrix Λ Λ ℂ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖rowPair (Y ᵥ* cplx (walkMatrix c Λ)) (A *ᵥ f) + rowPair Yd f‖ ≤
      √(∑ x, ‖Y x‖ ^ 2) * (matOpNorm A * √(∑ x, ‖f x‖ ^ 2)) + (∑ x, ‖Yd x‖) * B := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_rowPair_le_sum _ _ hf))
  rw [rowPair_vecMul]
  refine (norm_rowPair_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (vecNorm2_mulVec_le_schur _ zero_le_one (walk_rowSum hc hdeg) (walk_colSum hc hdeg) _).trans ?_
  rw [one_mul]
  exact sqrt_mulVec_le_matOpNorm A f

/-- **The size of the variance density**: `∑_ι |Y^m_ι f|² ≤ V₀ ‖f‖₂²` when `∑_ι |Y^m_ι u|² ≤ V₀` for every unit `u`. -/
lemma var_le_of_unit {ι : Type*} [Fintype ι] (Ym : ι → Λ → ℂ) {V₀ : ℝ}
    (hV : ∀ u : Λ → ℂ, ∑ x, ‖u x‖ ^ 2 = 1 → ∑ i, ‖∑ x, Ym i x * u x‖ ^ 2 ≤ V₀) (f : Λ → ℂ) :
    ∑ i, ‖rowPair (Ym i) f‖ ^ 2 ≤ V₀ * ∑ x, ‖f x‖ ^ 2 := by
  set N := ∑ x, ‖f x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | hpos
  · have hf : ∀ x, f x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖f x‖)).1 h0.symm x (Finset.mem_univ _)
      simpa using this
    rw [← h0, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    simp [rowPair, hf]
  set k : ℝ := √N with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hpos
  have hkk : k ^ 2 = N := Real.sq_sqrt hN0
  have hu : ∑ x, ‖((k : ℂ)⁻¹ • f) x‖ ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0,
      mul_pow, ← Finset.mul_sum, ← hN, ← hkk]
    field_simp
  have h := hV _ hu
  have e : ∀ i, ‖rowPair (Ym i) f‖ ^ 2 = N * ‖∑ x, Ym i x * ((k : ℂ)⁻¹ • f) x‖ ^ 2 := fun i => by
    have : ∑ x, Ym i x * ((k : ℂ)⁻¹ • f) x = (k : ℂ)⁻¹ * rowPair (Ym i) f := by
      simp only [rowPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0, ← hkk]
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right h hN0

/-- The supremum norm of the adapted test `f + τ S X̄ f`. -/
lemma ft_sup_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (X : Matrix Λ Λ ℂ) {a : ℝ}
    (hrow : ∀ x, ∑ y, ‖X x y‖ ≤ a) (f : Λ → ℂ) {F : ℝ} (hF0 : 0 ≤ F) (hf : ∀ x, ‖f x‖ ≤ F) {τ τ₀ : ℝ} (hτ : 0 ≤ τ)
    (hτ₀ : τ ≤ τ₀) (ha : 0 ≤ a) (x : Λ) :
    ‖adaptedTest (walkMatrix c Λ) τ X f x‖ ≤ F * (1 + τ₀ * a) := by
  unfold adaptedTest
  rw [← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ‖(cplx (walkMatrix c Λ) *ᵥ (X *ᵥ f)) x‖ ≤ 1 * (a * F) :=
    norm_mulVec_le_rowSum _ (walk_rowSum hc hdeg) (mul_nonneg ha hF0) (norm_mulVec_le_rowSum X hrow hF0 hf) x
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
  have h2 : τ * ‖(cplx (walkMatrix c Λ) *ᵥ (X *ᵥ f)) x‖ ≤ τ₀ * (a * F) := by
    rw [one_mul] at h1
    exact mul_le_mul hτ₀ h1 (norm_nonneg _) (hτ.trans hτ₀)
  nlinarith [hf x]

/-- The Euclidean norm of the adapted test `f + τ S X̄ f`. -/
lemma ft_l2_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (X : Matrix Λ Λ ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hrow : ∀ x, ∑ y, ‖X x y‖ ≤ a) (hcol : ∀ y, ∑ x, ‖X x y‖ ≤ a) (f : Λ → ℂ) {τ τ₀ : ℝ} (hτ : 0 ≤ τ)
    (hτ₀ : τ ≤ τ₀) :
    √(∑ x, ‖adaptedTest (walkMatrix c Λ) τ X f x‖ ^ 2) ≤ √(∑ x, ‖f x‖ ^ 2) * (1 + τ₀ * a) := by
  have e : ∀ v : Λ → ℂ, √(∑ x, ‖v x‖ ^ 2) = ‖WithLp.toLp 2 v‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
  have h1 : √(∑ x, ‖(cplx (walkMatrix c Λ) *ᵥ (X *ᵥ f)) x‖ ^ 2) ≤ a * √(∑ x, ‖f x‖ ^ 2) := by
    refine (vecNorm2_mulVec_le_schur _ zero_le_one (walk_rowSum hc hdeg) (walk_colSum hc hdeg) _).trans ?_
    rw [one_mul]
    exact vecNorm2_mulVec_le_schur X ha hrow hcol f
  unfold adaptedTest
  rw [← Matrix.mulVec_mulVec]
  rw [e, e] at h1
  rw [e, e]
  rw [WithLp.toLp_add, WithLp.toLp_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
  have h2 : τ * ‖WithLp.toLp 2 (cplx (walkMatrix c Λ) *ᵥ (X *ᵥ f))‖ ≤ τ₀ * (a * ‖WithLp.toLp 2 f‖) :=
    mul_le_mul hτ₀ h1 (norm_nonneg _) (hτ.trans hτ₀)
  nlinarith [norm_nonneg (WithLp.toLp 2 f)]

end QD.Lib.RowsTestCore
