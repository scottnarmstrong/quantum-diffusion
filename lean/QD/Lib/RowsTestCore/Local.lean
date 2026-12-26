module

public import QD.Lib.RowsTestCore.Drift

/-!
# Lemma 18.6, Step 2: the drift and variance bounds from the sizes of their ingredients (proof of Lemma 18.6)

For one prescribed pair with fixed inputs and test, on the last interval `[s_b, 1]`: bounds `B_Y` on `‖Y_s‖₂`, `B_X` on
`‖X_s - X̄_s‖`, `B_d` on `‖Y^d_s‖₁`, `B_V` on `∑_ι |Y^m_ι u|²` for unit `u`, `a` on the absolute row and column sums of `X̄₁`,
`K` on `‖f_r‖_∞`, `F` on `‖f_r‖₂` and `τ₀` on `τ_b` give
`|drift| ≤ B_Y B_X F (1 + τ₀ a) + B_d K (1 + τ₀ a)` and `var ≤ B_V F² (1 + τ₀ a)²`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The drift and variance bounds on the last interval** (proof of Lemma 18.6). -/
theorem local_bounds [Nonempty Λ] {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (D : Pair Λ M)
    (hS : D.S = walkMatrix c Λ) (G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hsb : D.sb ≤ 1)
    {BY BX Bd BV a K F τ₀ : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hτ₀ : 1 - (D.sb : ℝ) ≤ τ₀)
    (hY : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → √(∑ x, ‖D.Y G₂ G₁ s x‖ ^ 2) ≤ BY)
    (hX : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 →
      matOpNorm (twoRes (G₂ s) (G₁ s) - continuation D.S (s - D.sb) (twoRes (G₂ D.sb) (G₁ D.sb))) ≤ BX)
    (hU : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 →
      IsUnit (1 - ((s - D.sb : ℝ) : ℂ) • (twoRes (G₂ D.sb) (G₁ D.sb) * cplx D.S)))
    (hd : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → ∑ x, ‖rowDrift D.S s (G₂ s) (G₁ s) D.ψ₂ D.ψ₁ x‖ ≤ Bd)
    (hV : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → ∀ u : Λ → ℂ, ∑ x, ‖u x‖ ^ 2 = 1 →
      ∑ ι : CubeDirection Λ M, ‖∑ x, rowNoise D.S s (G₂ s) (G₁ s) D.ψ₂ D.ψ₁ ι x * u x‖ ^ 2 ≤ BV)
    (hrow : ∀ x, ∑ y, ‖D.Xb G₂ G₁ x y‖ ≤ a) (hcol : ∀ y, ∑ x, ‖D.Xb G₂ G₁ x y‖ ≤ a)
    (hfK : ∀ x, ‖D.fr x‖ ≤ K) (hfF : √(∑ x, ‖D.fr x‖ ^ 2) ≤ F) :
    (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 →
      ‖D.drift G₂ G₁ s‖ ≤ BY * (BX * (F * (1 + τ₀ * a))) + Bd * (K * (1 + τ₀ * a))) ∧
    (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → D.var G₂ G₁ s ≤ BV * (F * (1 + τ₀ * a)) ^ 2) := by
  obtain ⟨S, ψ₂, ψ₁, fr, sb⟩ := D
  simp only at hS hsb hτ₀ hY hX hU hd hV hrow hcol hfK hfF ⊢
  subst hS
  have hτ : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 → 0 ≤ (1 - s : ℝ) ∧ (1 - s : ℝ) ≤ τ₀ := fun s h1 h2 => by
    have h1' : (sb : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ 1 := by exact_mod_cast h2
    constructor <;> linarith
  have hft2 : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 →
      √(∑ x, ‖(Pair.ft ⟨walkMatrix c Λ, ψ₂, ψ₁, fr, sb⟩ G₂ G₁ s) x‖ ^ 2) ≤ F * (1 + τ₀ * a) := fun s h1 h2 =>
    (ft_l2_le hc hdeg _ ha hrow hcol fr (hτ s h1 h2).1 (hτ s h1 h2).2).trans
      (mul_le_mul_of_nonneg_right hfF (by nlinarith [(hτ s h1 h2).1, (hτ s h1 h2).2]))
  have hftK : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 → ∀ x,
      ‖(Pair.ft ⟨walkMatrix c Λ, ψ₂, ψ₁, fr, sb⟩ G₂ G₁ s) x‖ ≤ K * (1 + τ₀ * a) := fun s h1 h2 x =>
    ft_sup_le hc hdeg _ hrow fr hK hfK (hτ s h1 h2).1 (hτ s h1 h2).2 ha x
  have hsb1 : sb ≤ (1 : ℝ≥0) := hsb
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have hU1 := hU 1 hsb1 le_rfl
    rw [NNReal.coe_one] at hU1
    rw [Pair.drift_eq _ _ _ s (hU s h1 h2) hU1]
    refine (norm_drift_le hc hdeg _ _ _ _ (hftK s h1 h2)).trans ?_
    have hY0 : 0 ≤ √(∑ x, ‖Pair.Y ⟨walkMatrix c Λ, ψ₂, ψ₁, fr, sb⟩ G₂ G₁ s x‖ ^ 2) := Real.sqrt_nonneg _
    have hm0 : ∀ A : Matrix Λ Λ ℂ, 0 ≤ matOpNorm A := fun A => norm_nonneg _
    have hX0 := (hm0 _).trans (hX s h1 h2)
    have hτ0 : 0 ≤ τ₀ := (hτ s h1 h2).1.trans (hτ s h1 h2).2
    refine add_le_add (mul_le_mul (hY s h1 h2) (mul_le_mul (hX s h1 h2) (hft2 s h1 h2) (Real.sqrt_nonneg _) hX0)
      (mul_nonneg (hm0 _) (Real.sqrt_nonneg _)) (hY0.trans (hY s h1 h2))) ?_
    exact mul_le_mul (hd s h1 h2) le_rfl (mul_nonneg hK (by nlinarith))
      ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hd s h1 h2))
  · unfold Pair.var
    refine (var_le_of_unit _ (hV s h1 h2) _).trans ?_
    have hBV : 0 ≤ BV := by
      obtain ⟨x₀⟩ := ‹Nonempty Λ›
      refine (Finset.sum_nonneg fun ι _ => sq_nonneg _).trans (hV s h1 h2 (Pi.single x₀ 1) ?_)
      rw [Finset.sum_eq_single x₀ (fun y _ hy => by simp [hy]) (by simp)]
      simp
    refine mul_le_mul_of_nonneg_left ?_ hBV
    have hN : 0 ≤ ∑ x, ‖(Pair.ft ⟨walkMatrix c Λ, ψ₂, ψ₁, fr, sb⟩ G₂ G₁ s) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt hN]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hft2 s h1 h2) 2

end QD.Lib.RowsTestCore
