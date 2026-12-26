module

public import QD.Statements.Background.AhomExists
public import QD.Proofs.AhomExists.Energy
public import QD.Proofs.AhomExists.QuadForm

/-!
# Proof of `QD.AhomExists.Stmt` (`AhomExists`)

The infimum `ahomQuad μ` of (1.3) is nonnegative, `2`-homogeneous and satisfies the parallelogram law (the energy is
jointly quadratic in `(ξ, u)` and the closure of the stationary gradients is a linear subspace), hence it is the quadratic form
of a symmetric matrix (`exists_matrix_of_parallelogram`); a symmetric matrix is determined by its quadratic form. The bounds:
`u = 0` gives `≤ ½ |ξ|²` since `c_{0,e_j} ≤ degree ≤ ½`; every field of the closure has mean zero (stationarity), so
`c_{0,e_j} (ξ_j + u_j)² ≥ c_* (ξ_j² + 2 ξ_j u_j)` integrates to `≥ c_* |ξ|²`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD.AhomExists

variable {μ : Measure Cond} {cstar : ℝ}

/-- (C3) with `c_* > 0` gives `c_* ≤ c_{0,e_j} ≤ ½` almost surely. -/
theorem cond_bounds (hcs : 0 < cstar) (hell : IsElliptic cstar μ) :
    ∀ᵐ c ∂μ, ∀ j : Fin 3, cstar ≤ c 0 j ∧ c 0 j ≤ 1 / 2 := by
  filter_upwards [hell] with c ⟨h1, h2⟩
  intro j
  refine ⟨h1 0 j, ?_⟩
  have hd := h2 0
  have hle := Finset.single_le_sum (f := fun j' : Fin 3 => c 0 j' + c (0 - coordVec j') j')
    (fun j' _ => by linarith [h1 0 j', h1 (0 - coordVec j') j']) (Finset.mem_univ j)
  simp only [Cond.degree] at hd
  linarith [h1 (0 - coordVec j) j]

theorem condBounds (hcs : 0 < cstar) (hell : IsElliptic cstar μ) : CondBounds μ := by
  filter_upwards [cond_bounds hcs hell] with c h j
  exact ⟨hcs.le.trans (h j).1, (h j).2⟩

theorem ahomQuad_le_half [IsProbabilityMeasure μ] (hcs : 0 < cstar) (hell : IsElliptic cstar μ) (ξ : Fin 3 → ℝ) :
    ahomQuad μ ξ ≤ 1 / 2 * dotProduct ξ ξ := by
  refine (ahomQuad_le (condBounds hcs hell) ξ zero_mem_closure).trans ?_
  unfold ahomEnergy
  calc ∫ c, ∑ j : Fin 3, c 0 j * (ξ j + ((0 : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) c j) ^ 2 ∂μ
      ≤ ∫ _c, 1 / 2 * dotProduct ξ ξ ∂μ := by
        refine integral_mono_ae (integrable_energy (condBounds hcs hell) ξ 0) (integrable_const _) ?_
        filter_upwards [cond_bounds hcs hell, Lp.coeFn_zero (Fin 3 → ℝ) 2 μ] with c hc h0
        simp only [h0, Pi.zero_apply, add_zero, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by nlinarith [(hc j).2, sq_nonneg (ξ j)]
    _ = 1 / 2 * dotProduct ξ ξ := by simp

theorem le_ahomQuad_of_stationary [IsProbabilityMeasure μ] (hcs : 0 < cstar) (hell : IsElliptic cstar μ)
    (hstat : IsStationary μ) (ξ : Fin 3 → ℝ) : cstar * dotProduct ξ ξ ≤ ahomQuad μ ξ := by
  refine le_ahomQuad ξ fun u hu => ?_
  have hj : ∀ j : Fin 3, ∫ c, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ =
      cstar * (ξ j * ξ j) := by
    intro j
    calc ∫ c, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ
        = ∫ c, (cstar * (ξ j * ξ j) + 2 * cstar * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ := by
          congr 1
          funext c
          ring
      _ = cstar * (ξ j * ξ j) + 2 * cstar * ξ j * ∫ c, (u : Cond → Fin 3 → ℝ) c j ∂μ := by
          rw [integral_add (integrable_const _) ((integrable_comp j u).const_mul _),
            integral_const_mul (2 * cstar * ξ j)]
          simp
      _ = cstar * (ξ j * ξ j) := by rw [integral_comp_eq_zero hstat j hu, mul_zero, add_zero]
  have hintj : ∀ j : Fin 3,
      Integrable (fun c => cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j)) μ := fun j =>
    ((integrable_const _).add ((integrable_comp j u).const_mul (2 * ξ j))).const_mul cstar
  have hint : Integrable (fun c => ∑ j : Fin 3, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j)) μ :=
    integrable_finsetSum _ fun j _ => hintj j
  calc cstar * dotProduct ξ ξ
      = ∫ c, ∑ j : Fin 3, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ := by
        rw [integral_finsetSum _ fun j _ => hintj j]
        simp only [hj, dotProduct, Finset.mul_sum]
    _ ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) := by
        refine integral_mono_ae hint (integrable_energy (condBounds hcs hell) ξ u) ?_
        filter_upwards [cond_bounds hcs hell] with c hc
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith [mul_le_mul_of_nonneg_right (hc j).1 (sq_nonneg (ξ j + (u : Cond → Fin 3 → ℝ) c j)),
          mul_nonneg hcs.le (sq_nonneg ((u : Cond → Fin 3 → ℝ) c j))]

/-- **The homogenized matrix exists, is unique, and lies between `c_* Id_3` and `½ Id_3`.** -/
theorem proof : QD.AhomExists.Stmt := by
  intro μ cstar R ⟨hprob, hcs, _, _, hstat, _, hell⟩
  have hc := condBounds hcs hell
  refine ⟨?_, fun A A' hA hA' => eq_of_isSymm_of_quad hA.1 hA'.1 fun x => (hA.2 x).trans (hA'.2 x).symm,
    fun A hA ξ => ?_⟩
  · obtain ⟨A, hA, hq⟩ := exists_matrix_of_parallelogram (ahomQuad μ) (ahomQuad_nonneg hc)
      (ahomQuad_smul hc) (ahomQuad_par hc)
    exact ⟨A, hA, hq⟩
  · rw [hA.2 ξ]
    exact ⟨le_ahomQuad_of_stationary hcs hell hstat ξ, ahomQuad_le_half hcs hell ξ⟩

end QD.AhomExists
