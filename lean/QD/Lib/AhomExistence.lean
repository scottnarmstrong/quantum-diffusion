module

public import QD.Lib.AhomEnergy
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Library: existence of the homogenized matrix `ā` (1.3)

 The energy lemmas already in the library are in `QD.Lib.AhomEnergy`.

* `energy_smul`, `energy_par`: the energy is jointly quadratic in `(ξ, u)`.
* `ahomQuad_nonneg`, `ahomQuad_smul`, `ahomQuad_par`: the infimum `ahomQuad μ` is nonnegative, `2`-homogeneous and satisfies the
  parallelogram law.
* `exists_matrix_of_parallelogram`: Jordan–von Neumann on `ℝⁿ`.
* `exists_isHomogenizedMatrix`: `ā` exists when `0 ≤ c_{0,e_j} ≤ ½` almost surely.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD.Lib.AhomExistence

open QD.Lib.AhomEnergy

variable {μ : Measure Cond}

theorem energy_smul (t : ℝ) (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) :
    ahomEnergy μ (t • ξ) ((t • u : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) =
      t ^ 2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) := by
  unfold ahomEnergy
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul t u] with c h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem energy_par [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) (u v : Lp (Fin 3 → ℝ) 2 μ) :
    ahomEnergy μ (ξ + η) ((u + v : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) +
        ahomEnergy μ (ξ - η) ((u - v : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) =
      2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
  unfold ahomEnergy
  rw [← integral_add (integrable_energy hc _ _) (integrable_energy hc _ _), ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((integrable_energy hc _ _).const_mul _)
      ((integrable_energy hc _ _).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v] with c h1 h2
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem ahomQuad_nonneg (hc : CondBounds μ) (ξ : Fin 3 → ℝ) : 0 ≤ ahomQuad μ ξ :=
  le_ahomQuad ξ fun _ _ => energy_nonneg hc ξ _

theorem ahomQuad_smul_le (hc : CondBounds μ) (t : ℝ) (ξ : Fin 3 → ℝ) : ahomQuad μ (t • ξ) ≤ t ^ 2 * ahomQuad μ ξ := by
  have : Nonempty (closure (gradientFields μ)) := ⟨⟨0, zero_mem_closure⟩⟩
  conv_rhs => rw [ahomQuad, Real.mul_iInf_of_nonneg (sq_nonneg t)]
  refine le_ciInf fun u => ?_
  rw [← energy_smul]
  exact ahomQuad_le hc _ (smul_mem_closure t u.2)

theorem ahomQuad_smul (hc : CondBounds μ) (t : ℝ) (ξ : Fin 3 → ℝ) : ahomQuad μ (t • ξ) = t ^ 2 * ahomQuad μ ξ := by
  refine le_antisymm (ahomQuad_smul_le hc t ξ) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_pow two_ne_zero, zero_mul]
    exact ahomQuad_nonneg hc _
  · have h := ahomQuad_smul_le hc t⁻¹ (t • ξ)
    rw [inv_smul_smul₀ ht] at h
    have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul] at h2

theorem ahomQuad_par_le [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) :
    ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤ 2 * ahomQuad μ ξ + 2 * ahomQuad μ η := by
  have h1 : ∀ u ∈ closure (gradientFields μ), ∀ v ∈ closure (gradientFields μ),
      ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤
        2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
    intro u hu v hv
    rw [← energy_par hc]
    exact add_le_add (ahomQuad_le hc _ (add_mem_closure hu hv)) (ahomQuad_le hc _ (sub_mem_closure hu hv))
  have h2 : ∀ v ∈ closure (gradientFields μ), ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤
      2 * ahomQuad μ ξ + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
    intro v hv
    have : (ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) - 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ)) / 2 ≤
        ahomQuad μ ξ :=
      le_ahomQuad ξ fun u hu => by linarith [h1 u hu v hv]
    linarith
  have : (ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) - 2 * ahomQuad μ ξ) / 2 ≤ ahomQuad μ η :=
    le_ahomQuad η fun v hv => by linarith [h2 v hv]
  linarith

theorem ahomQuad_par [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) :
    ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) = 2 * ahomQuad μ ξ + 2 * ahomQuad μ η := by
  refine le_antisymm (ahomQuad_par_le hc ξ η) ?_
  have h := ahomQuad_par_le hc (ξ + η) (ξ - η)
  rw [show ξ + η + (ξ - η) = (2 : ℝ) • ξ by rw [two_smul]; abel,
    show ξ + η - (ξ - η) = (2 : ℝ) • η by rw [two_smul]; abel, ahomQuad_smul hc, ahomQuad_smul hc] at h
  linarith

/-- An additive map `ℝ → ℝ` bounded on `[0, 1]` is linear. -/
theorem additive_linear_of_bdd (g : ℝ → ℝ) (hadd : ∀ s t, g (s + t) = g s + g t) (M : ℝ)
    (hM : ∀ s, 0 ≤ s → s ≤ 1 → |g s| ≤ M) (s : ℝ) : g s = s * g 1 := by
  set G : ℝ →+ ℝ := AddMonoidHom.mk' g hadd with hG
  have hGg : ∀ x, G x = g x := fun _ => rfl
  -- `h t = g t - t g 1` is additive and vanishes on the integers
  have hint : ∀ (k : ℤ) (x : ℝ), g ((k : ℝ) * x) = (k : ℝ) * g x := by
    intro k x
    have := map_zsmul G k x
    simpa [hGg, zsmul_eq_mul] using this
  have hnat : ∀ (k : ℕ) (x : ℝ), g ((k : ℝ) * x) = (k : ℝ) * g x := by
    intro k x
    exact_mod_cast hint k x
  have hbound : ∀ x, |g x - x * g 1| ≤ M + |g 1| := by
    intro x
    have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
    have h0 := Int.fract_nonneg x
    have h1 := (Int.fract_lt_one x).le
    have hfl : g x - x * g 1 = g (Int.fract x) - Int.fract x * g 1 := by
      conv_lhs => rw [hx, hadd, ← mul_one (⌊x⌋ : ℝ), hint]
      ring_nf
    rw [hfl]
    calc |g (Int.fract x) - Int.fract x * g 1| ≤ |g (Int.fract x)| + |Int.fract x * g 1| := abs_sub _ _
      _ ≤ M + |g 1| := by
        refine add_le_add (hM _ h0 h1) ?_
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1
  by_contra hne
  have hpos : 0 < |g s - s * g 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + |g 1|) / |g s - s * g 1|)
  have hns := hbound ((n : ℝ) * s)
  have hlin : g ((n : ℝ) * s) - (n : ℝ) * s * g 1 = (n : ℝ) * (g s - s * g 1) := by
    rw [hnat]
    ring_nf
  rw [hlin, abs_mul, Nat.abs_cast] at hns
  rw [div_lt_iff₀ hpos] at hn
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Jordan–von Neumann on `ℝⁿ`.** A nonnegative, `2`-homogeneous function satisfying the parallelogram law is the quadratic
form of a symmetric matrix. -/
theorem exists_matrix_of_parallelogram (q : (ι → ℝ) → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hsmul : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    ∃ A : Matrix ι ι ℝ, A.IsSymm ∧ ∀ x, x ⬝ᵥ (A *ᵥ x) = q x := by
  have hq00 : q 0 = 0 := by simpa using hsmul 0 0
  have hneg : ∀ x, q (-x) = q x := fun x => by simpa using hsmul (-1) x
  let B : (ι → ℝ) → (ι → ℝ) → ℝ := fun x y => (q (x + y) - q (x - y)) / 4
  have hB : ∀ x y, B x y = (q (x + y) - q (x - y)) / 4 := fun _ _ => rfl
  have hBsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hB, hB, add_comm x y, ← neg_sub y x, hneg]
  have hBneg : ∀ x y, B (-x) y = -B x y := by
    intro x y
    rw [hB, hB, show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, hneg, hneg]
    ring
  have hBpar : ∀ x x' y, B (x + x') y + B (x - x') y = 2 * B x y := by
    intro x x' y
    have h1 := hpar (x + y) x'
    have h2 := hpar (x - y) x'
    rw [hB, hB, hB]
    rw [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at h1
    rw [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at h2
    linarith
  have hBadd : ∀ x x' y, B (x + x') y = B x y + B x' y := by
    intro x x' y
    have h1 := hBpar x x' y
    have h2 := hBpar x' x y
    rw [add_comm x' x, show x' - x = -(x - x') by abel, hBneg] at h2
    linarith
  have hBsmul : ∀ (t : ℝ) x y, B (t • x) y = t * B x y := by
    intro t x y
    refine additive_linear_of_bdd (fun s => B (s • x) y) (fun s s' => by simp only [add_smul, hBadd])
      ((q x + q y) / 2) (fun s h0 h1 => ?_) t |>.trans (by rw [one_smul])
    have hp := hpar (s • x) y
    rw [hsmul] at hp
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have ha := hq0 (s • x + y)
    have hb := hq0 (s • x - y)
    have hqx := hq0 x
    rw [abs_le, hB]
    constructor <;> nlinarith
  have hBxx : ∀ x, B x x = q x := by
    intro x
    rw [hB, sub_self, hq00, ← two_smul ℝ x, hsmul]
    ring
  let Bl : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ B hBadd (fun t x y => by rw [hBsmul, smul_eq_mul])
      (fun x y y' => by rw [hBsymm, hBadd, hBsymm y, hBsymm y'])
      (fun t x y => by rw [hBsymm, hBsmul, hBsymm, smul_eq_mul])
  refine ⟨LinearMap.toMatrix₂' ℝ Bl, IsSymm.ext fun i j => ?_, fun x => ?_⟩
  · rw [LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply]
    exact hBsymm _ _
  · rw [← toLinearMap₂'_apply', toLinearMap₂'_toMatrix']
    exact hBxx x

/-- The homogenized matrix `ā` of (1.3) exists. -/
theorem exists_isHomogenizedMatrix [IsFiniteMeasure μ] (hc : CondBounds μ) : ∃ A, IsHomogenizedMatrix μ A := by
  obtain ⟨A, hA, hq⟩ := exists_matrix_of_parallelogram (ahomQuad μ) (ahomQuad_nonneg hc)
    (ahomQuad_smul hc) (ahomQuad_par hc)
  exact ⟨A, hA, hq⟩

end QD.Lib.AhomExistence
