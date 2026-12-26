module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Quadratic forms on `ℝⁿ` from the parallelogram law

* `exists_matrix_of_parallelogram`: a nonnegative function `q` on `ι → ℝ` (`ι` finite) with `q (t • x) = t² q x` and the
  parallelogram law is the quadratic form `x ↦ xᵗ A x` of a symmetric matrix `A` (Jordan–von Neumann, finite-dimensional case;
  the polarization `B x y = (q (x + y) - q (x - y)) / 4` is biadditive, and real-homogeneous because an additive map `ℝ → ℝ`
  bounded on `[0, 1]` is linear).
* `eq_of_isSymm_of_quad`: a symmetric matrix is determined by its quadratic form.
-/

@[expose] public section

open Matrix

namespace QD.AhomExists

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

omit [DecidableEq ι] in
/-- The quadratic form of a symmetric matrix at `x + y`. -/
theorem quad_add {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y)) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  have hyx : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hyx]
  ring

/-- A symmetric matrix is determined by its quadratic form. -/
theorem eq_of_isSymm_of_quad {A A' : Matrix ι ι ℝ} (hA : A.IsSymm) (hA' : A'.IsSymm)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A' *ᵥ x)) : A = A' := by
  ext i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  rw [quad_add hA, quad_add hA', h (Pi.single i 1), h (Pi.single j 1)] at hij
  have hA'ij : Pi.single i 1 ⬝ᵥ (A' *ᵥ Pi.single j 1) = A' i j := by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  have hAij : Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  linarith

end QD.AhomExists
