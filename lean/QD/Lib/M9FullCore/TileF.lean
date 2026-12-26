module

public import QD.Lib.M9FullCore.LocPoly
public import QD.Lib.M9FullCore.Tiles

/-!
# Lemma 14.20: the asymmetry of a banded matrix from those of subcubes (Step 3)

proof of Lemma 14.20 ("Tiling as in Step 2 … gives `‖𝒞 - 𝒞ᵗ‖ ≤ …`"). A matrix `D` of the cube of range `R ≤ L` whose rows
on the ball of radius `L + R` about every site agree up to `η` with those of a matrix `D₂` of range `R` of a subcube satisfies
`‖D - Dᵗ‖ ≤ √27 (e + 2|Λ|η)`, where `e` bounds the asymmetries `‖D₂ - D₂ᵗ‖` (`norm_asym_le_of_agr`). Here the far part vanishes,
so the tiling of `norm_le_of_local` has no tail term.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- A matrix of range `r` is its own truncation at `r`. -/
lemma trunc_eq_self {r : ℝ} {A : Matrix Λ Λ ℂ} (hA : Rng id r A) : trunc r A = A := by
  ext y w
  simp only [trunc]
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (hA y w (Ne.symm h0))

/-- An entry in a row of the ball is bounded by the restricted norm. -/
lemma norm_entry_le_cut {x : Fin 3 → ℤ} {ρ : ℝ} (D : Matrix Λ Λ ℂ) {y : Λ} (hy : y.1 ∈ ball x ρ) (w : Λ) :
    ‖D y w‖ ≤ ‖cut (ball x ρ) * D‖ := by
  have e : ((cut (ball x ρ) : Matrix Λ Λ ℂ) * D) y w = D y w := by
    rw [cut, Matrix.diagonal_mul, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  rw [← e]
  exact QD.Lib.Walk.norm_entry_le_norm _ y w

lemma Agr.entry_le {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η : ℝ} {D : Matrix Λ Λ ℂ} {D₂ : Matrix Λ₂ Λ₂ ℂ}
    (hA : Agr h x ρ η D D₂) {y : Λ} (hy : y.1 ∈ ball x ρ) (w : Λ) : ‖D y w - ext h D₂ y w‖ ≤ η := by
  rw [← Matrix.sub_apply]
  exact (norm_entry_le_cut _ hy w).trans hA

/-- **The asymmetry of a banded matrix from those of subcubes.** -/
theorem norm_asym_le_of_agr (D : Matrix Λ Λ ℂ) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {R e η : ℝ} (hRL : R ≤ L)
    (he : 0 ≤ e) (hη : 0 ≤ η) (hD : Rng id R D)
    (hloc : ∀ x : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ) (D₂ : Matrix Λ₂ Λ₂ ℂ), Rng id R D₂ ∧
      ‖D₂ - D₂ᵀ‖ ≤ e ∧ Agr h x.1 (L + R) η D D₂) :
    ‖D - Dᵀ‖ ≤ √27 * (e + Λ.card * (2 * η)) := by
  have hfar : ∀ y w : Λ, R < (supDist y.1 w.1 : ℝ) → (D - Dᵀ) y w = 0 := by
    intro y w hyw
    have h1 : D y w = 0 := by
      by_contra h0
      exact absurd (hD y w h0) (not_le.2 hyw)
    have h2 : D w y = 0 := by
      by_contra h0
      have := hD w y h0
      rw [QD.Lib.SupDist.supDist_comm] at this
      exact absurd this (not_le.2 hyw)
    rw [Matrix.sub_apply, Matrix.transpose_apply, h1, h2, sub_zero]
  have hrow : ∀ y, ∑ w ∈ Finset.univ.filter (fun w : Λ => R < (supDist y.1 w.1 : ℝ)), ‖(D - Dᵀ) y w‖ ≤ 0 :=
    fun y => (Finset.sum_eq_zero fun w hw => by rw [hfar y w (Finset.mem_filter.1 hw).2, norm_zero]).le
  have hcol : ∀ w, ∑ y ∈ Finset.univ.filter (fun y : Λ => R < (supDist y.1 w.1 : ℝ)), ‖(D - Dᵀ) y w‖ ≤ 0 :=
    fun w => (Finset.sum_eq_zero fun y hy => by rw [hfar y w (Finset.mem_filter.1 hy).2, norm_zero]).le
  have h := norm_le_of_local (D - Dᵀ) a hL hRL he (by positivity : (0 : ℝ) ≤ 2 * η) le_rfl hrow hcol fun x => ?_
  · simpa using h
  obtain ⟨Λ₂, h, D₂, hD₂, hasym, hag⟩ := hloc x
  refine ⟨Λ₂, h, D₂ - D₂ᵀ, ?_, fun y w hyx hyw => ?_⟩
  · rwa [trunc_eq_self (Rng.sub' hD₂ hD₂.transpose)]
  have hy : y.1 ∈ ball x.1 (L + R) := by
    rw [mem_ball]
    have : (0 : ℝ) ≤ R := le_trans (by positivity) hyw
    linarith
  have hw : w.1 ∈ ball x.1 (L + R) := by
    rw [mem_ball]
    have h1 : (supDist w.1 x.1 : ℝ) ≤ supDist w.1 y.1 + supDist y.1 x.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle w.1 y.1 x.1
    rw [QD.Lib.SupDist.supDist_comm w.1 y.1] at h1
    linarith
  have key : (D - Dᵀ) y w - ext h (D₂ - D₂ᵀ) y w = (D y w - ext h D₂ y w) - (D w y - ext h D₂ w y) := by
    rw [ext_sub, ← ext_transpose]
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  linarith [hag.entry_le hy w, hag.entry_le hw y]

end QD.Lib.M9FullCore
