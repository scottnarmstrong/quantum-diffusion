module

public import QD.Lib.M9FullCore.StepF2
public import QD.Lib.PairBounds
public import QD.Lib.M9FullCore.Grid

/-!
# Lemma 14.20: local agreement of the transforms and of the comparison matrices (Step 3)

proof of Lemma 14.20: "Each retained product … sees the same grid, trace and inverse to the chosen precision in a
box … about the center. … Thus `𝒞, 𝓕` and the expression for `𝒰` agree there". The transform
`T = 1 + κ diag(v - v_*) 𝒬` of the cube and of a subcube agree near a site when the cell averages `𝒬` have the same rows there
(the grids agree, `cellAverage_row_eq`) and the trace gaps `v` agree (`agr_transformT`); the comparison matrices
`Tᵗ 𝓕_L T` built from banded transfers then agree (`agr_comparisonC`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- Rows equal on a ball agree exactly. -/
lemma agr_of_rows {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ : ℝ} {A : Matrix Λ Λ ℂ} {A₂ : Matrix Λ₂ Λ₂ ℂ}
    (hrow : ∀ y w : Λ, y.1 ∈ ball x ρ → A y w = ext h A₂ y w) : Agr h x ρ 0 A A₂ := by
  unfold Agr
  have e : cut (ball x ρ) * (A - ext h A₂) = 0 := by
    ext y w
    rw [cut, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.zero_apply]
    by_cases hy : y.1 ∈ ball x ρ
    · rw [hrow y w hy, sub_self, mul_zero]
    · rw [Set.indicator_of_notMem hy, zero_mul]
  rw [e, norm_zero]

lemma rng_diagonal (d : Λ → ℂ) : Rng id 0 (Matrix.diagonal d) := fun i j hij => by
  have : i = j := by
    by_contra hne
    exact hij (Matrix.diagonal_apply_ne d hne)
  rw [this, QD.Lib.Walk.supDist_self]
  simp

/-- Diagonal matrices agreeing entrywise on a ball. -/
lemma agr_diagonal {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η : ℝ} (hη : 0 ≤ η) (d : Λ → ℂ) (d₂ : Λ₂ → ℂ)
    (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂)
    (hd : ∀ y : Λ, ∀ hy : y.1 ∈ ball x ρ, ‖d y - d₂ ⟨y.1, hR y hy⟩‖ ≤ η) :
    Agr h x ρ η (Matrix.diagonal d) (Matrix.diagonal d₂) := by
  unfold Agr
  have e : cut (ball x ρ) * (Matrix.diagonal d - ext h (Matrix.diagonal d₂)) =
      Matrix.diagonal fun y : Λ => (ball x ρ).indicator 1 y.1 *
        (d y - if hy : y.1 ∈ Λ₂ then d₂ ⟨y.1, hy⟩ else 0) := by
    ext y w
    rw [cut, Matrix.diagonal_mul, Matrix.sub_apply, ext_apply]
    by_cases hyw : y = w
    · subst hyw
      by_cases hy : y.1 ∈ Λ₂ <;> simp [hy]
    · have hne : y.1 ≠ w.1 := fun e => hyw (Subtype.ext e)
      by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [hy, hw, hyw, hne]
  rw [e]
  refine QD.Lib.norm_diagonal_le hη fun y => ?_
  by_cases hb : y.1 ∈ ball x ρ
  · rw [Set.indicator_of_mem hb, Pi.one_apply, one_mul, dite_eq_left (hR y hb)]
    exact hd y hb
  · rw [Set.indicator_of_notMem hb, zero_mul, norm_zero]
    exact hη

lemma cut_transpose (R : Set (Fin 3 → ℤ)) : (cut R : Matrix Λ Λ ℂ)ᵀ = cut R := by
  rw [cut, Matrix.diagonal_transpose]

/-- **Transposes** of matrices of range `r`. -/
lemma Agr.transpose {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η r : ℝ} {A : Matrix Λ Λ ℂ} {A₂ : Matrix Λ₂ Λ₂ ℂ}
    (hA : Rng id r A) (hA₂ : Rng id r A₂) (hAg : Agr h x (ρ + r) η A A₂) : Agr h x ρ η Aᵀ A₂ᵀ := by
  unfold Agr at *
  have hD : Rng id r (A - ext h A₂)ᵀ := (Rng.sub' hA (rng_ext h hA₂)).transpose
  have e : cut (ball x ρ) * (Aᵀ - ext h A₂ᵀ) = (cut (ball x (ρ + r)) * (A - ext h A₂) * cut (ball x ρ))ᵀ := by
    rw [← ext_transpose, ← Matrix.transpose_sub, cut_mul_of_rng hD x ρ]
    simp only [Matrix.transpose_mul, cut_transpose, Matrix.mul_assoc]
  rw [e]
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans ((norm_mul_cut_le _ _).trans hAg)

/-- **Agreement of the transforms** `1 + κ diag(v - v_*) 𝒬` of the cube and of a subcube about a site. -/
lemma agr_transformT {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η : ℝ} (hη : 0 ≤ η) (𝒢 : Finpartition Λ)
    (𝒢₂ : Finpartition Λ₂) (τ : ℝ) (Δ vs : ℂ) (v : Λ → ℂ) (v₂ : Λ₂ → ℂ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ y : Λ₂, ‖v₂ y - vs‖ ≤ a)
    (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂)
    (hpart : ∀ y : Λ, y.1 ∈ ball x ρ → 𝒢₂.part y.1 = 𝒢.part y.1)
    (hv : ∀ y : Λ, ∀ hy : y.1 ∈ ball x ρ, ‖v y - v₂ ⟨y.1, hR y hy⟩‖ ≤ η) :
    Agr h x ρ (‖(τ : ℂ) / (Δ + τ * vs)‖ * η) (transformT (cellAverage 𝒢) τ Δ vs v)
      (transformT (cellAverage 𝒢₂) τ Δ vs v₂) := by
  have hD := agr_diagonal (h := h) hη (fun y => v y - vs) (fun y => v₂ y - vs) hR fun y hy => by
    rw [sub_sub_sub_cancel_right]
    exact hv y hy
  have hQ : Agr h x (ρ + 0) 0 (cellAverage 𝒢) (cellAverage 𝒢₂) := agr_of_rows fun y w hy => by
    rw [add_zero] at hy
    exact cellAverage_row_eq h 𝒢 𝒢₂ y w (hR y hy) (hpart y hy)
  have hP := hD.mul hQ (rng_diagonal _) (QD.Lib.norm_diagonal_le ha0 ha) (QD.Lib.PairBounds.norm_cellAverage_le 𝒢)
  have h1 := (Agr.one (h := h) hR).add (hP.smul ((τ : ℂ) / (Δ + τ * vs)))
  refine h1.mono (le_of_eq ?_)
  ring

/-- **Agreement of the comparison matrices** `Tᵗ 𝓕 T` from agreeing transforms of range `r` and agreeing (banded) transfers,
the subcube's of range `R`. -/
lemma agr_comparisonC {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ r R ηT ηF t f : ℝ} (hR : 0 ≤ R)
    {T F : Matrix Λ Λ ℂ} {T₂ F₂ : Matrix Λ₂ Λ₂ ℂ} (hTr : Rng id r T) (hT₂r : Rng id r T₂) (hF₂r : Rng id R F₂)
    (hTn : ‖T‖ ≤ t) (hT₂n : ‖T₂‖ ≤ t) (hFn : ‖F‖ ≤ f) (hF₂n : ‖F₂‖ ≤ f)
    (hT : Agr h x (ρ + (r + R)) ηT T T₂) (hF : Agr h x (ρ + r) ηF F F₂) :
    Agr h x ρ ((ηT * f + t * ηF) * t + t * f * ηT) (comparisonC T F) (comparisonC T₂ F₂) := by
  have hTt : Agr h x ρ ηT Tᵀ T₂ᵀ := Agr.transpose hTr hT₂r (hT.mono_radius (by linarith))
  have hT₂t : ‖T₂ᵀ‖ ≤ t := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hT₂n
  have h1 := hTt.mul hF hT₂r.transpose hT₂t hFn
  have hf0 : 0 ≤ f := (norm_nonneg _).trans hFn
  have hP₂n : ‖T₂ᵀ * F₂‖ ≤ t * f := (norm_mul_le _ _).trans (mul_le_mul hT₂t hF₂n (norm_nonneg _)
    ((norm_nonneg _).trans hT₂t))
  exact h1.mul hT (hT₂r.transpose.mul hF₂r le_rfl) hP₂n hTn

end QD.Lib.M9FullCore
