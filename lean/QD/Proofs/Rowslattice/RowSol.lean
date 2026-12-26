module

public import QD.Defs.M13.Solution
public import QD.Defs.Observables.Laws
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex

/-!
# Proposition 18.2, piece (b): the continuum solution is Lipschitz in `κ` and `D`

Source: (Step 3: "the derivative in `D` of (18.16)"; the interpolation in `E₁, E₂, η`
uses the derivative in `κ`). From the derivative bounds of `RowsContinuumClaim` (4), given here as a hypothesis on the
Loewner
interval `[lo, hi]` and the half-plane `θ ≤ Re κ`, the mean value theorem on the two convex sets gives
`|Ψ(D, κ) - Ψ(D', κ')| ≤ K |κ - κ'| + K ‖D - D'‖`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Rowslattice

/-- The Loewner interval is convex: a point of the segment from `D` to `D'`. -/
lemma isLoewnerBetween_segment {lo hi : ℝ} {D D' : Matrix (Fin 3) (Fin 3) ℝ} (hD : IsLoewnerBetween lo hi D)
    (hD' : IsLoewnerBetween lo hi D') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsLoewnerBetween lo hi (D + t • (D' - D)) := by
  intro ξ
  have e : dotProduct ξ ((D + t • (D' - D)) *ᵥ ξ) =
      (1 - t) * dotProduct ξ (D *ᵥ ξ) + t * dotProduct ξ (D' *ᵥ ξ) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_sub, smul_eq_mul]
    ring
  obtain ⟨h1, h2⟩ := hD ξ
  obtain ⟨h1', h2'⟩ := hD' ξ
  have hs : 0 ≤ 1 - t := by linarith
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h1' ht0]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hs, mul_le_mul_of_nonneg_left h2' ht0]

/-- The derivative bounds of `RowsContinuumClaim` (4) at one point `u` and one test `f`, on the Loewner interval `[lo, hi]` and
the
half-plane `θ ≤ Re κ`, with the constant `K`. -/
def RowSolDeriv (lo hi θ K : ℝ) (f : R3 → ℝ) (u : R3) : Prop :=
  ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.IsSymm → IsLoewnerBetween lo hi D → ∀ κ : ℂ, θ ≤ κ.re →
    DifferentiableAt ℂ (fun κ' => rowSolution D κ' f u) κ ∧ ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤ K ∧
    ∀ W : Matrix (Fin 3) (Fin 3) ℝ, W.IsSymm →
      DifferentiableAt ℝ (fun t : ℝ => rowSolution (D + t • W) κ f u) 0 ∧
      ‖deriv (fun t : ℝ => rowSolution (D + t • W) κ f u) 0‖ ≤ K * matOpNorm W

/-- Lipschitz in `κ` at a fixed matrix. -/
lemma norm_rowSolution_sub_kappa {lo hi θ K : ℝ} {f : R3 → ℝ} {u : R3} (hd : RowSolDeriv lo hi θ K f u)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hDl : IsLoewnerBetween lo hi D) {κ κ' : ℂ} (hκ : θ ≤ κ.re)
    (hκ' : θ ≤ κ'.re) : ‖rowSolution D κ f u - rowSolution D κ' f u‖ ≤ K * ‖κ - κ'‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le (f := fun κ'' => rowSolution D κ'' f u)
    (fun x hx => (hd D hD hDl x hx).1) (fun x hx => (hd D hD hDl x hx).2.1) (convex_halfSpace_re_ge θ) hκ' hκ

/-- Lipschitz in `D` at a fixed `κ`, along the segment from `D'` to `D`. -/
lemma norm_rowSolution_sub_matrix {lo hi θ K : ℝ} {f : R3 → ℝ} {u : R3} (hd : RowSolDeriv lo hi θ K f u)
    {D D' : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hD' : D'.IsSymm) (hDl : IsLoewnerBetween lo hi D)
    (hDl' : IsLoewnerBetween lo hi D') {κ : ℂ} (hκ : θ ≤ κ.re) :
    ‖rowSolution D κ f u - rowSolution D' κ f u‖ ≤ K * matOpNorm (D - D') := by
  set W := D - D' with hW
  have hWs : W.IsSymm := by
    rw [hW]
    exact Matrix.IsSymm.sub hD hD'
  set g : ℝ → ℂ := fun t => rowSolution (D' + t • W) κ f u with hg
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (D' + t • W).IsSymm ∧ IsLoewnerBetween lo hi (D' + t • W) := fun t ht =>
    ⟨Matrix.IsSymm.add hD' (Matrix.IsSymm.smul hWs t), isLoewnerBetween_segment hDl' hDl ht.1 ht.2⟩
  have hshift : ∀ t : ℝ, g = fun x => rowSolution ((D' + t • W) + (x - t) • W) κ f u := fun t => by
    funext x
    simp only [hg]
    congr 1
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (deriv (fun s : ℝ => rowSolution ((D' + t • W) + s • W) κ f u) 0) t :=
    fun t ht => by
      obtain ⟨hs, hl⟩ := hpt t ht
      have k : DifferentiableAt ℝ (fun s : ℝ => rowSolution ((D' + t • W) + s • W) κ f u) 0 :=
        ((hd _ hs hl κ hκ).2.2 W hWs).1
      rw [hshift t]
      exact HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact k.hasDerivAt)
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := K * matOpNorm W) (s := Set.Icc (0 : ℝ) 1)
    (fun t ht => (hder t ht).differentiableAt)
    (fun t ht => by
      rw [(hder t ht).deriv]
      obtain ⟨hs, hl⟩ := hpt t ht
      exact ((hd _ hs hl κ hκ).2.2 W hWs).2)
    (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have g1 : g 1 = rowSolution D κ f u := by
    simp only [hg, one_smul, hW, add_sub_cancel]
  have g0 : g 0 = rowSolution D' κ f u := by
    simp only [hg, zero_smul, add_zero]
  rw [g1, g0] at key
  simpa using key

/-- **Lipschitz in `(κ, D)`**: `|Ψ(D, κ) - Ψ(D', κ')| ≤ K |κ - κ'| + K ‖D - D'‖`. -/
lemma norm_rowSolution_sub_le {lo hi θ K : ℝ} {f : R3 → ℝ} {u : R3} (hd : RowSolDeriv lo hi θ K f u)
    {D D' : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hD' : D'.IsSymm) (hDl : IsLoewnerBetween lo hi D)
    (hDl' : IsLoewnerBetween lo hi D') {κ κ' : ℂ} (hκ : θ ≤ κ.re) (hκ' : θ ≤ κ'.re) :
    ‖rowSolution D κ f u - rowSolution D' κ' f u‖ ≤ K * ‖κ - κ'‖ + K * matOpNorm (D - D') := by
  have e : rowSolution D κ f u - rowSolution D' κ' f u =
      (rowSolution D κ f u - rowSolution D κ' f u) + (rowSolution D κ' f u - rowSolution D' κ' f u) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_rowSolution_sub_kappa hd hD hDl hκ hκ')
    (norm_rowSolution_sub_matrix hd hD hD' hDl hDl' hκ'))

end QD.Rowslattice
