module

public import QD.Defs.M11.Inputs

/-!
# Library: the cube input of a Brownian family in the standardized coordinates

§16.2 (the inputs at `s` are `W_ι(s)/√s`) and the proof of Proposition 17.1 ("Given the input at
`s_J`, the later increments are fresh"): with `S = walkMatrix c Λ`,

* `cubeInputOf_div_sqrt`: `cubeInputOf c (v/√s) Λ s = ∑_ι v_ι V_ι` for `s > 0`;
* `hermitianBM_eq_cubeInputOf_std`: `H^Λ_s = cubeInputOf c (W(s)/√s) Λ s`;
* `hermitianBM_eq_cubeInputOf_add`: `H^Λ_{s₂} = cubeInputOf c (W(s₁)/√s₁) Λ s₁ +
  cubeInputOf c ((W(s₂) - W(s₁))/√(s₂ - s₁)) Λ (s₂ - s₁)` for `0 < s₁ < s₂`.

Written for Proposition 17.1; the one-time form is also the identity used by Proposition 16.3.
-/

@[expose] public section

open scoped NNReal

namespace QD.Lib.BrownianCubeInput

variable {M : ℕ} {Ω : Type*}

/-- `cubeInputOf c (v/√s) Λ s = ∑_ι v_ι V_ι` for `s > 0`. -/
lemma cubeInputOf_div_sqrt (c : Cond) (Λ : Finset Site) {s : ℝ} (hs : 0 < s) (v : LatticeDirection M → ℝ) :
    cubeInputOf c (fun ι => v ι / √s) Λ s =
      ∑ ι : CubeDirection Λ M, ((v ι.toLattice : ℝ) : ℂ) • direction (walkMatrix c Λ) ι := by
  have hq : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
  rw [cubeInputOf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_smul, Complex.ofReal_div, mul_div_cancel₀ _ hq]

/-- **The cube input at one time** in the standardized coordinates `W(s)/√s`. -/
lemma hermitianBM_eq_cubeInputOf_std (c : Cond) (Λ : Finset Site) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) {s : ℝ≥0}
    (hs : 0 < s) (ω : Ω) :
    hermitianBM (walkMatrix c Λ) W s ω = cubeInputOf c (fun ι => W ι s ω / √(s : ℝ)) Λ s := by
  rw [cubeInputOf_div_sqrt c Λ (NNReal.coe_pos.2 hs) fun ι => W ι s ω, hermitianBM]

/-- **The cube input at a later time** in the standardized values at `s₁` and increments on `[s₁, s₂]`. -/
lemma hermitianBM_eq_cubeInputOf_add (c : Cond) (Λ : Finset Site) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    {s₁ s₂ : ℝ≥0} (h₀ : 0 < s₁) (h : s₁ < s₂) (ω : Ω) :
    hermitianBM (walkMatrix c Λ) W s₂ ω = cubeInputOf c (fun ι => W ι s₁ ω / √(s₁ : ℝ)) Λ s₁ +
      cubeInputOf c (fun ι => (W ι s₂ ω - W ι s₁ ω) / √((s₂ : ℝ) - s₁)) Λ ((s₂ : ℝ) - s₁) := by
  rw [cubeInputOf_div_sqrt c Λ (NNReal.coe_pos.2 h₀) fun ι => W ι s₁ ω,
    cubeInputOf_div_sqrt c Λ (sub_pos.2 (NNReal.coe_lt_coe.2 h)) fun ι => W ι s₂ ω - W ι s₁ ω, hermitianBM,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← add_smul, Complex.ofReal_sub, add_sub_cancel]

end QD.Lib.BrownianCubeInput
