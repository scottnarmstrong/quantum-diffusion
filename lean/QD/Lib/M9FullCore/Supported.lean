module

public import QD.Lib.M9FullCore.Floor
public import QD.Lib.M9FullCore.Loc
public import QD.Lib.Eigenbasis
public import QD.Lib.RelNormForms

/-!
# Lemma 14.20: (14.37) from the subcube (Step 3)

proof of Lemma 14.20 ("Copy `f` to the corresponding subcube. By (14.34), the comparison of restrictions
and the two returns to `E`, each change of a quadratic form, including the comparison energy itself, is at most `CJ^{-0.35}‖f‖²`.
The first line of (14.26) therefore gives (14.37) … In this step the error in the energy is additive"):
* `form_restrict_le`: for `f` supported on a set `R` of sites of the subcube, the quadratic forms of `A` (cube) and `A₂` (subcube)
  at `f` and at its restriction differ by at most `‖cut R (A - ext A₂)‖ ‖f‖²`;
* `form_le_of_relNorm`: the relative bound `|fᵗYf| ≤ e fᵗΦf` from `relNorm Φ Y ≤ e`;
* `supported_of_near`: the arithmetic of the step: with changes `ε_C ‖f‖²`, `ε_U ‖f‖²` of the two forms, the relative error `e` on
  the subcube and the floor `‖f‖² ≤ K fᵗ𝒰f`, `|fᵗ(𝒞 - 𝒰)f| ≤ (e + (ε_C + ε_U + eε_U)K) fᵗ𝒰f`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- **The arithmetic of (14.37).** -/
lemma supported_of_near {qC qU qC' qU' : ℂ} {e εC εU F K : ℝ} (he : 0 ≤ e) (hεC : 0 ≤ εC) (hεU : 0 ≤ εU)
    (h₁ : ‖qC - qC'‖ ≤ εC * F) (h₂ : ‖qU - qU'‖ ≤ εU * F) (h₃ : ‖qC' - qU'‖ ≤ e * qU'.re)
    (hFK : F ≤ K * qU.re) : ‖qC - qU‖ ≤ (e + (εC + εU + e * εU) * K) * qU.re := by
  have hre : qU'.re ≤ qU.re + εU * F := by
    have h := Complex.abs_re_le_norm (qU - qU')
    rw [Complex.sub_re] at h
    linarith [neg_abs_le (qU.re - qU'.re)]
  have e1 : qC - qU = (qC - qC') + (qC' - qU') + (qU' - qU) := by ring
  rw [e1]
  have h4 : ‖qC - qC' + (qC' - qU') + (qU' - qU)‖ ≤ ‖qC - qC'‖ + ‖qC' - qU'‖ + ‖qU' - qU‖ := norm_add₃_le
  rw [norm_sub_rev qU' qU] at h4
  have h5 : e * qU'.re ≤ e * (qU.re + εU * F) := mul_le_mul_of_nonneg_left hre he
  have h6 : (εC + εU + e * εU) * F ≤ (εC + εU + e * εU) * (K * qU.re) :=
    mul_le_mul_of_nonneg_left hFK (by positivity)
  nlinarith

/-- A relative norm at most `e` bounds the quadratic form of a real vector. -/
lemma form_le_of_relNorm {n : Type*} [Fintype n] [DecidableEq n] {Φ Y : Matrix n n ℂ} {e : ℝ} (he : 0 ≤ e)
    (hΦ : Φ.PosSemidef) (h : relNorm Φ Y ≤ ENNReal.ofReal e) (v : n → ℂ) :
    ‖star v ⬝ᵥ (Y *ᵥ v)‖ ≤ e * (star v ⬝ᵥ (Φ *ᵥ v)).re := by
  have h1 := QD.Lib.RelNormForms.norm_form_le_of_relNorm_le he h v v
  have h0 : 0 ≤ (star v ⬝ᵥ (Φ *ᵥ v)).re := (Complex.le_def.1 (hΦ.dotProduct_mulVec_nonneg v)).1
  rw [mul_assoc, QD.Lib.RelNormForms.formLen, Real.mul_self_sqrt h0] at h1
  exact h1

lemma dot_cut_eq {R : Set (Fin 3 → ℤ)} {v : Λ → ℂ} (hv : ∀ x : Λ, v x ≠ 0 → x.1 ∈ R) (w : Λ → ℂ) :
    v ⬝ᵥ w = v ⬝ᵥ ((cut R : Matrix Λ Λ ℂ) *ᵥ w) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cut, Matrix.mulVec_diagonal]
  by_cases hx : x.1 ∈ R
  · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · have : v x = 0 := by
      by_contra h0
      exact hx (hv x h0)
    rw [this, zero_mul, zero_mul]

/-- The quadratic form of an extended matrix at a vector of the subcube. -/
lemma dot_ext_eq (h : Λ₂ ⊆ Λ) (A₂ : Matrix Λ₂ Λ₂ ℂ) (v : Λ → ℂ) :
    v ⬝ᵥ (ext h A₂ *ᵥ v) = (fun y : Λ₂ => v ⟨y.1, h y.2⟩) ⬝ᵥ (A₂ *ᵥ fun y : Λ₂ => v ⟨y.1, h y.2⟩) := by
  have h1 : (incl h)ᴴ *ᵥ v = fun y : Λ₂ => v ⟨y.1, h y.2⟩ := by
    funext w
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨w.1, h w.2⟩]
    · simp [incl, Matrix.conjTranspose_apply]
    · intro y _ hy
      have : ¬ y.1 = w.1 := fun e => hy (Subtype.ext e)
      simp [incl, Matrix.conjTranspose_apply, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have h2 : v ᵥ* incl h = fun y : Λ₂ => v ⟨y.1, h y.2⟩ := by
    funext w
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨w.1, h w.2⟩]
    · simp [incl]
    · intro y _ hy
      have : ¬ y.1 = w.1 := fun e => hy (Subtype.ext e)
      simp [incl, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [ext, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h2, h1]

lemma nv_sq_ofReal (f : Λ → ℝ) : QD.Lib.nv (fun x => (f x : ℂ)) ^ 2 = ∑ x, f x ^ 2 := by
  rw [QD.Lib.nv, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.norm_real, sq_abs]

/-- **Comparison of restrictions**: the quadratic forms on the cube and on the subcube at a vector supported in `R`. -/
lemma form_restrict_le (h : Λ₂ ⊆ Λ) {R : Set (Fin 3 → ℤ)} (A : Matrix Λ Λ ℂ)
    (A₂ : Matrix Λ₂ Λ₂ ℂ) (f : Λ → ℝ) (hf : ∀ x : Λ, f x ≠ 0 → x.1 ∈ R) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ (A *ᵥ fun x => (f x : ℂ)) -
        (fun y : Λ₂ => (f ⟨y.1, h y.2⟩ : ℂ)) ⬝ᵥ (A₂ *ᵥ fun y : Λ₂ => (f ⟨y.1, h y.2⟩ : ℂ))‖ ≤
      ‖cut R * (A - ext h A₂)‖ * ∑ x, f x ^ 2 := by
  set v : Λ → ℂ := fun x => (f x : ℂ) with hvdef
  have hv : ∀ x : Λ, v x ≠ 0 → x.1 ∈ R := fun x hx => hf x fun h0 => hx (by rw [hvdef]; simp [h0])
  have e1 := dot_ext_eq h A₂ v
  have e2 : v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (ext h A₂ *ᵥ v) = star v ⬝ᵥ ((cut R * (A - ext h A₂)) *ᵥ v) := by
    rw [star_ofReal_vec, ← dotProduct_sub, ← Matrix.sub_mulVec, dot_cut_eq hv, Matrix.mulVec_mulVec]
  rw [← e1, e2]
  refine (QD.Lib.dot_le _ v v).trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, nv_sq_ofReal]

end QD.Lib.M9FullCore
