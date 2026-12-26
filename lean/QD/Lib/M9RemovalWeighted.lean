module

public import QD.Lib.M9RemovalBlocks
public import QD.Lib.BlockSum

/-!
# Library: the trial series in a profile-weighted norm (proof of Lemma 14.17)

`ProfBound P K Z` says `‖Z_{xy}‖ ≤ K P(x,y)` for every pair of sites, for a positive kernel `P` (the profile `p_J`) with the product
inequality `P(x,u)P(u,y) ≤ C P(x,y)(P(x,u) + P(u,y))` ((14.31)). If `‖G'_{xy}‖ ≤ K P(x,y)` and the site diagonal
`D = diag(d)` has `∑_u P(x,u)|d_u| ≤ s` in both variables, every insertion `Z ↦ G' D Z` multiplies the weighted bound by
`ρ = 2CsK`. For `ρ < 1`:

* the trial series: the terms `(G'D)^k G'` have weighted bound `Kρ^k`, and for every `n`,
  `(A₀ - D)⁻¹ = ∑_{k<n} (G'D)^k G' + (G'D)^n (A₀ - D)⁻¹` with remainder bound `ρ^n K/(1-ρ)`, where `A₀ = G'⁻¹`;
* `A₀ - D` is invertible ("Multiplication in finite volume identifies its sum as the inverse. This argument needs no small operator
  norm of the first insertion"), with weighted bound `K/(1-ρ)`, and it differs from `G'` by at most `ρK/(1-ρ)`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9RemovalWeighted

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {P : Λ → Λ → ℝ}

/-- The weighted bound `‖Z_{xy}‖ ≤ K P(x,y)` at every pair of sites. -/
def ProfBound (P : Λ → Λ → ℝ) (K : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y, ‖block Z x y‖ ≤ K * P x y

/-- A larger constant. -/
lemma ProfBound.mono {K K' : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ProfBound P K Z) (hK : K ≤ K')
    (hP : ∀ x y, 0 ≤ P x y) : ProfBound P K' Z :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right hK (hP x y))

/-- The bound of a sum. -/
lemma ProfBound.add {K₁ K₂ : ℝ} {Y Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₁ : ProfBound P K₁ Y)
    (h₂ : ProfBound P K₂ Z) : ProfBound P (K₁ + K₂) (Y + Z) := fun x y => by
  rw [QD.Lib.M9RemovalBlocks.block_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ x y) (h₂ x y))

/-- The bound of a difference. -/
lemma ProfBound.sub {K₁ K₂ : ℝ} {Y Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₁ : ProfBound P K₁ Y)
    (h₂ : ProfBound P K₂ Z) : ProfBound P (K₁ + K₂) (Y - Z) := fun x y => by
  rw [QD.Lib.M9RemovalBlocks.block_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₁ x y) (h₂ x y))

/-- **One insertion.** A product through a site diagonal `diag(d)` with `∑_u P(x,u)|d_u| ≤ s` in both variables. -/
lemma ProfBound.mul_diag {Cp s K₁ K₂ : ℝ} (hP0 : ∀ x y, 0 ≤ P x y)
    (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y)) {d : Λ → ℂ}
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {Z Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : ProfBound P K₁ Z) (hY : ProfBound P K₂ Y) :
    ProfBound P (2 * Cp * s * K₁ * K₂) (Z * orbDiag d * Y) := fun x y => by
  rw [QD.Lib.BlockSum.block_mul_orbDiag_mul]
  have hCp : 0 ≤ Cp * P x y := by
    rcases (hP0 x y).eq_or_lt with h | h
    · rw [← h, mul_zero]
    · have h1 := hprod x x y
      have hxx : 0 ≤ P x x := hP0 x x
      nlinarith [mul_nonneg hxx (hP0 x y)]
  calc ‖∑ u, d u • (block Z x u * block Y u y)‖ ≤ ∑ u, ‖d u‖ * (K₁ * P x u * (K₂ * P u y)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hZ x u) (hY u y) (norm_nonneg _) (mul_nonneg hK₁ (hP0 x u)))) (norm_nonneg _)
    _ = K₁ * K₂ * ∑ u, ‖d u‖ * (P x u * P u y) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by ring
    _ ≤ K₁ * K₂ * ∑ u, ‖d u‖ * (Cp * P x y * (P x u + P u y)) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hprod x u y) (norm_nonneg _)) (mul_nonneg hK₁ hK₂)
    _ = K₁ * K₂ * (Cp * P x y) * (∑ u, P x u * ‖d u‖ + ∑ u, P u y * ‖d u‖) := by
        rw [← sum_add_distrib, mul_sum, mul_sum]
        exact sum_congr rfl fun u _ => by ring
    _ ≤ K₁ * K₂ * (Cp * P x y) * (s + s) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hrow x) (hcol y)) (mul_nonneg (mul_nonneg hK₁ hK₂) hCp)
    _ = 2 * Cp * s * K₁ * K₂ * P x y := by ring

/-- **Absorption.** If every weighted bound `K` of `Y` improves to `a + ρK` with `ρ < 1`, then `Y` has the bound `a/(1-ρ)`. -/
lemma ProfBound.absorb (hP : ∀ x y, 0 < P x y) {a ρ : ℝ} (hρ : ρ < 1)
    {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ∀ K, 0 ≤ K → ProfBound P K Y → ProfBound P (a + ρ * K) Y) :
    ProfBound P (a / (1 - ρ)) Y := by
  intro x y
  set r : Λ × Λ → ℝ := fun q => ‖block Y q.1 q.2‖ / P q.1 q.2 with hr
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_max_image univ r ⟨(x, y), mem_univ _⟩
  have hr0 : 0 ≤ r q₀ := div_nonneg (norm_nonneg _) (hP _ _).le
  have hb : ProfBound P (r q₀) Y := fun u v => by
    have := hq₀ (u, v) (mem_univ _)
    rwa [hr, div_le_iff₀ (hP u v)] at this
  have h1 := h _ hr0 hb q₀.1 q₀.2
  have h2 : r q₀ * P q₀.1 q₀.2 = ‖block Y q₀.1 q₀.2‖ := div_mul_cancel₀ _ (hP _ _).ne'
  have h3 : r q₀ ≤ a + ρ * r q₀ := by
    rw [← h2] at h1
    exact le_of_mul_le_mul_right h1 (hP _ _)
  have h4 : r q₀ ≤ a / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hb x y).trans (mul_le_mul_of_nonneg_right h4 (hP x y).le)

section Trial

variable {Cp s K : ℝ} {d : Λ → ℂ} {A₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- An insertion `Z ↦ G' D Z` multiplies a weighted bound by `ρ = 2CsK`. -/
lemma insert_bound (hP : ∀ x y, 0 < P x y) (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hG' : ProfBound P K G') {K' : ℝ} (hK' : 0 ≤ K') {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hZ : ProfBound P K' Z) : ProfBound P (2 * Cp * s * K * K') (G' * orbDiag d * Z) :=
  ProfBound.mul_diag (fun x y => (hP x y).le) hprod hrow hcol hK hK' hG' hZ

/-- `1 - G' D` is invertible when `ρ < 1`. -/
lemma isUnit_one_sub (hP : ∀ x y, 0 < P x y) (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hG' : ProfBound P K G') (hρ : 2 * Cp * s * K < 1) : IsUnit (1 - G' * orbDiag d) := by
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
  set u := v - w with hu
  have hu0 : (1 - G' * orbDiag d) *ᵥ u = 0 := by rw [hu, Matrix.mulVec_sub, hvw, sub_self]
  set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.of fun i _ => u i with hZ
  have hZ0 : (1 - G' * orbDiag d) * Z = 0 := by
    ext i j
    have := congrFun hu0 i
    simpa [hZ, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hZeq : Z = G' * orbDiag d * Z := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hZ0
    exact hZ0
  have hb : ProfBound P (0 / (1 - 2 * Cp * s * K)) Z := by
    refine ProfBound.absorb hP hρ fun K' hK' hZK => ?_
    rw [zero_add, hZeq]
    exact insert_bound hP hprod hrow hcol hK hG' hK' hZK
  have hz : ∀ i, u i = 0 := fun i => by
    have h1 := hb i.1 i.1
    rw [zero_div, zero_mul, norm_le_zero_iff] at h1
    have h2 := congrFun (congrFun h1 i.2) i.2
    simpa [block, hZ] using h2
  have : u = 0 := funext hz
  rw [hu, sub_eq_zero] at this
  exact this

/-- `A₀ - D = A₀ (1 - G' D)` is invertible when `A₀ G' = 1 = G' A₀` and `ρ < 1`. -/
lemma isUnit_sub (hAG : A₀ * G' = 1) (hGA : G' * A₀ = 1) (hP : ∀ x y, 0 < P x y)
    (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hG' : ProfBound P K G') (hρ : 2 * Cp * s * K < 1) : IsUnit (A₀ - orbDiag d) := by
  have hA : IsUnit A₀ := ⟨⟨A₀, G', hAG, hGA⟩, rfl⟩
  have e : A₀ - orbDiag d = A₀ * (1 - G' * orbDiag d) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAG, Matrix.one_mul]
  rw [e]
  exact hA.mul (isUnit_one_sub hP hprod hrow hcol hK hG' hρ)

/-- The resolvent identity `(A₀ - D)⁻¹ = G' + G' D (A₀ - D)⁻¹`. -/
lemma inv_eq_add (hGA : G' * A₀ = 1) (hU : IsUnit (A₀ - orbDiag d)) :
    (A₀ - orbDiag d)⁻¹ = G' + G' * orbDiag d * (A₀ - orbDiag d)⁻¹ := by
  have h1 : (A₀ - orbDiag d) * (A₀ - orbDiag d)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have h2 : G' * (A₀ - orbDiag d) * (A₀ - orbDiag d)⁻¹ = G' := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [Matrix.mul_sub, hGA, Matrix.sub_mul, Matrix.one_mul] at h2
  exact sub_eq_iff_eq_add.mp h2

/-- The trial series with remainder: `(A₀ - D)⁻¹ = ∑_{k<n} (G'D)^k G' + (G'D)^n (A₀ - D)⁻¹`. -/
lemma inv_eq_series (hGA : G' * A₀ = 1) (hU : IsUnit (A₀ - orbDiag d)) (n : ℕ) :
    (A₀ - orbDiag d)⁻¹ = ∑ k ∈ range n, (G' * orbDiag d) ^ k * G' + (G' * orbDiag d) ^ n * (A₀ - orbDiag d)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (G' * orbDiag d) ^ n * (A₀ - orbDiag d)⁻¹ =
        (G' * orbDiag d) ^ n * G' + (G' * orbDiag d) ^ (n + 1) * (A₀ - orbDiag d)⁻¹ := by
      conv_lhs => rw [inv_eq_add hGA hU]
      rw [Matrix.mul_add, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [sum_range_succ, add_assoc, ← e]
    exact ih

/-- The weighted bound `K/(1-ρ)` of the trial inverse `(A₀ - D)⁻¹`. -/
lemma inv_bound (hAG : A₀ * G' = 1) (hGA : G' * A₀ = 1) (hP : ∀ x y, 0 < P x y)
    (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hG' : ProfBound P K G') (hρ : 2 * Cp * s * K < 1) :
    ProfBound P (K / (1 - 2 * Cp * s * K)) (A₀ - orbDiag d)⁻¹ := by
  have hU := isUnit_sub hAG hGA hP hprod hrow hcol hK hG' hρ
  refine ProfBound.absorb hP hρ fun K' hK' hb => ?_
  rw [inv_eq_add hGA hU]
  exact hG'.add (insert_bound hP hprod hrow hcol hK hG' hK' hb)

/-- The trial inverse differs from `G'` by at most `ρK/(1-ρ)`. -/
lemma inv_sub_bound (hAG : A₀ * G' = 1) (hGA : G' * A₀ = 1) (hP : ∀ x y, 0 < P x y)
    (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hG' : ProfBound P K G') (hρ : 2 * Cp * s * K < 1) :
    ProfBound P (2 * Cp * s * K * (K / (1 - 2 * Cp * s * K))) ((A₀ - orbDiag d)⁻¹ - G') := by
  have hU := isUnit_sub hAG hGA hP hprod hrow hcol hK hG' hρ
  have e : (A₀ - orbDiag d)⁻¹ - G' = G' * orbDiag d * (A₀ - orbDiag d)⁻¹ := by
    nth_rewrite 1 [inv_eq_add hGA hU]
    abel
  rw [e]
  exact insert_bound hP hprod hrow hcol hK hG' (div_nonneg hK (by linarith))
    (inv_bound hAG hGA hP hprod hrow hcol hK hG' hρ)

/-- The remainder `(G'D)^n (A₀ - D)⁻¹` of the trial series has weighted bound `ρ^n K/(1-ρ)`. -/
lemma series_rem_bound (hAG : A₀ * G' = 1) (hGA : G' * A₀ = 1) (hP : ∀ x y, 0 < P x y)
    (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
    (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
    (hρ0 : 0 ≤ 2 * Cp * s * K) (hG' : ProfBound P K G') (hρ : 2 * Cp * s * K < 1) (n : ℕ) :
    ProfBound P ((2 * Cp * s * K) ^ n * (K / (1 - 2 * Cp * s * K))) ((G' * orbDiag d) ^ n * (A₀ - orbDiag d)⁻¹) := by
  have hK1 : 0 ≤ K / (1 - 2 * Cp * s * K) := div_nonneg hK (by linarith)
  induction n with
  | zero => simpa using inv_bound hAG hGA hP hprod hrow hcol hK hG' hρ
  | succ n ih =>
    rw [pow_succ' (G' * orbDiag d) n, Matrix.mul_assoc]
    have := insert_bound hP hprod hrow hcol hK hG' (mul_nonneg (pow_nonneg hρ0 n) hK1) ih
    convert this using 1
    ring

/-- Two trial inverses: `(A₀ - D₁)⁻¹ - (A₀ - D₂)⁻¹ = (A₀ - D₁)⁻¹ (D₁ - D₂) (A₀ - D₂)⁻¹`. -/
lemma inv_sub_inv {d₁ d₂ : Λ → ℂ} (h₁ : IsUnit (A₀ - orbDiag d₁)) (h₂ : IsUnit (A₀ - orbDiag d₂)) :
    (A₀ - orbDiag d₁)⁻¹ - (A₀ - orbDiag d₂)⁻¹ =
      (A₀ - orbDiag d₁)⁻¹ * (orbDiag d₁ - orbDiag d₂) * (A₀ - orbDiag d₂)⁻¹ := by
  have u₁ := (Matrix.isUnit_iff_isUnit_det _).1 h₁
  have u₂ := (Matrix.isUnit_iff_isUnit_det _).1 h₂
  have e : orbDiag d₁ - orbDiag d₂ = (A₀ - orbDiag d₂) - (A₀ - orbDiag d₁) := by abel
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u₂, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ u₁, Matrix.one_mul]

end Trial

end QD.Lib.M9RemovalWeighted
