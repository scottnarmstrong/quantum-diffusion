module

public import QD.Proofs.M2Agreement.Glue
public import QD.Proofs.M2Agreement.Estimates

/-!
# Lemma 6.17: the contraction (6.35) and the rows and columns

proof of Lemma 6.17, for two cubes whose inputs and walks agree on the rows of a set `𝒜`.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.Resolvent (blockSq blockSq_nonneg)

namespace QD.M2Agreement

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The inclusion of the sites of `Λ₂`. -/
@[expose] def incl (hsub : Λ₂ ⊆ Λ₁) (x : Λ₂) : Λ₁ :=
  ⟨x.1, hsub x.2⟩

lemma incl_injective (hsub : Λ₂ ⊆ Λ₁) : Function.Injective (incl hsub) :=
  fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- The setting of Lemma 6.17 after Step 1 on each cube. -/
structure Agree (hsub : Λ₂ ⊆ Λ₁) (J : ℝ) (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (S₁ : Matrix Λ₁ Λ₁ ℝ) (S₂ : Matrix Λ₂ Λ₂ ℝ) (s : ℝ) (z : ℂ)
    (g₁ : Λ₁ → ℂ) (g₂ : Λ₂ → ℂ) (𝒜 : Finset (Fin 3 → ℤ)) : Prop where
  hJ : 2 ≤ J
  hM : 1 ≤ M
  hs : 1 - s = (J ^ 2)⁻¹
  hzim : z.im = (J ^ 10)⁻¹
  hz : ‖z‖ ≤ 3
  herm₁ : H₁.IsHermitian
  herm₂ : H₂.IsHermitian
  range₁ : IsRangeOne H₁
  range₂ : IsRangeOne H₂
  norm₁ : ‖H₁‖ ≤ J
  norm₂ : ‖H₂‖ ≤ J
  F₁ : CubeFacts J ((J ^ 10)⁻¹) ((J ^ 2)⁻¹) H₁ S₁ s z g₁
  F₂ : CubeFacts J ((J ^ 10)⁻¹) ((J ^ 2)⁻¹) H₂ S₂ s z g₂
  trace₂ : ∀ x, g₂ x = siteTrace (shiftedResolvent H₂ S₂ s z g₂) x
  trace₁ : ∀ x, g₁ x = siteTrace (shiftedResolvent H₁ S₁ s z g₁) x
  sub : 𝒜 ⊆ Λ₂
  rows : ∀ x : Λ₂, x.1 ∈ 𝒜 → ∀ y : Λ₁,
    (y.1 ∉ Λ₂ → block H₁ (incl hsub x) y = 0 ∧ S₁ (incl hsub x) y = 0) ∧
    ∀ hy : y.1 ∈ Λ₂, block H₁ (incl hsub x) y = block H₂ x ⟨y.1, hy⟩ ∧ S₁ (incl hsub x) y = S₂ x ⟨y.1, hy⟩
  nonneg₂ : ∀ x y, 0 ≤ S₂ x y
  stoch₂ : ∀ x, ∑ y, S₂ x y = 1
  near₂ : ∀ x y : Λ₂, S₂ x y ≠ 0 → supDist x.1 y.1 ≤ 1

namespace Agree

variable {hsub : Λ₂ ⊆ Λ₁} {J : ℝ} {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ}
  {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ} {S₁ : Matrix Λ₁ Λ₁ ℝ} {S₂ : Matrix Λ₂ Λ₂ ℝ} {s : ℝ} {z : ℂ}
  {g₁ : Λ₁ → ℂ} {g₂ : Λ₂ → ℂ} {𝒜 : Finset (Fin 3 → ℤ)}

/-- `Ĝ`. -/
@[expose] noncomputable def hatG (H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
    (S₂ : Matrix Λ₂ Λ₂ ℝ) (s : ℝ) (z : ℂ) (g₂ : Λ₂ → ℂ) : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ :=
  (glue H₁ H₂ z (shiftD S₂ s z g₂))⁻¹

lemma J1 (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) : 1 ≤ J :=
  le_trans one_le_two A.hJ

lemma Jpos (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) : 0 < J :=
  lt_of_lt_of_le two_pos A.hJ

lemma glueD_im (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x : Λ₁) :
    (J ^ 10)⁻¹ ≤ (glueD Λ₁ z (shiftD S₂ s z g₂) x).im := by
  unfold glueD
  split_ifs with h
  · exact A.F₂.imShift _
  · exact A.hzim.ge

lemma glue_unit (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) :
    IsUnit (glue H₁ H₂ z (shiftD S₂ s z g₂)) ∧ ‖hatG H₁ H₂ S₂ s z g₂‖ ≤ J ^ 10 := by
  have hJ0 := A.Jpos
  have h := shift_inv _ (glueH_hermitian A.herm₁ A.herm₂) _ (δ := (J ^ 10)⁻¹) (by positivity) A.glueD_im
  rw [inv_inv] at h
  exact h

lemma unit₁ (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) : IsUnit (H₁ - orbDiag (shiftD S₁ s z g₁)) := by
  rw [← shiftedArg_eq_sub]
  exact A.F₁.unit

lemma unit₂ (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) : IsUnit (H₂ - orbDiag (shiftD S₂ s z g₂)) := by
  rw [← shiftedArg_eq_sub]
  exact A.F₂.unit

lemma far (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hexp : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → OrbHasRange 1 Z → 0 ≤ b₁ → (∀ x y : Λ, x ≠ y → matOpNorm (block Z x y) ≤ b₁) →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ x y : Λ, matOpNorm (block Z⁻¹ x y) ≤ 2 * b₂ * Real.exp (-(c₀ * supDist x.1 y.1) / (1 + b₁ * b₂)))
    (x y : Λ₁) (h : J ^ 30 / 2 < supDist x.1 y.1) :
    ‖block (hatG H₁ H₂ S₂ s z g₂) x y‖ ≤ 2 * J ^ 10 * Real.exp (-(c₀ / 4 * J ^ 19)) :=
  far_block hc₀ hexp A.J1 _ (glueH_hermitian A.herm₁ A.herm₂) (glueH_block_far A.range₁ A.range₂)
    (glueH_block_norm A.Jpos.le A.norm₁ A.norm₂) _ A.glueD_im x y h

/-- `‖Ψ‖ ≤ C J⁸`. -/
lemma norm_diff (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) :
    ‖glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁))‖ ≤ 36 * J ^ 8 := by
  have hJ0 := A.Jpos
  have hD : ∀ x : Λ₁, ‖glueD Λ₁ z (shiftD S₂ s z g₂) x‖ ≤ 3 + J ^ 8 := by
    intro x
    unfold glueD
    split_ifs with h
    · exact A.F₂.normD _
    · exact A.hz.trans (le_add_of_nonneg_right (by positivity))
  have h1 : ‖glue H₁ H₂ z (shiftD S₂ s z g₂)‖ ≤ 27 * J + (3 + J ^ 8) :=
    (norm_sub_le _ _).trans (add_le_add (norm_glueH_le hJ0.le A.norm₁ A.norm₂ A.range₁ A.range₂)
      (QD.Lib.OrbSiteFacts.norm_orbDiag_le (by positivity) hD))
  have h2 : ‖H₁ - orbDiag (shiftD S₁ s z g₁)‖ ≤ 5 * J ^ 8 := by
    rw [← shiftedArg_eq_sub]
    exact A.F₁.normA
  have h3 : J ≤ J ^ 8 := le_self_pow₀ A.J1 (by norm_num)
  have h4 : (1 : ℝ) ≤ J ^ 8 := one_le_pow₀ A.J1
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith

/-- (6.38), both orders. -/
lemma resolvent_diff (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) :
    let Ψ := glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁))
    let G := shiftedResolvent H₁ S₁ s z g₁
    G - hatG H₁ H₂ S₂ s z g₂ = hatG H₁ H₂ S₂ s z g₂ * Ψ * G ∧
      G - hatG H₁ H₂ S₂ s z g₂ = G * Ψ * hatG H₁ H₂ S₂ s z g₂ := by
  intro Ψ G
  have hX := (Matrix.isUnit_iff_isUnit_det _).1 A.glue_unit.1
  have hA := (Matrix.isUnit_iff_isUnit_det _).1 A.unit₁
  have hG : G = (H₁ - orbDiag (shiftD S₁ s z g₁))⁻¹ := by
    change (shiftedArg H₁ S₁ s z g₁)⁻¹ = _
    rw [shiftedArg_eq_sub]
  rw [hG]
  unfold hatG Ψ
  constructor
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hX, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]

lemma hatG_row (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (p q : Λ₁ × Fin M) (hp : p.1.1 ∈ Λ₂) :
    hatG H₁ H₂ S₂ s z g₂ p q = extendByZero (shiftedResolvent H₂ S₂ s z g₂) p q := by
  unfold shiftedResolvent
  rw [shiftedArg_eq_sub]
  exact glue_inv_row hsub A.unit₂ A.glue_unit.1 p q hp

lemma hatG_col (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (p q : Λ₁ × Fin M) (hq : q.1.1 ∈ Λ₂) :
    hatG H₁ H₂ S₂ s z g₂ p q = extendByZero (shiftedResolvent H₂ S₂ s z g₂) p q := by
  unfold shiftedResolvent
  rw [shiftedArg_eq_sub]
  exact glue_inv_col hsub A.unit₂ A.glue_unit.1 p q hq

lemma hatG_emb (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x y : Λ₂) (a b : Fin M) :
    hatG H₁ H₂ S₂ s z g₂ (incl hsub x, a) (incl hsub y, b) = shiftedResolvent H₂ S₂ s z g₂ (x, a) (y, b) := by
  rw [A.hatG_row _ _ (show (incl hsub x, a).1.1 ∈ Λ₂ from x.2)]
  exact extendByZero_emb hsub _ (x, a) (y, b)

lemma blockSq_hatG (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x y : Λ₂) :
    blockSq (hatG H₁ H₂ S₂ s z g₂) (incl hsub x) (incl hsub y) = blockSq (shiftedResolvent H₂ S₂ s z g₂) x y := by
  unfold blockSq
  simp only [A.hatG_emb]

/-- The change of the trace at `x` is the normalized trace of `Ĝ Ψ G`. -/
lemma trace_diff (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x : Λ₂) :
    ‖g₂ x - g₁ (incl hsub x)‖ = ‖siteTrace (hatG H₁ H₂ S₂ s z g₂ *
      (glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁))) *
        shiftedResolvent H₁ S₁ s z g₁) (incl hsub x)‖ := by
  have h : g₂ x = siteTrace (hatG H₁ H₂ S₂ s z g₂) (incl hsub x) := by
    rw [A.trace₂ x]
    unfold siteTrace
    simp only [A.hatG_emb]
  rw [← A.resolvent_diff.1, QD.Lib.OrbSiteFacts.siteTrace_sub, norm_sub_rev, ← h, ← A.trace₁]

/-- `ψ_y`, the diagonal block of `Ψ` in a row of `𝒜`. -/
@[expose] noncomputable def psi (S₁ : Matrix Λ₁ Λ₁ ℝ) (S₂ : Matrix Λ₂ Λ₂ ℝ) (s : ℝ) (z : ℂ) (g₁ : Λ₁ → ℂ)
    (g₂ : Λ₂ → ℂ) : Λ₁ → ℂ :=
  fun y => shiftD S₁ s z g₁ y - glueD Λ₁ z (shiftD S₂ s z g₂) y

lemma diff_row (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (p q : Λ₁ × Fin M) (hp : p.1.1 ∈ 𝒜) :
    (glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁)) :
      Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q = if p = q then psi S₁ S₂ s z g₁ g₂ p.1 else 0 :=
  glue_diff_diag A.sub hsub A.herm₁ A.herm₂ (fun x hx y => ⟨fun h => ((A.rows x hx y).1 h).1,
    fun hy => ((A.rows x hx y).2 hy).1⟩) _ p q (Or.inl hp)

lemma diff_col (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (p q : Λ₁ × Fin M) (hq : q.1.1 ∈ 𝒜) :
    (glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁)) :
      Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q = if p = q then psi S₁ S₂ s z g₁ g₂ q.1 else 0 := by
  have h : (glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁)) :
      Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) p q = if p = q then psi S₁ S₂ s z g₁ g₂ p.1 else 0 :=
    glue_diff_diag A.sub hsub A.herm₁ A.herm₂ (fun x hx y => ⟨fun h => ((A.rows x hx y).1 h).1,
      fun hy => ((A.rows x hx y).2 hy).1⟩) _ p q (Or.inr hq)
  rw [h]
  split_ifs with e
  · rw [e]
  · rfl

/-- On the rows of `𝒜` the two walks have the same rows. -/
lemma sum_walk (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x : Λ₂) (hx : x.1 ∈ 𝒜) {R : Type*}
    [NonAssocSemiring R] (φ : ℝ →+* R) (f : Λ₁ → R) :
    ∑ y, φ (S₁ (incl hsub x) y) * f y = ∑ y, φ (S₂ x y) * f (incl hsub y) := by
  refine (Fintype.sum_of_injective (incl hsub) (incl_injective hsub) _ _ (fun y hy => ?_) (fun y => ?_)).symm
  · have h : y.1 ∉ Λ₂ := fun h => hy ⟨⟨y.1, h⟩, rfl⟩
    rw [((A.rows x hx y).1 h).2, map_zero, zero_mul]
  · rw [((A.rows x hx (incl hsub y)).2 y.2).2]
    rfl

lemma norm_psi_le (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x : Λ₂) (hx : x.1 ∈ 𝒜) :
    ‖psi S₁ S₂ s z g₁ g₂ (incl hsub x)‖ ≤ (J ^ 2)⁻¹ * ∑ y, S₂ x y * ‖g₁ (incl hsub y) - g₂ y‖ := by
  have hJ0 := A.Jpos
  have h : psi S₁ S₂ s z g₁ g₂ (incl hsub x) =
      (((J ^ 2)⁻¹ : ℝ) : ℂ) * ∑ y, (S₂ x y : ℂ) * (g₁ (incl hsub y) - g₂ y) := by
    have h1 : glueD Λ₁ z (shiftD S₂ s z g₂) (incl hsub x) = shiftD S₂ s z g₂ x := by
      rw [glueD, dite_eq_left (show (incl hsub x).1 ∈ Λ₂ from x.2)]
      rfl
    have h2 : (cplx S₁ *ᵥ g₁) (incl hsub x) = ∑ y, (S₂ x y : ℂ) * g₁ (incl hsub y) :=
      A.sum_walk x hx Complex.ofRealHom g₁
    have h3 : (cplx S₂ *ᵥ g₂) x = ∑ y, (S₂ x y : ℂ) * g₂ y := rfl
    simp only [psi, h1, shiftD, h2, h3, A.hs, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.nonneg₂ x y)]

/-- The sites of `Λ₂` within distance `J³⁰/2` of `x`. -/
@[expose] noncomputable def nearSet (J : ℝ) (x : Λ₂) : Finset Λ₂ :=
  Finset.univ.filter fun y => (supDist x.1 y.1 : ℝ) ≤ J ^ 30 / 2

lemma mem_nearSet {J : ℝ} {x y : Λ₂} : y ∈ nearSet J x ↔ (supDist x.1 y.1 : ℝ) ≤ J ^ 30 / 2 := by
  simp [nearSet]

lemma near_spec (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (x : Λ₂)
    (hx : ∀ y ∈ Λ₁, y ∉ 𝒜 → J ^ 30 / 2 < supDist x.1 y) :
    (∀ t ∈ nearSet J x, t.1 ∈ 𝒜) ∧
      ∀ y ∉ (nearSet J x).map ⟨incl hsub, incl_injective hsub⟩, J ^ 30 / 2 < supDist (incl hsub x).1 y.1 := by
  refine ⟨fun t ht => ?_, fun y hy => ?_⟩
  · by_contra h
    exact absurd (hx t.1 (hsub t.2) h) (not_lt.2 (mem_nearSet.1 ht))
  · by_contra h
    change ¬J ^ 30 / 2 < (supDist x.1 y.1 : ℝ) at h
    have h𝒜 : y.1 ∈ 𝒜 := by
      by_contra h'
      exact h (hx y.1 y.2 h')
    exact hy (Finset.mem_map.2 ⟨⟨y.1, A.sub h𝒜⟩, mem_nearSet.2 (not_lt.1 h), rfl⟩)

end Agree

end QD.M2Agreement
