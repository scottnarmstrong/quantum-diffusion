module

public import QD.Lib.M9FullCore.Series
public import QD.Lib.M9FullCore.Coupling
public import QD.Defs.M2.Localization
public import QD.Lib.Resolvent
public import QD.Lib.NoiseCore
public import QD.Lib.BlockNorm

/-!
# Lemma 14.20: entries of the cube and of a subcube that agree

The conclusion (6.36) of Lemma 6.17 bounds the row of the site `x` of
`G_Λ - G_{Λₓ}` (extended by zero), hence the entries in that row of the two-resolvent matrices; the rows of the walk matrices agree
exactly on a ball inside the subcube, hence the entries of the walk kernels `(λ - sS)⁻¹` agree there up to the remainder of
their series.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Blocks and rows -/

lemma block_siteProj_mul (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    block (siteProj M x * A) x y = block A x y := by
  funext a b
  simp [block, siteProj, Matrix.diagonal_mul]

lemma norm_block_le_siteProj_mul (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    ‖block A x y‖ ≤ ‖siteProj M x * A‖ := by
  rw [← block_siteProj_mul A x y]
  exact QD.Lib.norm_block_le _ x y

lemma block_conjTranspose (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    block Aᴴ x y = (block A y x)ᴴ := by
  funext a b
  simp [block, Matrix.conjTranspose_apply]

lemma norm_block_conjTranspose (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    ‖block Aᴴ x y‖ = ‖block A y x‖ := by
  rw [block_conjTranspose, Matrix.l2_opNorm_conjTranspose]

lemma sqrt_blockSq_le (hM : 1 ≤ M) (A : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    √(QD.Lib.Resolvent.blockSq A x y) ≤ ‖block A x y‖ := by
  rw [Real.sqrt_le_left (norm_nonneg _)]
  exact QD.Lib.NoiseCore.blockSq_le_sq A x y hM (le_of_eq rfl)

lemma norm_twoRes_entry_le (hM : 1 ≤ M) (A B : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    ‖twoRes A B x y‖ ≤ ‖block A x y‖ * ‖block B y x‖ :=
  (QD.Lib.Resolvent.norm_twoRes_le A B x y).trans
    (mul_le_mul (sqrt_blockSq_le hM A x y) (sqrt_blockSq_le hM B y x) (Real.sqrt_nonneg _) (norm_nonneg _))

/-- A two-resolvent entry `𝒳(A, Aᴴ)_{xy}` minus `𝒳(B, Bᴴ)_{xy}`, through the block of `A - B`. -/
lemma norm_twoRes_conj_sub_le (hM : 1 ≤ M) (A B : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (x y : Λ₁) :
    ‖twoRes A Aᴴ x y - twoRes B Bᴴ x y‖ ≤ ‖block (A - B) x y‖ * (‖block A x y‖ + ‖block B x y‖) := by
  have e : twoRes A Aᴴ x y - twoRes B Bᴴ x y = twoRes (A - B) Aᴴ x y + twoRes B (A - B)ᴴ x y := by
    simp only [twoRes, Matrix.sub_apply, Matrix.conjTranspose_apply, star_sub]
    rw [← mul_sub, ← mul_add]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_twoRes_entry_le hM (A - B) Aᴴ x y
  have h2 := norm_twoRes_entry_le hM B (A - B)ᴴ x y
  rw [norm_block_conjTranspose] at h1 h2
  nlinarith [norm_nonneg (block (A - B) x y), norm_nonneg (block A x y), norm_nonneg (block B x y)]

/-! ### Extension by zero of an orbital matrix -/

lemma block_extendByZero (A : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ₁) :
    block (extendByZero (Λ₁ := Λ₁) A) y w =
      if h : y.1 ∈ Λ₂ ∧ w.1 ∈ Λ₂ then block A ⟨y.1, h.1⟩ ⟨w.1, h.2⟩ else 0 := by
  funext a b
  by_cases h : y.1 ∈ Λ₂ ∧ w.1 ∈ Λ₂
  · simp [block, extendByZero, h]
  · simp [block, extendByZero, h]

lemma conjTranspose_extendByZero (A : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) :
    (extendByZero (Λ₁ := Λ₁) A)ᴴ = extendByZero Aᴴ := by
  ext p q
  simp only [extendByZero, Matrix.conjTranspose_apply]
  by_cases h1 : p.1.1 ∈ Λ₂ <;> by_cases h2 : q.1.1 ∈ Λ₂ <;> simp [h1, h2]

lemma twoRes_extendByZero (h : Λ₂ ⊆ Λ₁) (A B : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) :
    twoRes (extendByZero (Λ₁ := Λ₁) A) (extendByZero B) = ext h (twoRes A B) := by
  ext y w
  rw [ext_apply]
  by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [twoRes, extendByZero, hy, hw]

/-- **The two-resolvent entries in an agreeing row.** -/
lemma norm_twoRes_row_le (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ₁) (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ₁) {η : ℝ}
    (hrow : ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η) :
    ‖twoRes G₁ G₁ᴴ y w - ext h (twoRes G₂ G₂ᴴ) y w‖ ≤ η * (2 * ‖G₁‖ + η) := by
  rw [← twoRes_extendByZero h, ← conjTranspose_extendByZero]
  refine (norm_twoRes_conj_sub_le hM _ _ y w).trans ?_
  have hb : ‖block (G₁ - extendByZero G₂) y w‖ ≤ η := (norm_block_le_siteProj_mul _ y w).trans hrow
  have h1 : ‖block G₁ y w‖ ≤ ‖G₁‖ := QD.Lib.norm_block_le _ y w
  have h2 : ‖block (extendByZero (Λ₁ := Λ₁) G₂) y w‖ ≤ ‖G₁‖ + η := by
    have : block (extendByZero (Λ₁ := Λ₁) G₂) y w = block G₁ y w - block (G₁ - extendByZero G₂) y w := by
      funext a b
      simp [block]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add h1 hb)
  have hη : 0 ≤ η := (norm_nonneg _).trans hb
  calc ‖block (G₁ - extendByZero G₂) y w‖ * (‖block G₁ y w‖ + ‖block (extendByZero (Λ₁ := Λ₁) G₂) y w‖)
      ≤ η * (‖G₁‖ + (‖G₁‖ + η)) :=
        mul_le_mul hb (add_le_add h1 h2) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hη
    _ = η * (2 * ‖G₁‖ + η) := by ring

/-! ### The walk on a ball inside the subcube -/

/-- The rows of the walk matrices agree on a ball whose `1`-neighbourhood in `Λ₁` lies in `Λ₂`. -/
lemma cut_cplx_walk_sub (h : Λ₂ ⊆ Λ₁) (c : Cond) (x : Fin 3 → ℤ) {ρ₀ : ℝ}
    (hin : ∀ y ∈ Λ₁, (supDist y x : ℝ) ≤ ρ₀ + 1 → y ∈ Λ₂) :
    cut (ball x ρ₀) * (cplx (walkMatrix c Λ₁) - ext h (cplx (walkMatrix c Λ₂))) = 0 := by
  ext y w
  rw [cut, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hy : y.1 ∈ ball x ρ₀
  · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, Matrix.sub_apply, ext_apply]
    have hy2 : y.1 ∈ Λ₂ := hin y.1 y.2 (by have := mem_ball.1 hy; linarith)
    have hnear : ∀ v ∈ Λ₁, supDist y.1 v ≤ 1 → v ∈ Λ₂ := by
      intro v hv hyv
      refine hin v hv ?_
      have h1 := QD.Lib.Walk.supDist_triangle v y.1 x
      have h2 : (supDist v y.1 : ℝ) ≤ 1 := by
        rw [QD.Lib.SupDist.supDist_comm]
        exact_mod_cast hyv
      have h3 : (supDist v x : ℝ) ≤ supDist v y.1 + supDist y.1 x := by exact_mod_cast h1
      have := mem_ball.1 hy
      linarith
    have hrow := walkMatrix_row h c ⟨y.1, hy2⟩ hnear w
    rw [dite_eq_left hy2]
    by_cases hw : w.1 ∈ Λ₂
    · rw [dite_eq_left hw]
      simp only [cplx, Matrix.map_apply]
      have k1 : walkMatrix c Λ₁ y w = walkMatrix c Λ₁ (embS h ⟨y.1, hy2⟩) w := rfl
      rw [k1, hrow.2 hw, sub_self]
    · rw [dite_eq_right hw]
      simp only [cplx, Matrix.map_apply]
      have k1 : walkMatrix c Λ₁ y w = walkMatrix c Λ₁ (embS h ⟨y.1, hy2⟩) w := rfl
      rw [k1, hrow.1 hw]
      simp
  · rw [Set.indicator_of_notMem hy, zero_mul]

lemma norm_cplx_walk_le (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (Λ : Finset (Fin 3 → ℤ)) : ‖cplx (walkMatrix c Λ)‖ ≤ 1 := by
  obtain ⟨-, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  exact h

lemma rng_cplx_walk (c : Cond) (Λ : Finset (Fin 3 → ℤ)) :
    Rng id 1 (cplx (walkMatrix c Λ)) := by
  intro y w hyw
  by_cases hyw' : y = w
  · subst hyw'
    simp [QD.Lib.Walk.supDist_self]
  · have hne : walkMatrix c Λ y w ≠ 0 := fun h1 =>
      hyw (by simp only [cplx, Matrix.map_apply, h1, Complex.ofReal_zero])
    rw [walkMatrix_apply_ne c hyw'] at hne
    have := supDist_le_one_of_bond_ne_zero hne
    simp only [id]
    exact_mod_cast this

/-- **The walk kernels agree on a ball inside the subcube** up to the remainder of their series. -/
lemma norm_walkKernel_entry_sub_le (h : Λ₂ ⊆ Λ₁) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Fin 3 → ℤ) {ρ₀ ρ : ℝ}
    (hin : ∀ y ∈ Λ₁, (supDist y x : ℝ) ≤ ρ₀ + 1 → y ∈ Λ₂) {s : ℝ} {m₁ m₂ : ℂ} (hs : ‖(s : ℂ)‖ < ‖walkLambda m₁ m₂‖)
    (L : ℕ) (hρ : ρ + L ≤ ρ₀) (y w : Λ₁) (hy : y.1 ∈ ball x ρ) :
    ‖walkKernel (walkMatrix c Λ₁) s m₁ m₂ y w - ext h (walkKernel (walkMatrix c Λ₂) s m₁ m₂) y w‖ ≤
      2 * ((‖(s : ℂ)‖ / ‖walkLambda m₁ m₂‖) ^ L / (‖walkLambda m₁ m₂‖ - ‖(s : ℂ)‖)) := by
  have hrow := cut_cplx_walk_sub h c x hin
  have hone : ∀ y : Λ₁, y.1 ∈ ball x ρ₀ → y.1 ∈ Λ₂ := fun y hy =>
    hin y.1 y.2 (by have := mem_ball.1 hy; linarith)
  have hmain := norm_cut_res_sub_le h (norm_cplx_walk_le c hc hdeg Λ₁) (norm_cplx_walk_le c hc hdeg Λ₂)
    (rng_cplx_walk c Λ₂) x hrow hone hs L hρ
  refine le_trans (le_of_eq ?_) ((QD.Lib.Walk.norm_entry_le_norm _ y w).trans hmain)
  rw [cut, Matrix.diagonal_mul, Set.indicator_of_mem hy, Pi.one_apply, one_mul, Matrix.sub_apply]
  rfl

end QD.Lib.M9FullCore
