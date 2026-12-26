module

public import QD.Proofs.RowsEvolution.NoiseVec

/-!
# The bound on the martingale coefficient of the row (Step 3 of Lemma 18.5)

`rowNoise_pair_eq`: the noise coefficient against `u` is `-⟨G₂^*ψ₂, V'_ι u₃⟩ - ⟨(G₂ diag(u) G₁)^*ψ₂, V'_ι G₁ψ₁⟩` with
`u₃ = G₂ diag(u) G₁ ψ₁`. `sum_norm_rowNoise_pair_sq_le`: by the rank-one estimate (18.5), the site bounds of `u₃` and its
Euclidean norm (`NoiseVec`), `∑_ι |Y^m_ι u|² ≤ 4 K_n B² (g√θ + aB/√θ)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site norm used by the rank-one estimate (18.5). -/
noncomputable def siteN (v : Λ × Fin M → ℂ) (x : Λ) : ℝ :=
  √(∑ a : Fin M, ‖v (x, a)‖ ^ 2)

lemma star_conjTranspose_dot (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ w : Λ × Fin M → ℂ) :
    star (Aᴴ *ᵥ ψ) ⬝ᵥ w = star ψ ⬝ᵥ (A *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

/-- **The noise coefficient against a site function** (Step 3). -/
lemma rowNoise_pair_eq (S : Matrix Λ Λ ℝ) (s : ℝ) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ)
    (ι : CubeDirection Λ M) (u : Λ → ℂ) :
    ∑ x, rowNoise S s G₂ G₁ ψ₂ ψ₁ ι x * u x =
      -(star (G₂ᴴ *ᵥ ψ₂) ⬝ᵥ (modDir S s G₂ ι *ᵥ (G₂ *ᵥ (orbDiag u *ᵥ (G₁ *ᵥ ψ₁))))) -
        star ((G₂ * orbDiag u * G₁)ᴴ *ᵥ ψ₂) ⬝ᵥ (modDir S s G₁ ι *ᵥ (G₁ *ᵥ ψ₁)) := by
  have e1 : ∑ x, rowNoise S s G₂ G₁ ψ₂ ψ₁ ι x * u x =
      star ψ₂ ⬝ᵥ ((resolventNoise S s G₂ ι * orbDiag u * G₁ + G₂ * orbDiag u * resolventNoise S s G₁ ι) *ᵥ ψ₁) := by
    rw [orbDiag_eq_sum, Matrix.mul_sum, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, rowNoise]
    ring
  rw [e1, Matrix.add_mulVec, dotProduct_add, star_conjTranspose_dot, star_conjTranspose_dot]
  simp only [resolventNoise, modDir, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ring

/-- The data of one resolvent used in Step 3. -/
structure StepThreeData (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a g B Kn : ℝ) : Prop where
  site : ∀ x, ‖G * siteProj M x‖ ≤ a ∧ ‖siteProj M x * G‖ ≤ a
  norm : ‖G‖ ≤ g
  fourth : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
    √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ B
  rank : ∀ u u' : Λ × Fin M → ℂ, ∀ K K' : ℝ, (∀ x, siteN u' x ≤ K) → (∀ x, siteN u x ≤ K') →
    ∑ ι, ‖star u' ⬝ᵥ (modDir S s G ι *ᵥ u)‖ ^ 2 ≤ Kn * √(∑ x, siteN u x ^ 4) * K * vnorm u' ∧
    ∑ ι, ‖star u' ⬝ᵥ (modDir S s G ι *ᵥ u)‖ ^ 2 ≤ Kn * √(∑ x, siteN u' x ^ 4) * K' * vnorm u
  Kn_nonneg : 0 ≤ Kn

lemma siteN_sq (v : Λ × Fin M → ℂ) (x : Λ) : siteN v x ^ 2 = siteSq v x :=
  Real.sq_sqrt (siteSq_nonneg v x)

lemma sum_siteN_four (v : Λ × Fin M → ℂ) : ∑ x, siteN v x ^ 4 = ∑ x, siteSq v x ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, siteN_sq]

lemma fourth_of {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B : ℝ}
    (h : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ B) :
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight G x₀ ψ x ^ 2) ≤ B) ∧
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight Gᴴ x₀ ψ x ^ 2) ≤ B) :=
  ⟨h G (by simp), h Gᴴ (by simp)⟩

/-- A column through a unit vector at one site has `‖p‖₂ ≤ B`. -/
lemma sqrt_sum_siteSq_sq_le {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B : ℝ}
    (hB : ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight A x₀ ψ x ^ 2) ≤ B) (hB0 : 0 ≤ B)
    {x₀ : Λ} {ψ : Λ × Fin M → ℂ} (hψ : ∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ a = 0) (h1 : nsq ψ = 1) :
    √(∑ z, siteSq (A *ᵥ ψ) z ^ 2) ≤ B := by
  have := sum_siteSq_sq_le A hB hψ
  rw [h1, one_pow, mul_one] at this
  rw [Real.sqrt_le_left hB0]
  exact this

/-- A site norm is at most the square root of the fourth-power norm. -/
lemma siteN_le_of (v : Λ × Fin M → ℂ) {B : ℝ} (h : √(∑ z, siteSq v z ^ 2) ≤ B) (x : Λ) : siteN v x ≤ √B := by
  have h1 : siteSq v x ≤ √(∑ z, siteSq v z ^ 2) := (le_abs_self _).trans (Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun z => siteSq v z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)))
  exact Real.sqrt_le_sqrt (h1.trans h)

/-- **The noise bound** (Step 3): `∑_ι |Y^m_ι u|² ≤ 4 K_n B² (g√θ + aB/√θ)`. -/
theorem sum_norm_rowNoise_pair_sq_le {S : Matrix Λ Λ ℝ} {s : ℝ} {G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {a g B Kn θ : ℝ} (hθ : 0 < θ) (hD₂ : StepThreeData S s G₂ a g B Kn) (hD₁ : StepThreeData S s G₁ a g B Kn)
    {x₀ y : Λ} {ψ₂ ψ₁ : Λ × Fin M → ℂ}
    (hψ₂ : ∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) (hψ₁ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0)
    (h₁ : nsq ψ₁ = 1) (h₂ : nsq ψ₂ = 1) {u : Λ → ℂ} (hu : ∑ x, ‖u x‖ ^ 2 = 1) :
    ∑ ι, ‖∑ x, rowNoise S s G₂ G₁ ψ₂ ψ₁ ι x * u x‖ ^ 2 ≤ 4 * (Kn * B * B * (g * √θ + a * B / √θ)) := by
  obtain ⟨f₁, f₁h⟩ := fourth_of hD₁.fourth
  obtain ⟨f₂, f₂h⟩ := fourth_of hD₂.fourth
  have hB0 : 0 ≤ B := by
    rcases isEmpty_or_nonempty (Fin M) with hM | ⟨⟨b⟩⟩
    · have : nsq ψ₁ = 0 := by simp [nsq, Finset.univ_eq_empty]
      linarith
    · exact (Real.sqrt_nonneg _).trans (f₁ y _ (QD.Lib.isUnitVec_single b))
  have hKn := hD₁.Kn_nonneg
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hD₁.norm
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hD₁.site y).1
  set N := g * √θ + a * B / √θ
  have hN0 : 0 ≤ N := by positivity
  -- the first insertion
  set u₃ := G₂ *ᵥ (orbDiag u *ᵥ (G₁ *ᵥ ψ₁))
  have hs₃ : ∀ x, siteN u₃ x ≤ B := fun x =>
    siteSq_le G₂ G₁ f₂h f₁ hψ₁ h₁ hu x
  have hn₃ : vnorm u₃ ≤ N := by
    refine (vnorm_le G₂ hθ (fun z => (hD₂.site z).1) _ hu).trans ?_
    have hp := sqrt_sum_siteSq_sq_le f₁ hB0 hψ₁ h₁
    change _ ≤ g * √θ + a * B / √θ
    gcongr
    exact hD₂.norm
  have hp₂ := sqrt_sum_siteSq_sq_le f₂h hB0 hψ₂ h₂
  have hT₁ := (hD₂.rank u₃ (G₂ᴴ *ᵥ ψ₂) (√B) B (siteN_le_of _ hp₂) hs₃).2
  rw [sum_siteN_four] at hT₁
  have hT₁' : ∑ ι, ‖star (G₂ᴴ *ᵥ ψ₂) ⬝ᵥ (modDir S s G₂ ι *ᵥ u₃)‖ ^ 2 ≤ Kn * B * B * N := by
    refine hT₁.trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_left hp₂ hKn) le_rfl hB0 (mul_nonneg hKn hB0)
    exact mul_le_mul this hn₃ (vnorm_eq _ ▸ norm_nonneg _) (mul_nonneg (mul_nonneg hKn hB0) hB0)
  -- the second insertion
  set u₄ := (G₂ * orbDiag u * G₁)ᴴ *ᵥ ψ₂
  have hu₄ : u₄ = G₁ᴴ *ᵥ (orbDiag (fun x => star (u x)) *ᵥ (G₂ᴴ *ᵥ ψ₂)) := by
    simp only [u₄, Matrix.conjTranspose_mul, orbDiag_conjTranspose, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hu' : ∑ x, ‖star (u x)‖ ^ 2 = 1 := by simpa only [norm_star] using hu
  have hs₄ : ∀ x, siteN u₄ x ≤ B := fun x => by
    rw [hu₄]
    refine siteSq_le G₁ᴴ G₂ᴴ ?_ f₂h hψ₂ h₂ hu' x
    simpa only [Matrix.conjTranspose_conjTranspose] using f₁
  have hn₄ : vnorm u₄ ≤ N := by
    rw [hu₄]
    refine (vnorm_le G₁ᴴ (a := a) hθ (fun z => ?_) _ hu').trans ?_
    · rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show (siteProj M z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M z from by
          simp [siteProj, Matrix.diagonal_conjTranspose]]
      exact (hD₁.site z).2
    · have hp := sqrt_sum_siteSq_sq_le f₂h hB0 hψ₂ h₂
      rw [Matrix.l2_opNorm_conjTranspose]
      change _ ≤ g * √θ + a * B / √θ
      gcongr
      exact hD₁.norm
  have hp₁ := sqrt_sum_siteSq_sq_le f₁ hB0 hψ₁ h₁
  have hT₂ := (hD₁.rank (G₁ *ᵥ ψ₁) u₄ B (√B) hs₄ (siteN_le_of _ hp₁)).1
  rw [sum_siteN_four] at hT₂
  have hT₂' : ∑ ι, ‖star u₄ ⬝ᵥ (modDir S s G₁ ι *ᵥ (G₁ *ᵥ ψ₁))‖ ^ 2 ≤ Kn * B * B * N := by
    refine hT₂.trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_left hp₁ hKn) le_rfl hB0 (mul_nonneg hKn hB0)
    exact mul_le_mul this hn₄ (vnorm_eq _ ▸ norm_nonneg _) (mul_nonneg (mul_nonneg hKn hB0) hB0)
  -- `|a + b|² ≤ 2|a|² + 2|b|²`
  have hpt : ∀ ι, ‖∑ x, rowNoise S s G₂ G₁ ψ₂ ψ₁ ι x * u x‖ ^ 2 ≤
      2 * ‖star (G₂ᴴ *ᵥ ψ₂) ⬝ᵥ (modDir S s G₂ ι *ᵥ u₃)‖ ^ 2 +
        2 * ‖star u₄ ⬝ᵥ (modDir S s G₁ ι *ᵥ (G₁ *ᵥ ψ₁))‖ ^ 2 := by
    intro ι
    rw [rowNoise_pair_eq]
    set A := star (G₂ᴴ *ᵥ ψ₂) ⬝ᵥ (modDir S s G₂ ι *ᵥ u₃)
    set C := star u₄ ⬝ᵥ (modDir S s G₁ ι *ᵥ (G₁ *ᵥ ψ₁))
    have h1 : ‖-A - C‖ ≤ ‖A‖ + ‖C‖ := (norm_sub_le _ _).trans (by rw [norm_neg])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖A‖ - ‖C‖)]
  refine (Finset.sum_le_sum fun ι _ => hpt ι).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end QD.RowsEvolution
