module

public import QD.Proofs.RowsEvolution.NoiseBound
public import QD.Lib.WardIdentity
public import QD.Lib.MatImPart
public import QD.Lib.SiteTraceImBounds

/-!
# Norm bounds of the shifted resolvent from the Ward identity (§18.1, "`‖G‖ ≤ R²h²`")

With `Im G = G^* diag(D) G = G diag(D) G^*` and `D ≥ δ = (9/10) R⁻¹ h⁻²` (`QD.Lib.ward_matrix`, `QD.Lib.shiftedArg_ward`):
`δ ‖G v‖² ≤ ⟨v, Im G v⟩` and `δ ‖G^* v‖² ≤ ⟨v, Im G v⟩`, hence `‖G Pₓ‖, ‖Pₓ G‖ ≤ (‖G_{xx}‖/δ)^{1/2}` and `‖G‖ ≤ δ⁻¹`
(`ward_bounds`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An operator bound from a bound on squared norms. -/
lemma norm_le_of_nsq {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, nsq (A *ᵥ v) ≤ c ^ 2 * nsq v) : ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
  exact h v.ofLp

/-- `|⟨v, Z v⟩| ≤ ‖Z‖ ‖v‖²`. -/
lemma norm_dot_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) : ‖star v ⬝ᵥ (Z *ᵥ v)‖ ≤ ‖Z‖ * nsq v := by
  have h1 : ‖star v ⬝ᵥ (Z *ᵥ v)‖ ≤ √(nsq v) * √(nsq (Z *ᵥ v)) := by
    simp only [dotProduct, Pi.star_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 : √(nsq (Z *ᵥ v)) ≤ ‖Z‖ * √(nsq v) := by
    rw [← Real.sqrt_sq (norm_nonneg Z), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (nsq_mulVec_le Z v)
  calc ‖star v ⬝ᵥ (Z *ᵥ v)‖ ≤ √(nsq v) * (‖Z‖ * √(nsq v)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ = ‖Z‖ * nsq v := by rw [mul_left_comm, Real.mul_self_sqrt (nsq_nonneg v)]

/-- A sum restricted to one site. -/
lemma sum_site_ite (x : Λ) (F : Λ × Fin M → ℂ) :
    ∑ p : Λ × Fin M, (if p.1 = x then F p else 0) = ∑ a, F (x, a) := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => ?_).trans ?_
  · exact Finset.sum_eq_zero fun a _ => by simp [hy]
  · simp

/-- The quadratic form of `Z` on vectors at the site `x` is that of the block `Z_{xx}`. -/
lemma norm_dot_site_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (v : Λ × Fin M → ℂ) :
    ‖star (siteProj M x *ᵥ v) ⬝ᵥ (Z *ᵥ (siteProj M x *ᵥ v))‖ ≤ ‖block Z x x‖ * nsq (siteProj M x *ᵥ v) := by
  set w : Fin M → ℂ := fun a => v (x, a)
  have hP : siteProj M x *ᵥ v = fun p => if p.1 = x then v p else 0 := by
    funext p
    by_cases hp : p.1 = x <;> simp [siteProj, Matrix.mulVec_diagonal, hp]
  have e1 : star (siteProj M x *ᵥ v) ⬝ᵥ (Z *ᵥ (siteProj M x *ᵥ v)) = star w ⬝ᵥ (block Z x x *ᵥ w) := by
    rw [hP]
    have hin : ∀ p : Λ × Fin M, (Z *ᵥ fun q => if q.1 = x then v q else 0) p = ∑ b, Z p (x, b) * v (x, b) := by
      intro p
      simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero]
      exact sum_site_ite x _
    simp only [dotProduct, hin, Pi.star_apply]
    have hs : ∀ p : Λ × Fin M, star (if p.1 = x then v p else 0) * ∑ b, Z p (x, b) * v (x, b) =
        if p.1 = x then star (v p) * ∑ b, Z p (x, b) * v (x, b) else 0 := by
      intro p
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun p _ => hs p, sum_site_ite]
    rfl
  have e2 : nsq (siteProj M x *ᵥ v) = ∑ a, ‖w a‖ ^ 2 := siteSq_siteProj v x
  rw [e1, e2]
  have h1 : ‖star w ⬝ᵥ (block Z x x *ᵥ w)‖ ≤ √(∑ a, ‖w a‖ ^ 2) * √(∑ a, ‖(block Z x x *ᵥ w) a‖ ^ 2) := by
    simp only [dotProduct, Pi.star_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 : √(∑ a, ‖(block Z x x *ᵥ w) a‖ ^ 2) ≤ ‖block Z x x‖ * √(∑ a, ‖w a‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (block Z x x)), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le _ w)
  calc _ ≤ √(∑ a, ‖w a‖ ^ 2) * (‖block Z x x‖ * √(∑ a, ‖w a‖ ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_left_comm, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The lower bound of a site diagonal form. -/
lemma le_re_dot_orbDiag (d : Λ → ℝ) {δ : ℝ} (hd : ∀ x, δ ≤ d x) (u : Λ × Fin M → ℂ) :
    δ * nsq u ≤ (star u ⬝ᵥ (orbDiag (fun x => ((d x : ℝ) : ℂ)) *ᵥ u)).re := by
  simp only [orbDiag, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have e : star (u p) * (((d p.1 : ℝ) : ℂ) * u p) = ((d p.1 * ‖u p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul', Complex.star_def]
    ring
  rw [e, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hd p.1) (sq_nonneg _)

lemma siteProj_conjTranspose (x : Λ) : (siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x := by
  simp [siteProj, Matrix.diagonal_conjTranspose]

/-- **The Ward bounds**: if `Im G = G^* diag(D) G = G diag(D) G^*` with `D ≥ δ > 0`, and `‖G_{xx}‖ ≤ c` at every site, then
`‖G Pₓ‖, ‖Pₓ G‖ ≤ √(c/δ)` and `‖G‖ ≤ δ⁻¹`. -/
lemma ward_bounds (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℝ) {δ c : ℝ} (hδ : 0 < δ) (hd : ∀ x, δ ≤ d x)
    (h₁ : matImPart G = Gᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * G)
    (h₂ : matImPart G = G * orbDiag (fun x => ((d x : ℝ) : ℂ)) * Gᴴ) (hc : ∀ x, ‖block G x x‖ ≤ c) :
    (∀ x, ‖G * siteProj M x‖ ≤ √(c / δ) ∧ ‖siteProj M x * G‖ ≤ √(c / δ)) ∧ ‖G‖ ≤ δ⁻¹ := by
  -- the two quadratic forms
  have q₁ : ∀ v, δ * nsq (G *ᵥ v) ≤ (star v ⬝ᵥ (matImPart G *ᵥ v)).re := by
    intro v
    rw [h₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← star_conjTranspose_dot,
      Matrix.conjTranspose_conjTranspose]
    exact le_re_dot_orbDiag d hd _
  have q₂ : ∀ v, δ * nsq (Gᴴ *ᵥ v) ≤ (star v ⬝ᵥ (matImPart G *ᵥ v)).re := by
    intro v
    rw [h₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← star_conjTranspose_dot]
    exact le_re_dot_orbDiag d hd _
  have hc0 : ∀ x, 0 ≤ c := fun x => (norm_nonneg _).trans (hc x)
  -- the site bound for `A ∈ {G, Gᴴ}`
  have site : ∀ (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ v, δ * nsq (A *ᵥ v) ≤ (star v ⬝ᵥ (matImPart G *ᵥ v)).re) → ∀ x, ‖A * siteProj M x‖ ≤ √(c / δ) := by
    intro A hA x
    refine norm_le_of_nsq (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt (div_nonneg (hc0 x) hδ.le), ← Matrix.mulVec_mulVec]
    have h1 := hA (siteProj M x *ᵥ v)
    have h2 := (Complex.re_le_norm _).trans (norm_dot_site_le (matImPart G) x v)
    rw [QD.Lib.SiteTraceImBounds.block_matImPart] at h2
    have h3 : ‖matImPart (block G x x)‖ ≤ c := (QD.Lib.MatImPart.norm_matImPart_le _).trans (hc x)
    have h4 : nsq (siteProj M x *ᵥ v) ≤ nsq v := by
      rw [siteSq_siteProj, ← sum_siteSq]
      exact Finset.single_le_sum (f := fun z => siteSq v z) (fun z _ => siteSq_nonneg v z) (Finset.mem_univ x)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    calc δ * nsq (A *ᵥ (siteProj M x *ᵥ v)) ≤ ‖matImPart (block G x x)‖ * nsq (siteProj M x *ᵥ v) := h1.trans h2
      _ ≤ c * nsq v := mul_le_mul h3 h4 (nsq_nonneg _) (hc0 x)
  refine ⟨fun x => ⟨site G q₁ x, ?_⟩, ?_⟩
  · rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, siteProj_conjTranspose]
    exact site Gᴴ q₂ x
  · -- `δ ‖G v‖² ≤ ‖Im G‖ ‖v‖² ≤ ‖G‖ ‖v‖²`
    have hb : ‖G‖ ≤ √(‖G‖ / δ) := by
      refine norm_le_of_nsq (Real.sqrt_nonneg _) fun v => ?_
      rw [Real.sq_sqrt (div_nonneg (norm_nonneg _) hδ.le), div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
      refine (q₁ v).trans ((Complex.re_le_norm _).trans ((norm_dot_le _ v).trans ?_))
      exact mul_le_mul_of_nonneg_right (QD.Lib.MatImPart.norm_matImPart_le G) (nsq_nonneg v)
    have hsq := pow_le_pow_left₀ (norm_nonneg G) hb 2
    rw [Real.sq_sqrt (div_nonneg (norm_nonneg _) hδ.le), le_div_iff₀ hδ] at hsq
    rcases (norm_nonneg G).eq_or_lt with h0 | h0
    · rw [← h0]
      exact (inv_pos.2 hδ).le
    · rw [← one_div, le_div_iff₀ hδ]
      nlinarith

end QD.RowsEvolution
