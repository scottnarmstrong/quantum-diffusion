module

public import QD.Proofs.RowsEvolution.Coeff

/-!
# The bound on the drift of the row (Step 2 of Lemma 18.5)

`sum_norm_rowDrift_le_of`: for two resolvents with the site bounds `‖G Pₓ‖, ‖Pₓ G‖ ≤ a`, `‖G‖ ≤ g`, the operator bound of the
modified directions (first line of (6.18), both orders) with constant `K_b`, the rank-one estimate with constant `K_r`, the
fourth-power bound `B`, the invertibility of `1 - τX⁺⁺S` and the site bounds `‖Pₓ 𝒲‖, ‖𝒲 Pₓ‖ ≤ w` of the drift (8.12), and
Euclidean unit inputs at one site each,
`‖Y^d‖₁ ≤ 2wa + 2gτ√K_r B a · √K_b a² + g²τ²K_r B² a²`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A vector at one site is fixed by the projection there. -/
lemma siteProj_mulVec_of_support {x₀ : Λ} {ψ : Λ × Fin M → ℂ} (hψ : ∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ a = 0) :
    siteProj M x₀ *ᵥ ψ = ψ := by
  funext p
  simp only [siteProj, Matrix.mulVec_diagonal]
  by_cases hp : p.1 = x₀
  · simp [hp]
  · simp [hp, hψ p hp]

/-- `‖A ψ‖² ≤ ‖A P_{x₀}‖²` for a unit vector at `x₀`. -/
lemma nsq_mulVec_site_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x₀ : Λ} {ψ : Λ × Fin M → ℂ}
    (hψ : ∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ a = 0) (h1 : ∑ a, ‖ψ a‖ ^ 2 = 1) :
    nsq (A *ᵥ ψ) ≤ ‖A * siteProj M x₀‖ ^ 2 := by
  have := nsq_mulVec_le (A * siteProj M x₀) ψ
  rwa [← Matrix.mulVec_mulVec, siteProj_mulVec_of_support hψ, show nsq ψ = 1 from h1, mul_one] at this

lemma smul_orbDiag (c : ℂ) (v : Λ → ℂ) :
    c • (orbDiag v : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbDiag (fun x => c * v x) := by
  ext p q
  simp only [orbDiag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The data of one resolvent used in Step 2. -/
structure StepTwoData (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a g B Kb Kr w : ℝ) : Prop where
  site : ∀ x, ‖G * siteProj M x‖ ≤ a ∧ ‖siteProj M x * G‖ ≤ a
  norm : ‖G‖ ≤ g
  psd₁ : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
    (((Kb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, modDir S s G ι * Z * (modDir S s G ι)ᴴ).PosSemidef
  psd₂ : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
    (((Kb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, (modDir S s G ι)ᴴ * Z * modDir S s G ι).PosSemidef
  rank : ∀ u v : Λ × Fin M → ℂ, ∑ ι, ‖(Matrix.vecMulVec u v * modDir S s G ι).trace‖ ^ 2 ≤
    Kr * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u v) y x) ^ 2
  fourth : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
    √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ B
  unit : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))
  drift : ∀ x, ‖siteProj M x * resolventDrift S s G‖ ≤ w ∧ ‖resolventDrift S s G * siteProj M x‖ ≤ w
  Kb_nonneg : 0 ≤ Kb
  Kr_nonneg : 0 ≤ Kr

section Walk

variable {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
include hcf hdeg

lemma walk_props : (∀ x y, 0 ≤ walkMatrix cf Λ x y) ∧ (∀ x, ∑ y, walkMatrix cf Λ x y = 1) ∧
    (∀ x y, walkMatrix cf Λ x y = walkMatrix cf Λ y x) :=
  ⟨QD.Lib.Walk.walkMatrix_nonneg hcf hdeg, QD.Lib.Walk.walkMatrix_row_sum, QD.Lib.Walk.walkMatrix_symm⟩

/-- The shift squares at one site: `∑_ι |τ (S f_ι)_x|² ≤ τ² K_r B²`. -/
lemma sum_norm_shift_sq_le {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a g B Kb Kr w : ℝ} (hM : 1 ≤ M)
    (hD : StepTwoData (walkMatrix cf Λ) s G a g B Kb Kr w) (x : Λ) :
    ∑ ι : CubeDirection Λ M,
        ‖((1 - s : ℝ) : ℂ) * (cplx (walkMatrix cf Λ) *ᵥ traceCoeff (walkMatrix cf Λ) s G (direction (walkMatrix cf Λ) ι)) x‖ ^ 2 ≤
      (1 - s) ^ 2 * (Kr * B ^ 2) := by
  obtain ⟨hS, hrow, hsym⟩ := walk_props (Λ := Λ) hcf hdeg
  have hf := fun y => sum_norm_traceCoeff_sq_le hS hrow hsym hM hD.unit (fun ι => direction (walkMatrix cf Λ) ι)
    hD.Kr_nonneg hD.rank hD.fourth y
  have hw := sum_norm_walk_sq_le hS hrow _ hf x
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

/-- The shift terms: `∑_ι ‖G T_ι G ψ‖² ≤ g² τ² K_r B² ‖G ψ‖²`, and the same for the adjoint. -/
lemma sum_nsq_shift_le {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a g B Kb Kr w : ℝ} (hM : 1 ≤ M)
    (hD : StepTwoData (walkMatrix cf Λ) s G a g B Kb Kr w) (ψ : Λ × Fin M → ℂ) :
    ∑ ι, nsq ((G * shiftDir (walkMatrix cf Λ) s G ι * G) *ᵥ ψ) ≤ g ^ 2 * ((1 - s) ^ 2 * (Kr * B ^ 2)) * nsq (G *ᵥ ψ) ∧
    ∑ ι, nsq ((G * shiftDir (walkMatrix cf Λ) s G ι * G)ᴴ *ᵥ ψ) ≤
      g ^ 2 * ((1 - s) ^ 2 * (Kr * B ^ 2)) * nsq (Gᴴ *ᵥ ψ) := by
  set S := walkMatrix cf Λ
  set d : CubeDirection Λ M → Λ → ℂ := fun ι x =>
    ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ traceCoeff S s G (direction S ι)) x with hd
  have hT : ∀ ι, shiftDir S s G ι = orbDiag (d ι) := fun ι => smul_orbDiag _ _
  have hF := sum_norm_shift_sq_le hcf hdeg hM hD
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hD.norm
  have hg2 : ‖G‖ ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD.norm 2
  constructor
  · have h1 : ∀ ι, nsq ((G * shiftDir S s G ι * G) *ᵥ ψ) ≤ g ^ 2 * nsq (orbDiag (d ι) *ᵥ (G *ᵥ ψ)) := by
      intro ι
      rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hg2 (nsq_nonneg _))
    refine (Finset.sum_le_sum fun ι _ => h1 ι).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_nsq_diag_le d hF _) (sq_nonneg _)
  · have h1 : ∀ ι, nsq ((G * shiftDir S s G ι * G)ᴴ *ᵥ ψ) ≤
        g ^ 2 * nsq (orbDiag (fun x => star (d ι x)) *ᵥ (Gᴴ *ᵥ ψ)) := by
      intro ι
      rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, orbDiag_conjTranspose, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      refine (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _))
      rwa [Matrix.l2_opNorm_conjTranspose]
    refine (Finset.sum_le_sum fun ι _ => h1 ι).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (sum_nsq_diag_le _ (fun x => ?_) _) (sq_nonneg _)
    simp only [norm_star]
    exact hF x

/-- The modified-direction terms: `∑_ι ‖G V'_ι G ψ‖² ≤ K_b a² ‖G ψ‖²`, and the same for the adjoint. -/
lemma sum_nsq_mod_le {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a g B Kb Kr w : ℝ}
    (hD : StepTwoData (walkMatrix cf Λ) s G a g B Kb Kr w) (ψ : Λ × Fin M → ℂ) :
    ∑ ι, nsq ((G * modDir (walkMatrix cf Λ) s G ι * G) *ᵥ ψ) ≤ Kb * a ^ 2 * nsq (G *ᵥ ψ) ∧
    ∑ ι, nsq ((G * modDir (walkMatrix cf Λ) s G ι * G)ᴴ *ᵥ ψ) ≤ Kb * a ^ 2 * nsq (Gᴴ *ᵥ ψ) := by
  obtain ⟨hS, hrow, -⟩ := walk_props (Λ := Λ) hcf hdeg
  set S := walkMatrix cf Λ
  have ha : ∀ x, ‖G * siteProj M x‖ ^ 2 ≤ a ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hD.site x).1 2
  have ha' : ∀ x, ‖siteProj M x * G‖ ^ 2 ≤ a ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hD.site x).2 2
  constructor
  · -- `A = Gᴴ`, `B_ι = V'_ιᴴ`, `Z = Gᴴ G`
    have hw : ∀ x, ((cplx S *ᵥ siteTraces (Gᴴ * Gᴴᴴ)) x).re ≤ a ^ 2 := by
      refine re_walk_mulVec_le hS hrow _ fun y => (re_siteTraces_le Gᴴ y).trans ?_
      rw [Matrix.conjTranspose_conjTranspose]
      exact ha y
    have hpsd := hD.psd₂ (Gᴴ * Gᴴᴴ) (by
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.posSemidef_conjTranspose_mul_self G)
    have h := sum_nsq_le_of_psd (fun ι => (modDir S s G ι)ᴴ) Gᴴ _ hD.Kb_nonneg hw
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hpsd) (G *ᵥ ψ)
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec] at h
    simpa only [Matrix.mul_assoc] using h
  · -- `A = G`, `B_ι = V'_ι`, `Z = G Gᴴ`
    have hw : ∀ x, ((cplx S *ᵥ siteTraces (G * Gᴴ)) x).re ≤ a ^ 2 := by
      refine re_walk_mulVec_le hS hrow _ fun y => (re_siteTraces_le G y).trans ?_
      rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show (siteProj M y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M y from by
          simp [siteProj, Matrix.diagonal_conjTranspose]]
      exact ha' y
    have hpsd := hD.psd₁ (G * Gᴴ) (Matrix.posSemidef_self_mul_conjTranspose G)
    have h := sum_nsq_le_of_psd (fun ι => modDir S s G ι) G _ hD.Kb_nonneg hw hpsd (Gᴴ *ᵥ ψ)
    simp only [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec] at h ⊢
    simpa only [Matrix.mul_assoc] using h

/-- **The drift bound** (Step 2). -/
theorem sum_norm_rowDrift_le_of {s : ℝ} (hM : 1 ≤ M) {G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {a g B Kb Kr w : ℝ} (hD₂ : StepTwoData (walkMatrix cf Λ) s G₂ a g B Kb Kr w)
    (hD₁ : StepTwoData (walkMatrix cf Λ) s G₁ a g B Kb Kr w) {x₀ y : Λ} {ψ₂ ψ₁ : Λ × Fin M → ℂ}
    (hψ₂ : ∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) (hψ₁ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0)
    (h₁ : ∑ a, ‖ψ₁ a‖ ^ 2 = 1) (h₂ : ∑ a, ‖ψ₂ a‖ ^ 2 = 1) :
    ∑ x, ‖rowDrift (walkMatrix cf Λ) s G₂ G₁ ψ₂ ψ₁ x‖ ≤
      2 * (w * a) + 2 * (√(g ^ 2 * ((1 - s) ^ 2 * (Kr * B ^ 2)) * a ^ 2) * √(Kb * a ^ 2 * a ^ 2)) +
        g ^ 2 * ((1 - s) ^ 2 * (Kr * B ^ 2)) * a ^ 2 := by
  set S := walkMatrix cf Λ
  set F := g ^ 2 * ((1 - s) ^ 2 * (Kr * B ^ 2))
  have hF0 : 0 ≤ F := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hD₁.Kr_nonneg (sq_nonneg _)))
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hD₁.site y).1
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hD₁.drift y).1
  -- the four column norms
  have c₁ : nsq (G₁ *ᵥ ψ₁) ≤ a ^ 2 :=
    (nsq_mulVec_site_le G₁ hψ₁ h₁).trans (pow_le_pow_left₀ (norm_nonneg _) (hD₁.site y).1 2)
  have c₂ : nsq (G₂ᴴ *ᵥ ψ₂) ≤ a ^ 2 := by
    refine (nsq_mulVec_site_le G₂ᴴ hψ₂ h₂).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show (siteProj M x₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x₀ from by
        simp [siteProj, Matrix.diagonal_conjTranspose]]
    exact (hD₂.site x₀).2
  have c₃ : nsq ((resolventDrift S s G₂)ᴴ *ᵥ ψ₂) ≤ w ^ 2 := by
    refine (nsq_mulVec_site_le _ hψ₂ h₂).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show (siteProj M x₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x₀ from by
        simp [siteProj, Matrix.diagonal_conjTranspose]]
    exact (hD₂.drift x₀).1
  have c₄ : nsq (resolventDrift S s G₁ *ᵥ ψ₁) ≤ w ^ 2 :=
    (nsq_mulVec_site_le _ hψ₁ h₁).trans (pow_le_pow_left₀ (norm_nonneg _) (hD₁.drift y).2 2)
  -- the sums over the directions
  have t₁ := (sum_nsq_shift_le hcf hdeg hM hD₂ ψ₂).2
  have t₂ := (sum_nsq_shift_le hcf hdeg hM hD₁ ψ₁).1
  have v₁ := (sum_nsq_mod_le hcf hdeg hD₁ ψ₁).1
  have v₂ := (sum_nsq_mod_le hcf hdeg hD₂ ψ₂).2
  have hKb := hD₁.Kb_nonneg
  have T₂ : ∑ ι, nsq ((G₂ * shiftDir S s G₂ ι * G₂)ᴴ *ᵥ ψ₂) ≤ F * a ^ 2 :=
    t₁.trans (mul_le_mul_of_nonneg_left c₂ hF0)
  have T₁ : ∑ ι, nsq ((G₁ * shiftDir S s G₁ ι * G₁) *ᵥ ψ₁) ≤ F * a ^ 2 :=
    t₂.trans (mul_le_mul_of_nonneg_left c₁ hF0)
  have V₁ : ∑ ι, nsq ((G₁ * modDir S s G₁ ι * G₁) *ᵥ ψ₁) ≤ Kb * a ^ 2 * a ^ 2 :=
    v₁.trans (mul_le_mul_of_nonneg_left c₁ (mul_nonneg hKb (sq_nonneg _)))
  have V₂ : ∑ ι, nsq ((G₂ * modDir S s G₂ ι * G₂)ᴴ *ᵥ ψ₂) ≤ Kb * a ^ 2 * a ^ 2 :=
    v₂.trans (mul_le_mul_of_nonneg_left c₂ (mul_nonneg hKb (sq_nonneg _)))
  have hsq : ∀ {u v : ℝ}, u ≤ v ^ 2 → 0 ≤ v → √u ≤ v := fun h hv => Real.sqrt_le_iff.2 ⟨hv, h⟩
  have p₁ : √(nsq ((resolventDrift S s G₂)ᴴ *ᵥ ψ₂)) * √(nsq (G₁ *ᵥ ψ₁)) ≤ w * a :=
    mul_le_mul (hsq c₃ hw0) (hsq c₁ ha0) (Real.sqrt_nonneg _) hw0
  have p₂ : √(nsq (G₂ᴴ *ᵥ ψ₂)) * √(nsq (resolventDrift S s G₁ *ᵥ ψ₁)) ≤ w * a := by
    rw [mul_comm w]
    exact mul_le_mul (hsq c₂ ha0) (hsq c₄ hw0) (Real.sqrt_nonneg _) ha0
  have p₃ := mul_le_mul (Real.sqrt_le_sqrt T₂) (Real.sqrt_le_sqrt V₁) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have p₄ := mul_le_mul (Real.sqrt_le_sqrt V₂) (Real.sqrt_le_sqrt T₁) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have p₅ := mul_le_mul (Real.sqrt_le_sqrt T₂) (Real.sqrt_le_sqrt T₁) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (mul_nonneg hF0 (sq_nonneg _)), Real.sqrt_mul_self (mul_nonneg hF0 (sq_nonneg _))] at p₅
  have := sum_norm_rowDrift_le hcf hdeg s G₂ G₁ ψ₂ ψ₁
  have e : √(Kb * a ^ 2 * a ^ 2) * √(F * a ^ 2) = √(F * a ^ 2) * √(Kb * a ^ 2 * a ^ 2) := mul_comm _ _
  linarith

end Walk

end QD.RowsEvolution
