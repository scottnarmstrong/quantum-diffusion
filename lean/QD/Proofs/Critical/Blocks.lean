module

public import QD.Lib.BlockForm
public import QD.Lib.EntryOpNorm
public import QD.Lib.SpreadPlancherel
public import QD.Lib.HeatFlowGauss
public import QD.Defs.Setting.Boundary
public import QD.Defs.M17.Filters

/-!
# Proposition 22.2, Step 3: the blocks of the sandwich against the boundary matrix

proof of Proposition 22.2: by Proposition 21.4 every block `(F_k(H)e^{ir²tH} f_r e^{-ir²tH}F_{k'}(H))_{xy}` is
`(δ/2π²)∫ \overline{\hat F_k} \hat F_{k'} (e^{|t-ω/(r²δ)|∇·𝒟∇}f)(x/r) dω · [Im G]_{xy}(E+i0)` up to `δ J^{-150σ}`; the blocks of
`[Im G](E+i0)` are those of `Y₀` (uniqueness of limits); summing over the shells costs `|V| (l+2) ∑_k |w_k|²`; replacing `x` by
`x₀` costs the Lipschitz constant of the test times `(l+1)/r`.
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Matrix InnerProductSpace ComplexConjugate Topology

namespace QD.Critical

open QD.Lib.BlockForm

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {E : ℝ}

lemma boundaryBlock_unique {x y : Site} {B B' : Matrix (Fin M) (Fin M) ℂ} (h : IsBoundaryBlock Φ E x y B)
    (h' : IsBoundaryBlock Φ E x y B') : B = B' :=
  tendsto_nhds_unique h h'

/-- The entries of the block matrix of `T` against `c(x) Y₀`, from the block bounds of Proposition
21.4. -/
lemma entry_close {S : Finset Site} (T : Hil M →L[ℂ] Hil M) (c : Site → ℂ) (B : S → S → Matrix (Fin M) (Fin M) ℂ)
    (hB : ∀ x y : S, IsBoundaryBlock Φ E x y (B x y)) {e : ℝ}
    (hN : ∀ x y : S, ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
      matOpNorm (siteBlock M T x y - c x • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤ e) (p q : S × Fin M) :
    ‖blockMat S T p q - c p.1 * imBoundaryMatrix B p q‖ ≤ e := by
  obtain ⟨Bxy, Byx, h1, h2, h3⟩ := hN p.1 q.1
  rw [boundaryBlock_unique h1 (hB p.1 q.1), boundaryBlock_unique h2 (hB q.1 p.1)] at h3
  refine le_trans (le_of_eq ?_) ((QD.Lib.EntryOpNorm.norm_entry_le _ p.2 q.2).trans h3)
  simp only [blockMat, imBoundaryMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul]

/-- **Summing the entrywise errors over the shells.** -/
lemma sum_quad_close {S : Finset Site} (n : ℕ) (w : ℕ → S × Fin M → ℂ) (A L : ℕ → ℕ → Matrix (S × Fin M) (S × Fin M) ℂ)
    {e : ℝ} (he0 : 0 ≤ e) (he : ∀ k ∈ Finset.range n, ∀ k' ∈ Finset.range n, ∀ p q, ‖A k k' p q - L k k' p q‖ ≤ e) :
    ‖∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (A k k' *ᵥ w k') -
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L k k' *ᵥ w k')‖ ≤
      e * Fintype.card (S × Fin M) * n * ∑ k ∈ Finset.range n, vecNorm2 (w k) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hsub : ∀ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (A k k' *ᵥ w k') -
      ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ (L k k' *ᵥ w k') =
      ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ ((A k k' - L k k') *ᵥ w k') := fun k _ => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [Finset.sum_congr rfl hsub]
  set c : ℝ := (Fintype.card (S × Fin M) : ℝ)
  have hterm : ∀ k ∈ Finset.range n, ∀ k' ∈ Finset.range n,
      ‖star (w k) ⬝ᵥ ((A k k' - L k k') *ᵥ w k')‖ ≤ e * c * vecNorm2 (w k) * vecNorm2 (w k') := fun k hk k' hk' =>
    norm_dotProduct_mulVec_le _ he0 (fun p q => he k hk k' hk' p q) _ _
  have h1 : ‖∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, star (w k) ⬝ᵥ ((A k k' - L k k') *ᵥ w k')‖ ≤
      e * c * (∑ k ∈ Finset.range n, vecNorm2 (w k)) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k' hk' => (hterm k hk k' hk').trans_eq ?_
    ring
  have h2 : (∑ k ∈ Finset.range n, vecNorm2 (w k)) ^ 2 ≤ n * ∑ k ∈ Finset.range n, vecNorm2 (w k) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun k => vecNorm2 (w k))
    simpa using this
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  calc _ ≤ e * c * (∑ k ∈ Finset.range n, vecNorm2 (w k)) ^ 2 := h1
    _ ≤ e * c * (n * ∑ k ∈ Finset.range n, vecNorm2 (w k) ^ 2) := mul_le_mul_of_nonneg_left h2 (mul_nonneg he0 hc0)
    _ = _ := by ring

/-- The integrand of Proposition 21.4 for the pair `(χ₁, χ₂)` at the site `x`. -/
noncomputable def narrowIntegrand (χ₁ χ₂ : ℝ → ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (r δ t : ℝ) (x : Site)
    (s : ℝ) : ℂ :=
  star (fourierR (fun θ => (χ₁ θ : ℂ)) s) * fourierR (fun θ => (χ₂ θ : ℂ)) s *
    (heatFlow D f |t - s / (r ^ 2 * δ)| (r⁻¹ • Site.toE x) : ℂ)

/-- **Moving the site**: `|∫ g_x - ∫ g_{x₀}| ≤ (∫ |\hat χ₁| |\hat χ₂|) L |x/r - x₀/r|` for an `L`-Lipschitz test. -/
lemma norm_integral_narrow_sub_le (χ₁ χ₂ : ℝ → ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f)
    (hf1 : ∀ u, |f u| ≤ 1) {L : ℝ} (hL : ∀ u v, |f u - f v| ≤ L * ‖u - v‖) (r δ t : ℝ) (x x₀ : Site)
    (hx : Integrable (narrowIntegrand χ₁ χ₂ D f r δ t x)) (hx₀ : Integrable (narrowIntegrand χ₁ χ₂ D f r δ t x₀))
    (hA : Integrable fun s => ‖fourierR (fun θ => (χ₁ θ : ℂ)) s‖ * ‖fourierR (fun θ => (χ₂ θ : ℂ)) s‖) :
    ‖(∫ s, narrowIntegrand χ₁ χ₂ D f r δ t x s) - ∫ s, narrowIntegrand χ₁ χ₂ D f r δ t x₀ s‖ ≤
      (∫ s, ‖fourierR (fun θ => (χ₁ θ : ℂ)) s‖ * ‖fourierR (fun θ => (χ₂ θ : ℂ)) s‖) *
        (L * ‖r⁻¹ • Site.toE x - r⁻¹ • Site.toE x₀‖) := by
  rw [← integral_sub hx hx₀, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hA.mul_const _) (Eventually.of_forall fun s => ?_)
  simp only [narrowIntegrand]
  rw [← mul_sub, norm_mul, norm_mul, norm_star, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (QD.Lib.HeatFlowGauss.abs_heatFlow_sub_le D hf (C := 1) hf1 hL _ _ _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end QD.Critical
