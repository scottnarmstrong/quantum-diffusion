module

public import QD.Statements.M13.RowsRankClaim
public import QD.Statements.M2.M2Bracket
public import QD.Lib.Walk
public import QD.Lib.OrbDisplaceZero
public import QD.Lib.RankOneHS

/-!
# Claim `RowsRankClaim` (18.5), §18.1

From Lemma 6.5: its rank-one bound at displacement zero (the denominator sequence `γ ≡ 1`, all directions) for
`Z' = u u'^*`, then Cauchy–Schwarz over the pairs of sites, the walk matrix being symmetric and stochastic. The adjoint family
follows from `⟨u', V^* u⟩ = conj ⟨u, V u'⟩`.
-/

public section

open scoped Matrix

namespace QD.RowsRankClaim

/-- `∑ S_{xy} a_x b_y ≤ ‖a‖₂ ‖b‖₂` for a symmetric stochastic matrix `S` and nonnegative `a`, `b`. -/
lemma sum_stochastic_bilin_le {σ : Type*} [Fintype σ] (S : σ → σ → ℝ) (hS : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (a b : σ → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    ∑ x, ∑ y, S x y * (a x * b y) ≤ √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) := by
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (σ × σ)) (f := fun p => S p.1 p.2 * a p.1 ^ 2)
    (g := fun p => S p.1 p.2 * b p.2 ^ 2) (fun p => mul_nonneg (hS _ _) (sq_nonneg _))
    (fun p => mul_nonneg (hS _ _) (sq_nonneg _))
  have e1 : ∀ p : σ × σ, √(S p.1 p.2 * a p.1 ^ 2) * √(S p.1 p.2 * b p.2 ^ 2) = S p.1 p.2 * (a p.1 * b p.2) := by
    intro p
    rw [Real.sqrt_mul (hS _ _), Real.sqrt_mul (hS _ _), Real.sqrt_sq (ha _), Real.sqrt_sq (hb _), mul_mul_mul_comm,
      Real.mul_self_sqrt (hS _ _)]
  have e2 : ∑ p : σ × σ, S p.1 p.2 * a p.1 ^ 2 = ∑ x, a x ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, hrow, one_mul]
  have e3 : ∑ p : σ × σ, S p.1 p.2 * b p.2 ^ 2 = ∑ y, b y ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul, Finset.sum_congr rfl (fun x _ => hsymm x y), hrow, one_mul]
  simp only [e1] at h
  rwa [Fintype.sum_prod_type, e2, e3] at h

/-- The Cauchy–Schwarz step over the sites: `∑ S_{xy} g_y² f_x² ≤ (∑ g⁴)^{1/2} K (∑ f²)^{1/2}` when `0 ≤ f ≤ K`. -/
lemma sum_stochastic_sq_le {σ : Type*} [Fintype σ] (S : σ → σ → ℝ) (hS : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (f g : σ → ℝ) (hf : ∀ x, 0 ≤ f x) (K : ℝ)
    (hK : ∀ x, f x ≤ K) :
    ∑ x, ∑ y, S x y * (g y ^ 2 * f x ^ 2) ≤ √(∑ x, g x ^ 4) * K * √(∑ x, f x ^ 2) := by
  cases isEmpty_or_nonempty σ
  · simp
  have hK0 : 0 ≤ K := (hf (Classical.arbitrary σ)).trans (hK _)
  have h4 : ∑ x, f x ^ 4 ≤ K ^ 2 * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf x) (hK x) 2) (sq_nonneg (f x))
    exact (le_of_eq (by ring)).trans this
  have h5 : √(∑ x, f x ^ 4) ≤ K * √(∑ x, f x ^ 2) := by
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  have h := sum_stochastic_bilin_le S hS hsymm hrow (fun x => f x ^ 2) (fun y => g y ^ 2) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _)
  simp only [← pow_mul, Nat.reduceMul] at h
  refine (le_of_eq ?_).trans (h.trans ((mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)).trans_eq (by ring)))
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- `|⟨u', V^* u⟩| = |⟨u, V u'⟩|`. -/
lemma norm_star_dotProduct_conjTranspose {p : Type*} [Fintype p] (V : Matrix p p ℂ) (u u' : p → ℂ) :
    ‖star u' ⬝ᵥ (Vᴴ *ᵥ u)‖ = ‖star u ⬝ᵥ (V *ᵥ u')‖ := by
  rw [Matrix.star_dotProduct, norm_star, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

/-- (18.5), §18.1, from Lemma 6.5. -/
theorem proof : QD.M2Bracket.Stmt → QD.RowsRankClaim.Stmt := by
  intro hbr C₀ hC₀
  obtain ⟨C, hC, hbr⟩ := hbr C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro cstar hcs hcs' n Λ hn hΛ c hc hdeg M hM s G hs hs1 S hU hgap V site nrm u u' K K' hK hK' V' hV'
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have h2 := (((hbr cstar hcs hcs' n Λ hn hΛ c hc hdeg M hM s G hs hs1 hU hgap).1 (fun _ => 1)
    ⟨fun _ => one_pos, rfl⟩ 0 Finset.univ).2.1)
  simp only [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (γ := fun _ => (1 : ℝ)) rfl, one_pow, inv_one, mul_one] at h2
  have main : ∀ v v' : Λ × Fin M → ℂ, ∀ L : ℝ, (∀ x, site v' x ≤ L) →
      ∑ ι, ‖star v' ⬝ᵥ (V ι *ᵥ v)‖ ^ 2 ≤ C / M * √(∑ x, site v x ^ 4) * L * nrm v' ∧
      ∑ ι, ‖star v ⬝ᵥ (V ι *ᵥ v')‖ ^ 2 ≤ C / M * √(∑ x, site v x ^ 4) * L * nrm v' := by
    intro v v' L hL
    have hsite : ∀ w : Λ × Fin M → ℂ, ∀ x, site w x ^ 2 = ∑ a, ‖w (x, a)‖ ^ 2 := fun w x =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnrm : √(∑ x, site v' x ^ 2) = nrm v' := by
      simp only [hsite, nrm, Fintype.sum_prod_type]
    have htr : ∀ (a b : Λ × Fin M → ℂ) (W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        (Matrix.vecMulVec a (star b) * W).trace = star b ⬝ᵥ (W *ᵥ a) := fun a b W => by
      rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]
    have hblk : ∀ (a b : Λ × Fin M → ℂ) (x y : Λ),
        hsNorm (block (Matrix.vecMulVec a (star b)) y x) ^ 2 = site a y ^ 2 * site b x ^ 2 := fun a b x y => by
      have e : block (Matrix.vecMulVec a (star b)) y x =
          Matrix.vecMulVec (fun i => a (y, i)) (fun j => star (b (x, j))) := rfl
      simp only [e, QD.Lib.RankOneHS.hsNorm_vecMulVec_sq, norm_star, hsite]
    have hcs2 := sum_stochastic_sq_le S hS0 hsymm hrow (site v') (site v) (fun _ => Real.sqrt_nonneg _) L hL
    rw [hnrm] at hcs2
    have hfin : C * (M : ℝ)⁻¹ * (√(∑ x, site v x ^ 4) * L * nrm v') =
        C / M * √(∑ x, site v x ^ 4) * L * nrm v' := by ring
    have hCM : 0 ≤ C * (M : ℝ)⁻¹ := mul_nonneg hC.le (inv_nonneg.2 (Nat.cast_nonneg _))
    constructor
    · have h := h2 v (star v')
      simp only [htr, hblk] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hcs2 hCM).trans_eq hfin)
    · have h := h2 v' (star v)
      simp only [htr, hblk] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans hcs2) hCM).trans_eq hfin)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      change S y x * (site v' x ^ 2 * site v y ^ 2) = S x y * (site v y ^ 2 * site v' x ^ 2)
      rw [hsymm y x, mul_comm (site v' x ^ 2)]
  rcases hV' with rfl | hV'
  · exact ⟨(main u u' K hK).1, (main u' u K' hK').2⟩
  · rw [Set.mem_singleton_iff] at hV'
    subst hV'
    simp only [norm_star_dotProduct_conjTranspose]
    exact ⟨(main u u' K hK).2, (main u' u K' hK').1⟩

end QD.RowsRankClaim
