module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Ito
public import QD.Lib.SiteTrace
public import QD.Lib.SiteRows
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lemma 13.7: the trace equation of a perturbed input

Source: (Step 2). Near a solution `g` of (5.1) for the input `H`, the input `H + W` has a solution
`g + w` with `w` small, by the contraction `w ↦ w + 𝓘(⟨G(w)⟩ - g - w)`, `𝓘 = (1 - τ X⁺⁺ S)⁻¹`; along `H + W + εV` it has a
derivative in `ε`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal
open Filter Topology QD.Lib.SiteRows

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Sites and rows -/

/-- A normalized site trace is at most the norm of the site block. -/
lemma norm_siteTrace_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteTrace Z x‖ ≤ ‖siteProj M x * Z * siteProj M x‖ := by
  set A := siteProj M x * Z * siteProj M x with hA
  have h : ∀ a : Fin M, ‖Z (x, a) (x, a)‖ ≤ ‖A‖ := by
    intro a
    have e : A (x, a) (x, a) = Z (x, a) (x, a) := by
      simp [hA, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [← e]
    exact QD.Lib.Walk.norm_entry_le_norm A _ _
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0
    simp
  rw [inv_mul_le_iff₀ (by exact_mod_cast h0)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A matrix with absolute row sums at most `ρ` has `∞ → ∞` norm at most `ρ`. -/
lemma norm_mulVec_le_of_rows {A : Matrix Λ Λ ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ x, ∑ y, ‖A x y‖ ≤ ρ) (v : Λ → ℂ) :
    ‖A *ᵥ v‖ ≤ ρ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ0 (norm_nonneg _))).2 fun x => ?_
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hρ x) (norm_nonneg v)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v y) (norm_nonneg _)

lemma norm_walk_mulVec_le {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (v : Λ → ℂ) :
    ‖cplx (walkMatrix cf Λ) *ᵥ v‖ ≤ ‖v‖ := by
  refine (norm_mulVec_le_of_rows zero_le_one (fun x => ?_) v).trans_eq (one_mul _)
  have e : ∀ y, ‖cplx (walkMatrix cf Λ) x y‖ = walkMatrix cf Λ x y := fun y => by
    rw [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg x y)]
  rw [Finset.sum_congr rfl fun y _ => e y]
  exact (QD.Lib.Walk.walkMatrix_row_sum x).le

/-! ### The perturbed resolvent -/

/-- `Y = W - τ diag(S w)`, the change of `G⁻¹` when the input changes by `W` and the trace field by `w` (proof of Lemma
13.7). -/
noncomputable def pert (S : Matrix Λ Λ ℝ) (t : ℝ) (W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  W - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ w)

lemma pert_eq (S : Matrix Λ Λ ℝ) (t : ℝ) (W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℂ) :
    pert S t W w = W - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ w) := by
  rw [pert]

lemma shiftedArg_pert (H W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (t : ℝ) (z : ℂ) (g w : Λ → ℂ) :
    shiftedArg (H + W) S t z (g + w) = shiftedArg H S t z g + pert S t W w := by
  have h : (orbDiag (cplx S *ᵥ (g + w)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      orbDiag (cplx S *ᵥ g) + orbDiag (cplx S *ᵥ w) := by
    rw [Matrix.mulVec_add]
    exact (Matrix.diagonal_add _ _).symm
  rw [pert_eq, shiftedArg, shiftedArg, h]
  module

/-- The two forms of the resolvent identity. -/
lemma inv_add_eq {n : Type*} [Fintype n] [DecidableEq n] {A Y : Matrix n n ℂ} (hA : IsUnit A) (hAY : IsUnit (A + Y)) :
    (A + Y)⁻¹ = A⁻¹ - A⁻¹ * Y * (A + Y)⁻¹ ∧ (A + Y)⁻¹ = A⁻¹ - (A + Y)⁻¹ * Y * A⁻¹ := by
  have hA' := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hB' := (Matrix.isUnit_iff_isUnit_det _).1 hAY
  have h1 : A⁻¹ * (A + Y) * (A + Y)⁻¹ = A⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB', Matrix.mul_one]
  have h2 : (A + Y)⁻¹ * (A + Y) * A⁻¹ = A⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hB', Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hA', Matrix.add_mul, Matrix.one_mul] at h1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ A, Matrix.mul_nonsing_inv _ hA', Matrix.mul_one] at h2
  constructor
  · rw [eq_sub_iff_add_eq]
    exact h1
  · rw [eq_sub_iff_add_eq]
    exact h2

/-- The site traces of the difference of two perturbed resolvents. -/
lemma siteTraces_inv_sub {A Y Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : IsUnit (A + Y)) (hY' : IsUnit (A + Y')) :
    (A + Y)⁻¹ - (A + Y')⁻¹ = -((A + Y)⁻¹ * (Y - Y') * (A + Y')⁻¹) := by
  have h := (inv_add_eq hY' (show IsUnit (A + Y' + (Y - Y')) by rwa [show A + Y' + (Y - Y') = A + Y by abel])).2
  rw [show A + Y' + (Y - Y') = A + Y by abel] at h
  conv_lhs => arg 1; rw [h]
  abel

lemma siteTraces_mul_pert (S : Matrix Λ Λ ℝ) (t : ℝ) (Z Z' W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℂ) :
    siteTraces (-(Z * pert S t W w * Z')) =
      ((1 - t : ℝ) : ℂ) • (twoRes Z Z' *ᵥ (cplx S *ᵥ w)) - siteTraces (Z * W * Z') := by
  have e : -(Z * pert S t W w * Z') =
      ((1 - t : ℝ) : ℂ) • (Z * orbDiag (cplx S *ᵥ w) * Z') - Z * W * Z' := by
    rw [pert_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  funext x
  have h := QD.Lib.siteTrace_mul_orbDiag_mul Z Z' (cplx S *ᵥ w) x
  simp only [siteTraces, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← h]
  simp only [siteTrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma continuous_orbDiag_apply (S : Matrix Λ Λ ℝ) (a b : Λ × Fin M) :
    Continuous fun u : Λ → ℂ => (orbDiag (cplx S *ᵥ u) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) a b := by
  simp only [orbDiag, Matrix.diagonal_apply]
  split_ifs
  exacts [(continuous_apply a.1).comp (continuous_const.matrix_mulVec continuous_id), continuous_const]

/-! ### The linear estimate and the contraction -/

section Near

variable {cf : Cond} {t ρ σ δ : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ}

/-- `‖𝓘 τ (𝒳(G₁, G₂) - 𝒳(G, G)) S d‖ ≤ ‖d‖ / 2` when `G₁, G₂` are near `G` at every site. -/
lemma norm_inv_defect_le (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (ht : t ≤ 1)
    (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hδ0 : 0 ≤ δ) (hρ : ∀ x, ∑ y, ‖K⁻¹ x y‖ ≤ ρ)
    (hσ : ∀ x : Λ, ‖siteProj M x * G‖ ≤ σ ∧ ‖G * siteProj M x‖ ≤ σ)
    (hsm : ρ * ((1 - t) * (δ * (σ + δ) + σ * δ)) ≤ 1 / 2)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h1 : ∀ x : Λ, ‖siteProj M x * (G₁ - G)‖ ≤ δ)
    (h2 : ∀ x : Λ, ‖(G₂ - G) * siteProj M x‖ ≤ δ) (d : Λ → ℂ) :
    ‖K⁻¹ *ᵥ (((1 - t : ℝ) : ℂ) • ((twoRes G₁ G₂ - twoRes G G) *ᵥ (cplx (walkMatrix cf Λ) *ᵥ d)))‖ ≤ ‖d‖ / 2 := by
  have hτ : 0 ≤ 1 - t := by linarith
  have hrow : ∀ x, ∑ y, ‖(twoRes G₁ G₂ - twoRes G G) x y‖ ≤ δ * (σ + δ) + σ * δ := by
    intro x
    have e : ∀ y, (twoRes G₁ G₂ - twoRes G G) x y = twoRes (G₁ - G) G₂ x y + twoRes G (G₂ - G) x y := by
      intro y
      simp only [Matrix.sub_apply, twoRes]
      rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h3 : ‖G₂ * siteProj M x‖ ≤ σ + δ := by
      have e2 : G₂ * siteProj M x = G * siteProj M x + (G₂ - G) * siteProj M x := by
        rw [Matrix.sub_mul]
        abel
      rw [e2]
      exact (norm_add_le _ _).trans (add_le_add (hσ x).2 (h2 x))
    simp only [e]
    refine (Finset.sum_le_sum fun y _ => norm_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ((sum_norm_twoRes_le hM _ _ x).trans (mul_le_mul (h1 x) h3 (norm_nonneg _) hδ0))
      ((sum_norm_twoRes_le hM _ _ x).trans (mul_le_mul (hσ x).1 (h2 x) (norm_nonneg _) hσ0))
  have hb : 0 ≤ δ * (σ + δ) + σ * δ := add_nonneg (mul_nonneg hδ0 (add_nonneg hσ0 hδ0)) (mul_nonneg hσ0 hδ0)
  refine (norm_mulVec_le_of_rows hρ0 hρ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  have h3 := (norm_mulVec_le_of_rows hb hrow (cplx (walkMatrix cf Λ) *ᵥ d)).trans
    (mul_le_mul_of_nonneg_left (norm_walk_mulVec_le hcf hdeg d) hb)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hτ) hρ0).trans ?_
  have := mul_le_mul_of_nonneg_right hsm (norm_nonneg d)
  linear_combination this

/-- The trace equation of the input `H + W` has a solution near `g`. -/
lemma exists_near_solution (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (ht : t ≤ 1)
    {H W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {g : Λ → ℂ} {r δ₀ : ℝ} (hr : 0 ≤ r) (hδ₀ : 0 ≤ δ₀) (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ)
    (hδ0 : 0 ≤ δ) (hsol : ∀ x, g x = siteTrace G x)
    (hK : K = 1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) (hKu : IsUnit K)
    (hρ : ∀ x, ∑ y, ‖K⁻¹ x y‖ ≤ ρ) (hσ : ∀ x : Λ, ‖siteProj M x * G‖ ≤ σ ∧ ‖G * siteProj M x‖ ≤ σ)
    (hsm : ρ * ((1 - t) * (δ * (σ + δ) + σ * δ)) ≤ 1 / 2)
    (hunit : ∀ w : Λ → ℂ, ‖w‖ ≤ r → IsUnit (shiftedArg (H + W) (walkMatrix cf Λ) t z (g + w)))
    (hclose : ∀ w : Λ → ℂ, ‖w‖ ≤ r → ∀ x : Λ,
      ‖siteProj M x * (shiftedResolvent (H + W) (walkMatrix cf Λ) t z (g + w) - G)‖ ≤ δ ∧
      ‖(shiftedResolvent (H + W) (walkMatrix cf Λ) t z (g + w) - G) * siteProj M x‖ ≤ δ)
    (h0 : ∀ x : Λ, ‖siteProj M x * (shiftedResolvent (H + W) (walkMatrix cf Λ) t z (g + 0) - G) * siteProj M x‖ ≤ δ₀)
    (hρ₀ : ρ * δ₀ ≤ r / 2) :
    ∃ w : Λ → ℂ, ‖w‖ ≤ r ∧ ∀ x, (g + w) x = siteTrace (shiftedResolvent (H + W) (walkMatrix cf Λ) t z (g + w)) x := by
  set S := walkMatrix cf Λ with hS
  set R : (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun w => shiftedResolvent (H + W) S t z (g + w) with hR
  set Φ : (Λ → ℂ) → (Λ → ℂ) := fun w => w + K⁻¹ *ᵥ (siteTraces (R w) - g - w) with hΦ
  have hKi : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hKu)
  have hKi' : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hKu)
  have harg : ∀ w, R w = (shiftedArg H S t z g + pert S t W w)⁻¹ := fun w => by
    simp only [hR, shiftedResolvent, shiftedArg_pert]
  have hdiff : ∀ w w', ‖w‖ ≤ r → ‖w'‖ ≤ r → ‖Φ w - Φ w'‖ ≤ ‖w - w'‖ / 2 := by
    intro w w' hw hw'
    have hu := hunit w hw
    have hu' := hunit w' hw'
    rw [shiftedArg_pert] at hu hu'
    have hF : siteTraces (R w) - siteTraces (R w') =
        ((1 - t : ℝ) : ℂ) • (twoRes (R w) (R w') *ᵥ (cplx S *ᵥ (w - w'))) := by
      have e : pert S t W w - pert S t W w' = pert S t (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w - w') := by
        have h : (orbDiag (cplx S *ᵥ (w - w')) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
            orbDiag (cplx S *ᵥ w) - orbDiag (cplx S *ᵥ w') := by
          rw [Matrix.mulVec_sub]
          exact (Matrix.diagonal_sub _ _).symm
        simp only [pert_eq, h]
        module
      have h1 : siteTraces (R w - R w') = siteTraces (R w) - siteTraces (R w') := by
        funext x
        simp only [siteTraces, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub, Pi.sub_apply]
      rw [← h1, harg, harg, siteTraces_inv_sub hu hu', e, siteTraces_mul_pert]
      have h2 : siteTraces ((shiftedArg H S t z g + pert S t W w)⁻¹ * (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) *
          (shiftedArg H S t z g + pert S t W w')⁻¹) = 0 := by
        funext x
        simp [siteTraces, siteTrace]
      rw [h2, sub_zero]
    have e : Φ w - Φ w' = K⁻¹ *ᵥ (((1 - t : ℝ) : ℂ) •
        ((twoRes (R w) (R w') - twoRes G G) *ᵥ (cplx S *ᵥ (w - w')))) := by
      have h1 : w - w' = K⁻¹ *ᵥ (K *ᵥ (w - w')) := by rw [Matrix.mulVec_mulVec, hKi, Matrix.one_mulVec]
      have h2 : K *ᵥ (w - w') = (w - w') - ((1 - t : ℝ) : ℂ) • (twoRes G G *ᵥ (cplx S *ᵥ (w - w'))) := by
        conv_lhs => rw [hK]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      have h3 : Φ w - Φ w' = K⁻¹ *ᵥ (K *ᵥ (w - w') + ((siteTraces (R w) - siteTraces (R w')) - (w - w'))) := by
        rw [Matrix.mulVec_add, ← h1]
        have h4 : (siteTraces (R w) - siteTraces (R w')) - (w - w') =
            (siteTraces (R w) - g - w) - (siteTraces (R w') - g - w') := by abel
        rw [h4, Matrix.mulVec_sub]
        simp only [hΦ]
        abel
      rw [h3, h2, hF, Matrix.sub_mulVec, smul_sub]
      congr 1
      abel
    rw [e]
    exact norm_inv_defect_le hM hcf hdeg ht hρ0 hσ0 hδ0 hρ hσ hsm (fun x => (hclose w hw x).1)
      (fun x => (hclose w' hw' x).2) _
  have hΦ0 : ‖Φ 0‖ ≤ r / 2 := by
    have e : Φ 0 = K⁻¹ *ᵥ siteTraces (R 0 - G) := by
      have h1 : siteTraces (R 0 - G) = siteTraces (R 0) - g - 0 := by
        funext x
        simp only [siteTraces, Pi.sub_apply, Pi.zero_apply, sub_zero, hsol x]
        simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
      rw [h1]
      exact zero_add _
    rw [e]
    refine (norm_mulVec_le_of_rows hρ0 hρ _).trans (le_trans ?_ hρ₀)
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hδ₀).2 fun x => ?_) hρ0
    exact (norm_siteTrace_le _ x).trans (h0 x)
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    have h := hdiff w 0 hw (by rwa [norm_zero])
    rw [sub_zero] at h
    have e : Φ w = (Φ w - Φ 0) + Φ 0 := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have ha := mem_closedBall_zero_iff.1 a.2
    have hb := mem_closedBall_zero_iff.1 b.2
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply, dist_eq_norm,
      dist_eq_norm]
    refine (hdiff _ _ ha hb).trans_eq ?_
    push_cast
    ring
  obtain ⟨w, hw, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨w, mem_closedBall_zero_iff.1 hw, fun x => ?_⟩
  have h1 : K⁻¹ *ᵥ (siteTraces (R w) - g - w) = 0 := by
    have h : w + K⁻¹ *ᵥ (siteTraces (R w) - g - w) = w := hfix
    exact add_eq_left.1 h
  have h2 := congrArg (fun v => K *ᵥ v) h1
  simp only [Matrix.mulVec_mulVec, hKi', Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  have h3 := congrFun h2 x
  simp only [Pi.sub_apply, Pi.zero_apply, siteTraces] at h3
  rw [Pi.add_apply]
  linear_combination -h3

/-- Along the inputs `H + W + εV` the resolvent at the solution near `g` has a derivative at `ε = 0` (proof of Lemma
13.7). -/
lemma hasDerivAt_resolvent (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (ht : t ≤ 1)
    {H W V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {β : ℝ} (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hδ0 : 0 ≤ δ)
    (hK : K = 1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) (hKu : IsUnit K)
    (hρ : ∀ x, ∑ y, ‖K⁻¹ x y‖ ≤ ρ) (hσ : ∀ x : Λ, ‖siteProj M x * G‖ ≤ σ ∧ ‖G * siteProj M x‖ ≤ σ)
    (hsm : ρ * ((1 - t) * (δ * (σ + δ) + σ * δ)) ≤ 1 / 2) (gc : ℝ → Λ → ℂ)
    (hsol : ∀ ε : ℝ, SolvesShifted (H + W + (ε : ℂ) • V) (walkMatrix cf Λ) t z (gc ε))
    (hclose : ∀ ε : ℝ, |ε| ≤ 1 → ∀ x : Λ,
      ‖siteProj M x * (shiftedResolvent (H + W + (ε : ℂ) • V) (walkMatrix cf Λ) t z (gc ε) - G)‖ ≤ δ ∧
      ‖(shiftedResolvent (H + W + (ε : ℂ) • V) (walkMatrix cf Λ) t z (gc ε) - G) * siteProj M x‖ ≤ δ)
    (hβ : ∀ ε : ℝ, |ε| ≤ 1 → ‖siteTraces (shiftedResolvent (H + W + (ε : ℂ) • V) (walkMatrix cf Λ) t z (gc ε) * V *
      shiftedResolvent (H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix cf Λ) t z (gc 0))‖ ≤ β) :
    ∃ v : Λ → ℂ, ‖v‖ ≤ 2 * ρ * β ∧
      HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (H + W + (ε : ℂ) • V) (walkMatrix cf Λ) t z (gc ε)))
        (Matrix.of.symm (-(shiftedResolvent (H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix cf Λ) t z (gc 0) *
          pert (walkMatrix cf Λ) t V v *
          shiftedResolvent (H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix cf Λ) t z (gc 0)))) 0 := by
  set S := walkMatrix cf Λ with hS
  set τ : ℂ := ((1 - t : ℝ) : ℂ) with hτ
  set R : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun ε => shiftedResolvent (H + W + (ε : ℂ) • V) S t z (gc ε) with hR
  set A₀ := shiftedArg (H + W + ((0 : ℝ) : ℂ) • V) S t z (gc 0) with hA₀
  have hR0 : R 0 = A₀⁻¹ := rfl
  have hA₀u : IsUnit A₀ := (hsol 0).1
  have harg : ∀ ε : ℝ, shiftedArg (H + W + (ε : ℂ) • V) S t z (gc ε) = A₀ + pert S t ((ε : ℂ) • V) (gc ε - gc 0) := by
    intro ε
    have e1 : H + W + (ε : ℂ) • V = (H + W + ((0 : ℝ) : ℂ) • V) + (ε : ℂ) • V := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
    have e2 : gc ε = gc 0 + (gc ε - gc 0) := by abel
    rw [hA₀, ← shiftedArg_pert, ← e1, ← e2]
  have hAu : ∀ ε : ℝ, IsUnit (A₀ + pert S t ((ε : ℂ) • V) (gc ε - gc 0)) := fun ε => harg ε ▸ (hsol ε).1
  have hRε : ∀ ε, R ε = (A₀ + pert S t ((ε : ℂ) • V) (gc ε - gc 0))⁻¹ := fun ε => by
    simp only [hR, shiftedResolvent, harg]
  have hdR : ∀ ε, R ε - R 0 = -(R ε * pert S t ((ε : ℂ) • V) (gc ε - gc 0) * R 0) := by
    intro ε
    have h := (inv_add_eq hA₀u (hAu ε)).2
    rw [← hRε, ← hR0] at h
    conv_lhs => arg 1; rw [h]
    abel
  -- the equation of the increment of the trace field
  have heq : ∀ ε : ℝ, gc ε - gc 0 = τ • (twoRes (R ε) (R 0) *ᵥ (cplx S *ᵥ (gc ε - gc 0))) -
      (ε : ℂ) • siteTraces (R ε * V * R 0) := by
    intro ε
    have h1 : siteTraces (R ε - R 0) = gc ε - gc 0 := by
      funext x
      rw [Pi.sub_apply, (hsol ε).2 x, (hsol 0).2 x]
      simp only [siteTraces, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub, hR]
    have h2 : siteTraces (R ε * ((ε : ℂ) • V) * R 0) = (ε : ℂ) • siteTraces (R ε * V * R 0) := by
      funext x
      simp only [siteTraces, siteTrace, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, Pi.smul_apply]
      ring
    conv_lhs => rw [← h1, hdR]
    rw [siteTraces_mul_pert, h2]
  have hKi : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hKu)
  -- the operators `1 - τ 𝒳(R ε, R 0) S`
  set Kε : ℝ → Matrix Λ Λ ℂ := fun ε => 1 - τ • (twoRes (R ε) (R 0) * cplx S) with hKε
  have hKmul : ∀ ε u, Kε ε *ᵥ u = u - τ • (twoRes (R ε) (R 0) *ᵥ (cplx S *ᵥ u)) := by
    intro ε u
    simp only [hKε]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hsolve : ∀ ε : ℝ, |ε| ≤ 1 → ∀ u : Λ → ℂ, ‖u‖ ≤ ρ * ‖Kε ε *ᵥ u‖ + ‖u‖ / 2 := by
    intro ε hε u
    have e : u = K⁻¹ *ᵥ (Kε ε *ᵥ u) + K⁻¹ *ᵥ (τ • ((twoRes (R ε) (R 0) - twoRes G G) *ᵥ (cplx S *ᵥ u))) := by
      have h1 : K *ᵥ u = Kε ε *ᵥ u + τ • ((twoRes (R ε) (R 0) - twoRes G G) *ᵥ (cplx S *ᵥ u)) := by
        rw [hKmul, hK, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.sub_mulVec, smul_sub]
        abel
      rw [← Matrix.mulVec_add, ← h1, Matrix.mulVec_mulVec, hKi, Matrix.one_mulVec]
    conv_lhs => rw [e]
    refine (norm_add_le _ _).trans (add_le_add (norm_mulVec_le_of_rows hρ0 hρ _) ?_)
    exact norm_inv_defect_le hM hcf hdeg ht hρ0 hσ0 hδ0 hρ hσ hsm (fun x => (hclose ε hε x).1)
      (fun x => (hclose 0 (by rw [abs_zero]; exact zero_le_one) x).2) u
  have hKu' : ∀ ε : ℝ, |ε| ≤ 1 → IsUnit (Kε ε) := by
    intro ε hε
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => ?_
    have h := hsolve ε hε (a - b)
    rw [Matrix.mulVec_sub, hab, sub_self, norm_zero, mul_zero, zero_add] at h
    have h0 : ‖a - b‖ ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  have hKv : ∀ ε, Kε ε *ᵥ (gc ε - gc 0) = -((ε : ℂ) • siteTraces (R ε * V * R 0)) := by
    intro ε
    rw [hKmul]
    conv_lhs => arg 1; rw [heq ε]
    abel
  have hvb : ∀ ε : ℝ, |ε| ≤ 1 → ‖gc ε - gc 0‖ ≤ 2 * ρ * β * |ε| := by
    intro ε hε
    have h := hsolve ε hε (gc ε - gc 0)
    rw [hKv, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hβ ε hε) (abs_nonneg ε)) hρ0
    linear_combination 2 * h + 2 * h2
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hε
  have hv0 : Tendsto (fun ε => gc ε - gc 0) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' (hnear.mono fun ε hε => hvb ε hε) ?_
    have h : Tendsto (fun ε : ℝ => 2 * ρ * β * |ε|) (𝓝 0) (𝓝 (2 * ρ * β * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rwa [abs_zero, mul_zero] at h
  have hinv : ∀ {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ), IsUnit B →
      ContinuousAt (fun C : Matrix n n ℂ => C⁻¹) B := by
    intro n _ _ B hB
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 hB
    exact continuousAt_matrix_inv B (hu ▸ NormedRing.inverse_continuousAt u)
  have hpert : Tendsto (fun ε : ℝ => pert S t ((ε : ℂ) • V) (gc ε - gc 0)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × (Λ → ℂ) => pert (M := M) S t ((p.1 : ℂ) • V) p.2 := by
      refine continuous_matrix fun a b => ?_
      simp only [pert_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).sub
        (continuous_const.mul ((continuous_orbDiag_apply S a b).comp continuous_snd))
    have h := (hc.tendsto (0, 0)).comp (tendsto_id.prodMk_nhds hv0)
    have e : pert (M := M) S t (((0 : ℝ) : ℂ) • V) 0 = 0 := by
      have h0 : (orbDiag (cplx S *ᵥ (0 : Λ → ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
        rw [Matrix.mulVec_zero]
        exact Matrix.diagonal_zero
      rw [pert_eq, h0, Complex.ofReal_zero, zero_smul, smul_zero, sub_zero]
    rwa [e] at h
  have hRt : Tendsto R (𝓝 0) (𝓝 (R 0)) := by
    have h := (tendsto_const_nhds (x := A₀)).add hpert
    rw [add_zero] at h
    exact ((hinv A₀ hA₀u).tendsto.comp h).congr fun ε => (hRε ε).symm
  have htr : ∀ {F : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B}, Tendsto F (𝓝 0) (𝓝 B) →
      Tendsto (fun ε => siteTraces (F ε)) (𝓝 0) (𝓝 (siteTraces B)) := by
    intro F B h
    refine tendsto_pi_nhds.2 fun x => ?_
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h (x, a)) (x, a))
  have hbt : Tendsto (fun ε => siteTraces (R ε * V * R 0)) (𝓝 0) (𝓝 (siteTraces (R 0 * V * R 0))) :=
    htr ((hRt.mul tendsto_const_nhds).mul tendsto_const_nhds)
  have h2t : Tendsto (fun ε => twoRes (R ε) (R 0)) (𝓝 0) (𝓝 (twoRes (R 0) (R 0))) := by
    refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_)
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hRt (x, a)) (y, b)).mul tendsto_const_nhds
  have hKt : Tendsto Kε (𝓝 0) (𝓝 (Kε 0)) :=
    tendsto_const_nhds.sub ((h2t.mul tendsto_const_nhds).const_smul τ)
  set v : Λ → ℂ := (Kε 0)⁻¹ *ᵥ (-siteTraces (R 0 * V * R 0)) with hv
  have hq : Tendsto (fun ε : ℝ => ((ε : ℂ))⁻¹ • (gc ε - gc 0)) (𝓝[≠] 0) (𝓝 v) := by
    have h1 : Tendsto (fun ε => (Kε ε)⁻¹ *ᵥ (-siteTraces (R ε * V * R 0))) (𝓝 0) (𝓝 v) := by
      have hc : Continuous fun p : Matrix Λ Λ ℂ × (Λ → ℂ) => p.1 *ᵥ p.2 :=
        continuous_fst.matrix_mulVec continuous_snd
      have h0 : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
      exact (hc.tendsto _).comp (((hinv _ (hKu' 0 h0)).tendsto.comp hKt).prodMk_nhds hbt.neg)
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0
    have hi : (Kε ε)⁻¹ * Kε ε = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hKu' ε hε))
    have e : -siteTraces (R ε * V * R 0) = Kε ε *ᵥ (((ε : ℂ))⁻¹ • (gc ε - gc 0)) := by
      rw [Matrix.mulVec_smul, hKv, smul_neg, smul_smul, inv_mul_cancel₀ hε', one_smul]
    rw [e, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  refine ⟨v, ?_, ?_⟩
  · refine le_of_tendsto hq.norm ?_
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
    have hε' : 0 < |ε| := abs_pos.2 hε0
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ hε', mul_comm |ε|]
    exact hvb ε hε
  · rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun ε : ℝ => -(R ε * pert S t V (((ε : ℂ))⁻¹ • (gc ε - gc 0)) * R 0)) (𝓝[≠] 0)
        (𝓝 (-(R 0 * pert S t V v * R 0))) := by
      have hc : Continuous fun u : Λ → ℂ => pert (M := M) S t V u := by
        refine continuous_matrix fun a b => ?_
        simp only [pert_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_const.sub (continuous_const.mul (continuous_orbDiag_apply S a b))
      exact (((hRt.mono_left nhdsWithin_le_nhds).mul ((hc.tendsto v).comp hq)).mul tendsto_const_nhds).neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0
    have e : pert (M := M) S t ((ε : ℂ) • V) (gc ε - gc 0) =
        (ε : ℂ) • pert S t V (((ε : ℂ))⁻¹ • (gc ε - gc 0)) := by
      have h : (orbDiag (cplx S *ᵥ (((ε : ℂ))⁻¹ • (gc ε - gc 0))) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
          ((ε : ℂ))⁻¹ • orbDiag (cplx S *ᵥ (gc ε - gc 0)) := by
        rw [Matrix.mulVec_smul]
        exact Matrix.diagonal_smul _ _
      rw [pert_eq, pert_eq, h, smul_sub, smul_comm (ε : ℂ) (((1 - t : ℝ) : ℂ)), smul_smul (ε : ℂ), mul_inv_cancel₀ hε',
        one_smul]
    have h1 : -(R ε * pert S t V (((ε : ℂ))⁻¹ • (gc ε - gc 0)) * R 0) = ((ε : ℂ))⁻¹ • (R ε - R 0) := by
      rw [hdR, e, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul, inv_mul_cancel₀ hε', one_smul]
    rw [h1, slope_def_module, sub_zero, ← Complex.ofReal_inv, Complex.coe_smul]
    rfl

end Near

end QD.M8Jump
