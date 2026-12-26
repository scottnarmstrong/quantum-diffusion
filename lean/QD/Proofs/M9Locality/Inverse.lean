module

public import QD.Proofs.M9Locality.Matrices
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Statements.M8.PolyinverseClaim
public import QD.Lib.BlockDecay
public import QD.Lib.PolyInverse
public import QD.Lib.LocalityInverse

/-!
# Lemma 14.10: band approximations of the resolvents and of the inverses

In case (i) the resolvent has range `J⁵` by conjugation with the exponential of a distance, in
case (ii) its tails are assumed; an inverse with `‖Y‖ + ‖Y⁻¹‖ ≤ C` is approximated by a polynomial of degree `O(log n)` of a band
approximation.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of `PolyinverseClaim` for the constants of one `C₁`. -/
def PolyData (C₁ β₀ c' C ε₀ : ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (Y₀ Yb : Matrix σ σ ℂ) (m' : ℕ), 1 ≤ m' →
    IsUnit Y₀ → matOpNorm Y₀ + matOpNorm Y₀⁻¹ ≤ C₁ →
    matOpNorm (Y₀⁻¹ - polyInverse (β₀ : ℂ) m' Y₀) ≤ C * Real.exp (-(c' * m')) ∧
    (matOpNorm (Y₀ - Yb) ≤ ε₀ →
      matOpNorm (Y₀⁻¹ - polyInverse (β₀ : ℂ) m' Yb) ≤ C * (matOpNorm (Y₀ - Yb) + Real.exp (-(c' * m'))))

lemma matOpNorm_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := rfl

/-- The inverse of a banded matrix bounded with its inverse is banded. -/
lemma band_inverse {C₁ β₀ c' C ε₀ B β εY e : ℝ} {m : ℕ} (hP : PolyData C₁ β₀ c' C ε₀) (hC : 0 ≤ C)
    {Y : Matrix Λ Λ ℂ} (hm : 1 ≤ m) (hu : IsUnit Y) (hY : ‖Y‖ + ‖Y⁻¹‖ ≤ C₁) (hβ : 0 ≤ β) (hε : 0 ≤ εY)
    (hcard : (Fintype.card Λ : ℝ) ≤ B) (hsmall : B * εY ≤ ε₀) (hexp : Real.exp (-(c' * m)) ≤ e)
    (hband : Band Subtype.val β εY Y) :
    Band Subtype.val ((2 * m + 1) * β) (C * (B * εY + e)) Y⁻¹ := by
  set Yb : Matrix Λ Λ ℂ := Matrix.of fun x y => if (supDist x.1 y.1 : ℝ) ≤ β then Y x y else 0 with hYb
  have hdiff : ‖Y - Yb‖ ≤ B * εY := by
    refine norm_le_of_bd (fun x y => ?_) hε hcard
    rw [Matrix.sub_apply, hYb, Matrix.of_apply]
    split_ifs with h
    · rwa [sub_self, norm_zero]
    · rw [sub_zero]
      exact hband x y (not_le.1 h)
  have h1 := (hP Λ Y Yb m hm hu hY).2 (hdiff.trans hsmall)
  rw [matOpNorm_eq, matOpNorm_eq] at h1
  have hrng : QD.Lib.Approx.Rng id β Yb := by
    intro x y hxy
    by_contra h
    exact hxy (ite_eq_right h)
  have hp := QD.Lib.PolyInverse.range_polyInverse hβ (β₀ : ℂ) m (QD.Lib.Locality.orbHasRange_toOrb hrng)
  rw [QD.Lib.Locality.toOrb_polyInverse] at hp
  have hp' := QD.Lib.Locality.rng_of_orbHasRange_toOrb hp
  intro x y hxy
  have h0 : polyInverse (β₀ : ℂ) m Yb x y = 0 := by
    by_contra h
    exact not_lt.2 (hp' x y h) hxy
  have h2 := Bd.of_norm (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdiff hexp) hC)) x y
  rwa [Matrix.sub_apply, h0, sub_zero] at h2

/-- Case (ii): the resolvent is banded by the assumed tails. -/
lemma band_tails {r ε : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ∀ x : Λ, ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y) ≤ ε) :
    Band (fun p : Λ × Fin M => p.1.1) r ε G := by
  intro p q hpq
  have h1 : ‖block G p.1 q.1‖ ≤ ε := by
    refine le_trans ?_ (h p.1)
    exact Finset.single_le_sum (f := fun y => matOpNorm (block G p.1 y)) (fun y _ => norm_nonneg _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ q.1, hpq⟩)
  exact (QD.Lib.Walk.norm_entry_le_norm (block G p.1 q.1) p.2 q.2).trans h1

/-- Case (i): the resolvent of a range-one input of moderate norm is banded. -/
lemma band_combes (hE : QD.M7aExpConjClaim.Stmt) : ∃ cE : ℝ, 0 < cE ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    IsRangeOne H → ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ), IsUnit (shiftedArg H S s z g) →
    ∀ a b r : ℝ, 0 ≤ a → 0 < b → ‖H‖ ≤ a → ‖shiftedResolvent H S s z g‖ ≤ b →
    Band (fun p : Λ × Fin M => p.1.1) r (2 * b * Real.exp (-(cE * r) / (1 + 2 * a * b)))
      (shiftedResolvent H S s z g) := by
  obtain ⟨cE, hcE, hE⟩ := hE
  refine ⟨cE, hcE, fun Λ M H hH S s z g hu a b r ha hb hHn hG p q hpq => ?_⟩
  have hoff : ‖H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0‖ ≤ 2 * a := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hHn (QD.Lib.BlockDecay.norm_blockDiagonal_le H ha hHn))
  have h1 := QD.Lib.BlockDecay.exp_block_le hE hH S s z g hu (mul_nonneg zero_le_two ha) hb hoff hG p.1 q.1
  refine (QD.Lib.Walk.norm_entry_le_norm (block (shiftedResolvent H S s z g) p.1 q.1) p.2 q.2).trans (h1.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left hpq.le hcE.le

end QD.M9Locality
