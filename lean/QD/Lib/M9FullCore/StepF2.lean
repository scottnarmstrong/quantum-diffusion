module

public import QD.Lib.M9FullCore.StepF

/-!
# Lemma 14.20: the asymmetry of the transfer matrix of the cube from those of subcubes (Step 3)

proof of Lemma 14.20, assembled for one cube and its subcubes at the common positive parameter `z₀`: every cube
(the full cube and each subcube) brings its two-resolvent matrix `X' = 𝒳(G', G'^*)` at `z₀`, the bounds `‖τX'‖ ≤ a`,
`‖(1 + τX'(1 - S))⁻¹‖ ≤ b`, the block tails `tl` of `G'` beyond `r`, and the conclusion of `PolyinverseClaim` for the truncation
`X'_b` of `X'` at `r` (`hpoly`, with one `β, m` for all cubes). Each site `x` has a subcube in which the rows of `G'` agree with
those of the cube up to `η` on a ball about `x` (Lemma 6.17) and the walk matrices agree on a slightly larger ball.
`norm_transfer_asym_of_sub`: `‖𝓕 - 𝓕ᵗ‖` for a matrix `𝓕` within `δ₁` of the transfer of the cube at `z₀`, from the
asymmetries `e₀` of the transfers of the subcubes at `z₀`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The truncation error of `τX'` from the block tails. -/
lemma norm_tau_trunc_sub_le (hM : 1 ≤ M) (τ : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {r tl Gb : ℝ}
    (htl : BlockTailsAtMost r tl G) (htl0 : 0 ≤ tl) (hG : ‖G‖ ≤ Gb) :
    ‖(τ : ℂ) • (twoRes G Gᴴ - trunc r (twoRes G Gᴴ))‖ ≤ ‖(τ : ℂ)‖ * (Gb * tl) := by
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_twoRes_sub_trunc_le hM G Gᴴ htl htl0).trans ?_) (norm_nonneg _)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right hG htl0

lemma norm_tau_trunc_le (τ : ℝ) {X Xb : Matrix Λ Λ ℂ} {a t : ℝ} (ha : ‖(τ : ℂ) • X‖ ≤ a)
    (ht : ‖(τ : ℂ) • (X - Xb)‖ ≤ t) : ‖(τ : ℂ) • Xb‖ ≤ a + t := by
  have e : (τ : ℂ) • Xb = (τ : ℂ) • X - (τ : ℂ) • (X - Xb) := by rw [smul_sub]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ha ht)

lemma norm_matY_le {Sc Xb : Matrix Λ Λ ℂ} (τ : ℝ) {u : ℝ} (hS : ‖1 - Sc‖ ≤ 2) (hu : ‖(τ : ℂ) • Xb‖ ≤ u) :
    ‖matY Sc τ Xb‖ ≤ 1 + 2 * u := by
  rw [matY, ← Matrix.smul_mul]
  refine (norm_add_le _ _).trans (add_le_add norm_one_le ((norm_mul_le _ _).trans ?_))
  nlinarith [norm_nonneg ((τ : ℂ) • Xb), norm_nonneg (1 - Sc)]

lemma norm_polyInverse_le_of {Y P : Matrix Λ Λ ℂ} {b d : ℝ} (hb : ‖Y⁻¹‖ ≤ b) (hd : ‖Y⁻¹ - P‖ ≤ d) :
    ‖P‖ ≤ b + d := by
  have e : P = Y⁻¹ - (Y⁻¹ - P) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add hb hd)

/-- The error of `PolyinverseClaim` for the truncated matrix. -/
lemma poly_err_le {S : Matrix Λ Λ ℝ} (τ : ℝ) (β : ℂ) (m : ℕ) {X Xb : Matrix Λ Λ ℂ} {C c' t : ℝ} (hC : 0 ≤ C)
    (hS : ‖1 - cplx S‖ ≤ 2) (ht : ‖(τ : ℂ) • (X - Xb)‖ ≤ t)
    (hpoly : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ - QD.polyInverse β m (matY (cplx S) τ Xb)‖ ≤
      C * (‖(1 + (τ : ℂ) • (X * (1 - cplx S))) - matY (cplx S) τ Xb‖ + Real.exp (-(c' * m)))) :
    ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ - QD.polyInverse β m (matY (cplx S) τ Xb)‖ ≤
      C * (2 * t + Real.exp (-(c' * m))) := by
  refine hpoly.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
  exact (norm_matY_sub_le S τ X Xb).trans (by nlinarith [norm_nonneg ((τ : ℂ) • (X - Xb)), norm_nonneg (1 - cplx S)])

/-- The agreement of the walk matrices on a ball inside the subcube, in the form `Agr`. -/
lemma agr_walk (h : Λ₂ ⊆ Λ) (c : Cond) (x : Fin 3 → ℤ) {ρ : ℝ}
    (hin : ∀ y ∈ Λ, (supDist y x : ℝ) ≤ ρ + 1 → y ∈ Λ₂) :
    Agr h x ρ 0 (cplx (walkMatrix c Λ)) (cplx (walkMatrix c Λ₂)) := by
  unfold Agr
  rw [cut_cplx_walk_sub h c x hin, norm_zero]

/-- **Local agreement of the banded transfers** of the cube and of a subcube about a site. -/
lemma agr_transferL_local (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (c : Cond) (τ : ℝ) (β : ℂ) (m : ℕ) {r ρ η y p tX Gb : ℝ}
    (hr : 0 ≤ r) (hy : 0 ≤ y) (hη : 0 ≤ η) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG₁ : ‖G₁‖ ≤ Gb)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (x : Fin 3 → ℤ)
    (hS₁n : ‖1 - cplx (walkMatrix c Λ)‖ ≤ 2)
    (hYn : ‖matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G₁ G₁ᴴ))‖ ≤ y)
    (hY₂n : ‖matY (cplx (walkMatrix c Λ₂)) τ (trunc r (twoRes G₂ G₂ᴴ))‖ ≤ y)
    (hPn : ‖QD.polyInverse β m (matY (cplx (walkMatrix c Λ₂)) τ (trunc r (twoRes G₂ G₂ᴴ)))‖ ≤ p)
    (htX : ‖(τ : ℂ) • trunc r (twoRes G₁ G₁ᴴ)‖ ≤ tX)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ ρ + (2 * m + 1) * (r + 1) + r + 1 → w ∈ Λ₂)
    (hrow : ∀ w : Λ, w.1 ∈ ball x (ρ + (2 * m + 1) * (r + 1)) →
      ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η) :
    Agr h x ρ (‖β‖ * (m * ((1 + ‖β‖ * y ^ 2) ^ m * (2 * m * ‖β‖ * y ^ 2 + 1) *
        (‖(τ : ℂ)‖ * (Λ.card * (η * (2 * Gb + η)) * 2)))) * tX +
        p * (‖(τ : ℂ)‖ * (Λ.card * (η * (2 * Gb + η)))))
      (transferL (cplx (walkMatrix c Λ)) τ β m (trunc r (twoRes G₁ G₁ᴴ)))
      (transferL (cplx (walkMatrix c Λ₂)) τ β m (trunc r (twoRes G₂ G₂ᴴ))) := by
  have hm : (0 : ℝ) ≤ (2 * m + 1) * (r + 1) := by positivity
  have hX := (agr_trunc_twoRes hM h G₁ G₂ x (ρ + (2 * m + 1) * (r + 1)) r hη hrow).mono
    (show (Λ.card : ℝ) * (η * (2 * ‖G₁‖ + η)) ≤ Λ.card * (η * (2 * Gb + η)) from
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hη) (Nat.cast_nonneg _))
  have hS := agr_walk h c x (ρ := ρ + (2 * m + 1) * (r + 1) + r) hin
  have hR : ∀ w : Λ, w.1 ∈ ball x (ρ + (2 * m + 1) * (r + 1) + r) → w.1 ∈ Λ₂ :=
    fun w hw => hin w.1 w.2 (by have := mem_ball.1 hw; linarith)
  have hA := Agr.transferL hr hy τ β m (QD.Lib.M9FullCore.rng_cplx_walk c Λ) (QD.Lib.M9FullCore.rng_cplx_walk c Λ₂)
    (rng_trunc r _) (rng_trunc r _) le_rfl hS₁n hYn hY₂n hPn htX hR hX hS
  refine hA.mono (le_of_eq ?_)
  ring

/-- The error of the banded transfer (`norm_transfer_sub_transferL_of_poly`). -/
noncomputable def bandErr (C c' t a b : ℝ) (m : ℕ) : ℝ :=
  C * (2 * t + Real.exp (-(c' * m))) * (a + t) + b * t

/-- The agreement error of the banded transfers (`agr_transferL_local`) with `y = 1 + 2(a + t)`,
`p = b + C(2t + e^{-c'm})`, `t_X = a + t` and `η_X = |Λ| η (2G_b + η)`. -/
noncomputable def agrErr (β : ℂ) (m : ℕ) (C c' t a b τn ηX : ℝ) : ℝ :=
  ‖β‖ * (m * ((1 + ‖β‖ * (1 + 2 * (a + t)) ^ 2) ^ m * (2 * m * ‖β‖ * (1 + 2 * (a + t)) ^ 2 + 1) *
    (τn * (ηX * 2)))) * (a + t) + (b + C * (2 * t + Real.exp (-(c' * m)))) * (τn * ηX)

/-- The data of the banded transfer on one cube at the common parameter: `‖G'‖ ≤ G_b`, the block tails `tl` of `G'` beyond
`r`, `‖τX'‖ ≤ a`, `‖(1 + τX'(1 - S))⁻¹‖ ≤ b`, and the conclusion of `PolyinverseClaim` for the truncation of `X'` at `r`.
-/
def CubeBand (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (τ : ℝ) (β : ℂ) (m : ℕ) (r a b C c' tl Gb : ℝ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ‖G‖ ≤ Gb ∧ BlockTailsAtMost r tl G ∧ ‖(τ : ℂ) • twoRes G Gᴴ‖ ≤ a ∧
    ‖(1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ))))⁻¹‖ ≤ b ∧
    ‖(1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ))))⁻¹ -
        QD.polyInverse β m (matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ)))‖ ≤
      C * (‖(1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ)))) -
        matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ))‖ + Real.exp (-(c' * m)))

namespace CubeBand

variable {c : Cond} {τ : ℝ} {β : ℂ} {m : ℕ} {r a b C c' tl Gb : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma trunc_err (hM : 1 ≤ M) (hB : CubeBand c Λ τ β m r a b C c' tl Gb G) (htl : 0 ≤ tl) :
    ‖(τ : ℂ) • (twoRes G Gᴴ - trunc r (twoRes G Gᴴ))‖ ≤ ‖(τ : ℂ)‖ * (Gb * tl) :=
  norm_tau_trunc_sub_le hM τ G hB.2.1 htl hB.1

/-- The banded transfer approximates the transfer. -/
lemma band (hM : 1 ≤ M) (hB : CubeBand c Λ τ β m r a b C c' tl Gb G) (hC : 0 ≤ C) (htl : 0 ≤ tl)
    (hS : ‖1 - cplx (walkMatrix c Λ)‖ ≤ 2) :
    ‖transfer (walkMatrix c Λ) τ (twoRes G Gᴴ) - transferL (cplx (walkMatrix c Λ)) τ β m (trunc r (twoRes G Gᴴ))‖ ≤
      bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m :=
  norm_transfer_sub_transferL_of_poly (walkMatrix c Λ) τ β m _ _ hC hS (hB.trunc_err hM htl) hB.2.2.1 hB.2.2.2.1
    hB.2.2.2.2

lemma tX (hM : 1 ≤ M) (hB : CubeBand c Λ τ β m r a b C c' tl Gb G) (htl : 0 ≤ tl) :
    ‖(τ : ℂ) • trunc r (twoRes G Gᴴ)‖ ≤ a + ‖(τ : ℂ)‖ * (Gb * tl) :=
  norm_tau_trunc_le τ hB.2.2.1 (hB.trunc_err hM htl)

lemma matY_le (hM : 1 ≤ M) (hB : CubeBand c Λ τ β m r a b C c' tl Gb G) (htl : 0 ≤ tl)
    (hS : ‖1 - cplx (walkMatrix c Λ)‖ ≤ 2) :
    ‖matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ))‖ ≤ 1 + 2 * (a + ‖(τ : ℂ)‖ * (Gb * tl)) :=
  norm_matY_le τ hS (hB.tX hM htl)

lemma poly_le (hM : 1 ≤ M) (hB : CubeBand c Λ τ β m r a b C c' tl Gb G) (hC : 0 ≤ C) (htl : 0 ≤ tl)
    (hS : ‖1 - cplx (walkMatrix c Λ)‖ ≤ 2) :
    ‖QD.polyInverse β m (matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ)))‖ ≤
      b + C * (2 * (‖(τ : ℂ)‖ * (Gb * tl)) + Real.exp (-(c' * m))) :=
  norm_polyInverse_le_of hB.2.2.2.1 (poly_err_le τ β m hC hS (hB.trunc_err hM htl) hB.2.2.2.2)

end CubeBand

/-- **Agreement of the banded transfers of a cube and a subcube about a site.** -/
lemma agr_band (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (c : Cond) (τ : ℝ) (β : ℂ) (m : ℕ) {r a b C c' tl Gb η ρ : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hC : 0 ≤ C) (htl : 0 ≤ tl) (hη : 0 ≤ η)
    (hS : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2)
    {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (hB₁ : CubeBand c Λ τ β m r a b C c' tl Gb G₁) (hB₂ : CubeBand c Λ₂ τ β m r a b C c' tl Gb G₂) (x : Fin 3 → ℤ)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ ρ + (2 * m + 1) * (r + 1) + r + 1 → w ∈ Λ₂)
    (hrow : ∀ w : Λ, w.1 ∈ ball x (ρ + (2 * m + 1) * (r + 1)) → ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η) :
    Agr h x ρ (agrErr β m C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b ‖(τ : ℂ)‖ (Λ.card * (η * (2 * Gb + η))))
      (transferL (cplx (walkMatrix c Λ)) τ β m (trunc r (twoRes G₁ G₁ᴴ)))
      (transferL (cplx (walkMatrix c Λ₂)) τ β m (trunc r (twoRes G₂ G₂ᴴ))) := by
  have hy : (0 : ℝ) ≤ 1 + 2 * (a + ‖(τ : ℂ)‖ * (Gb * tl)) := by
    have : 0 ≤ Gb := (norm_nonneg _).trans hB₁.1
    positivity
  have hA := agr_transferL_local hM h c τ β m hr hy hη G₁ hB₁.1 G₂ x (hS Λ) (hB₁.matY_le hM htl (hS Λ))
    (hB₂.matY_le hM htl (hS Λ₂)) (hB₂.poly_le hM hC htl (hS Λ₂)) (hB₁.tX hM htl) hin hrow
  refine hA.mono (le_of_eq ?_)
  unfold agrErr
  ring

lemma bandErr_nonneg {C c' t a b : ℝ} (m : ℕ) (hC : 0 ≤ C) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bandErr C c' t a b m := by
  unfold bandErr
  have := Real.exp_pos (-(c' * m))
  positivity

lemma agrErr_nonneg (β : ℂ) (m : ℕ) {C c' t a b τn ηX : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hτ : 0 ≤ τn) (hηX : 0 ≤ ηX) : 0 ≤ agrErr β m C c' t a b τn ηX := by
  unfold agrErr
  have := Real.exp_pos (-(c' * m))
  positivity

/-- **The asymmetry of the transfer matrix of the cube from those of subcubes** (proof of Lemma 14.20). -/
theorem norm_transfer_asym_of_sub (hM : 1 ≤ M) (c : Cond) (τ : ℝ) (β : ℂ) (m : ℕ) (a₀ : Fin 3 → ℤ) {L : ℕ}
    (hL : 0 < L) {r a b C c' tl Gb η e₀ δ₁ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hC : 0 ≤ C) (htl : 0 ≤ tl) (hη : 0 ≤ η)
    (he₀ : 0 ≤ e₀) (hRL : (2 * m + 1) * (r + 1) + r ≤ L)
    (hS : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2)
    (F : Matrix Λ Λ ℂ) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hδ₁ : ‖F - transfer (walkMatrix c Λ) τ (twoRes G₁ G₁ᴴ)‖ ≤ δ₁)
    (hB₁ : CubeBand c Λ τ β m r a b C c' tl Gb G₁)
    (hloc : ∀ x : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (_ : Λ₂ ⊆ Λ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
      CubeBand c Λ₂ τ β m r a b C c' tl Gb G₂ ∧
      ‖transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ) - (transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ))ᵀ‖ ≤ e₀ ∧
      (∀ w ∈ Λ, (supDist w x.1 : ℝ) ≤ (L + ((2 * m + 1) * (r + 1) + r)) + (2 * m + 1) * (r + 1) + r + 1 → w ∈ Λ₂) ∧
      ∀ w : Λ, w.1 ∈ ball x.1 ((L + ((2 * m + 1) * (r + 1) + r)) + (2 * m + 1) * (r + 1)) →
        ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η) :
    ‖F - Fᵀ‖ ≤ 2 * (δ₁ + bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m) +
      √27 * ((2 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m + e₀) +
        Λ.card * (2 * agrErr β m C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b ‖(τ : ℂ)‖ (Λ.card * (η * (2 * Gb + η))))) := by
  have hGb : 0 ≤ Gb := (norm_nonneg _).trans hB₁.1
  have hb : 0 ≤ b := (norm_nonneg _).trans hB₁.2.2.2.1
  have ht0 : 0 ≤ ‖(τ : ℂ)‖ * (Gb * tl) := by positivity
  have hFL := rng_transferL hr (QD.Lib.M9FullCore.rng_cplx_walk c Λ) (rng_trunc r (twoRes G₁ G₁ᴴ)) τ β m
  refine norm_transfer_asym_le F _ _ a₀ hL hRL (by linarith [bandErr_nonneg (c' := c') m hC ht0 ha hb])
    (agrErr_nonneg (c' := c') β m hC ht0 ha hb (norm_nonneg _) (by positivity)) hFL hδ₁ (hB₁.band hM hC htl (hS Λ))
    fun x => ?_
  obtain ⟨Λ₂, h, G₂, hB₂, hasym, hin, hrow⟩ := hloc x
  refine ⟨Λ₂, h, transferL (cplx (walkMatrix c Λ₂)) τ β m (trunc r (twoRes G₂ G₂ᴴ)),
    rng_transferL hr (QD.Lib.M9FullCore.rng_cplx_walk c Λ₂) (rng_trunc r _) τ β m, ?_,
    agr_band hM h c τ β m hr ha hC htl hη hS hB₁ hB₂ x.1 hin hrow⟩
  have := norm_asym_le_of_near (transferL (cplx (walkMatrix c Λ₂)) τ β m (trunc r (twoRes G₂ G₂ᴴ)))
    (transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ))
  have h5 := hB₂.band hM hC htl (hS Λ₂)
  rw [norm_sub_rev] at h5
  linarith

end QD.Lib.M9FullCore
