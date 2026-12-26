module

public import QD.Proofs.M8Distances.Band
public import QD.Proofs.M8Distances.Jump
public import QD.Proofs.M8Distances.Localize

/-!
# Lemma 13.8: the band bound along the insertion segment

`M3LocderivClaim` needs band approximations of the resolvent at every point `u ∈ [0, 1]` of the insertion segment
`H_u = H + uỸ'` (`farSum_groups_le`). The stop clauses give them only at `u = 0` (`band_of_stopClauses`). Along the
segment, the change clause of (13.17) (the input `QD.M8Jump.Stmt`: for every retained order `k ∈ ordersUpTo (q_max - 3)`,
`‖P_x (∂G)^{(k)} P_y‖ ≤ ℓ_in^{-1000}`) at the order `q_* eᵢ` is the block test of `band_of_test` for the change `∂G = G_u - G`, so
its far blocks are `≤ ℓ_in^{-10⁻⁸q_*}` too (`block_far_of_change`). Hence:
* `segment_far_block_le`: the far blocks of `G_u` and `G_u^*` are `≤ 2ℓ_in^{-10⁻⁸q_*}`;
* `segment_bandApprox`: `G_u` and `G_u^*` have block-sum band approximations at width `h̃ℓ_in^{3·10⁻⁸}` with error
  `2|Λ|ℓ_in^{-10⁻⁸q_*}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The order `q eᵢ` is retained at every top order `Q ≥ q`. -/
lemma single_mem_ordersUpTo (i : Fin 3) {q Q : ℕ} (h : q ≤ Q) : (Pi.single i q : Fin 3 → ℕ) ∈ M8.ordersUpTo Q := by
  simp only [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, multiIndexAbs_single]
  refine ⟨fun j => ?_, h⟩
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same]
    omega
  · simp only [Pi.single_eq_of_ne hj]
    omega

/-- **Far blocks of the change along the segment**: the change clause of (13.17) at the order `q_* eᵢ` is the block test. -/
lemma block_far_of_change {dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht : ℝ} {qs Q : ℕ} (hL : 1 < L) (hht : 0 < ht)
    (hq : qs ≤ Q)
    (h : ∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ,
      matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k dG * siteProj M y) ≤ L ^ (-1000 : ℝ))
    (i : Fin 3) {x y : Λ} (hfar : ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)|) :
    ‖block dG x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qs) := by
  have h1 : L ^ (-1000 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  refine band_of_test hL.le hht le_rfl i ?_ hfar
  exact ((QD.Lib.M8DistShared.norm_block_le_siteProj _ x y).trans (h _ (single_mem_ordersUpTo i hq) x y)).trans_lt h1

/-- The block of `Zᴴ` at `(x, y)` is the adjoint of the block of `Z` at `(y, x)`. -/
lemma block_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block Zᴴ x y = (block Z y x)ᴴ := by
  funext a b
  simp [block, Matrix.conjTranspose_apply]

lemma norm_block_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ‖block Zᴴ x y‖ = ‖block Z y x‖ := by
  rw [block_conjTranspose, Matrix.l2_opNorm_conjTranspose]

lemma block_add (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (Z + Z') x y = block Z x y + block Z' x y := by
  funext a b
  rfl

/-- **The far blocks along the insertion segment**: `G_u` and `G_u^*` have far blocks `≤ 2ℓ_in^{-10⁻⁸q_*}` when `G` and `G^*` do
and the change `G_u - G` satisfies the change clause of (13.17). -/
theorem segment_far_block_le {G Gu : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht : ℝ} {qs Q : ℕ} (hL : 1 < L) (hht : 0 < ht)
    (hq : qs ≤ Q)
    (hG : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qs))
    (hch : ∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ,
      matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k (Gu - G) * siteProj M y) ≤
        L ^ (-1000 : ℝ)) :
    ∀ G' ∈ ({Gu, Guᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ 2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs) := by
  have hGu : Gu = G + (Gu - G) := by abel
  have key : ∀ (i : Fin 3) (x y : Λ), ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
      ‖block Gu x y‖ ≤ 2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs) := fun i x y hfar => by
    rw [hGu, block_add, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hG G (Set.mem_insert _ _) i x y hfar)
      (block_far_of_change hL hht hq hch i hfar))
  intro G' hG' i x y hfar
  rcases hG' with rfl | hG'
  · exact key i x y hfar
  · rw [Set.mem_singleton_iff] at hG'
    subst hG'
    rw [norm_block_conjTranspose]
    refine key i y x ?_
    rwa [← Int.cast_abs, ← neg_sub, abs_neg, Int.cast_abs]

/-- **Band approximations along the insertion segment** (the hypothesis of `M3LocderivClaim` at each `u`).
-/
theorem segment_bandApprox {G Gu : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht : ℝ} {qs Q : ℕ} (hL : 1 < L) (hht : 0 < ht)
    (hq : qs ≤ Q)
    (hG : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qs))
    (hch : ∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ,
      matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k (Gu - G) * siteProj M y) ≤
        L ^ (-1000 : ℝ)) :
    ∀ G' ∈ ({Gu, Guᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      M3.HasBlockSumBandApprox (ht * L ^ (3 / 10 ^ 8 : ℝ)) (Fintype.card Λ * (2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs))) G' :=
  fun G' hG' => hasBlockSumBandApprox_of_coord (by positivity)
    (segment_far_block_le hL hht hq hG hch G' hG')

end QD.M8Distances
