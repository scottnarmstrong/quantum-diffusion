module

public import QD.Defs.M10.Strip
public import QD.Proofs.PPositivity.Matrix
public import QD.Lib.BoundaryLevels
public import QD.Lib.ImPartPerturb
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 15.3, Step 1: the positivity assertions on one path

From the facts of `BoundaryAsClaim` (limits of all blocks; `Ω_j(x)` and (15.10) for all large `j`): the diagonal bound at a level
`J` gives positivity of every diagonal block; on a family of `⌊J^{10}⌋` separated sites, (15.8) at `J` and (15.10)
at `J^B` bound the off-diagonal blocks by `(2+C)J^{-25}`, and Schur's test concludes.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.PPositivity

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {I' : Set ℝ} {B ν₀ Cs C : ℝ}

/-- The sizes used in Step 1. -/
@[expose] def PositiveSize (ν₀ C J : ℝ) : Prop :=
  C * J ^ (-(1 / 4 : ℝ)) ≤ (1 / 4) * J ^ (-ν₀) ∧ 4 * (2 + C) < J

lemma eventually_positiveSize {ν₀ : ℝ} (hν : ν₀ < 1 / 4) (C : ℝ) : ∀ᶠ J : ℝ in atTop, PositiveSize ν₀ C J := by
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 - ν₀ by linarith only [hν])).eventually_ge_atTop (4 * C)
  filter_upwards [h1, eventually_gt_atTop (4 * (2 + C)), eventually_gt_atTop (0 : ℝ)] with J h1 h2 h0
  refine ⟨?_, h2⟩
  have e : J ^ (1 / 4 - ν₀) * J ^ (-(1 / 4 : ℝ)) = J ^ (-ν₀) := by
    rw [← Real.rpow_add h0]
    ring_nf
  have h := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le (-(1 / 4 : ℝ)))
  rw [e] at h
  linarith only [h]

/-- The facts of one level `J` about a source: `Ω_j(x)` and (15.10) down to zero. -/
@[expose] def LevelFacts (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (I' : Set ℝ) (B ν₀ C J : ℝ) (x : Site) : Prop :=
  StripBounds Φ I' B ν₀ C J x ∧
    ∀ E ∈ I', ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
      (∀ η : ℝ, 0 < η → η ≤ etaOf J →
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x' -
          latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) y x') ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' y -
          latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x' y) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
      (∀ Bc, IsBoundaryBlock Φ E y x' Bc → matOpNorm (Bc -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) y x') ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
      (∀ Br, IsBoundaryBlock Φ E x' y Br → matOpNorm (Br -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x' y) ≤ C * J ^ (-(1 / 4 : ℝ)))

lemma etaOf_pow_le {B J : ℝ} (hB : 1 ≤ B) (hJ : 1 ≤ J) : etaOf (J ^ B) ≤ etaOf J := by
  refine Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hJ) ?_ (by norm_num)
  exact (Real.rpow_one J).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ hB)

lemma self_mem_boxAround (x : Site) {R : ℝ} (hR : 0 ≤ R) : x ∈ boxAround x R := by
  have h : supDist x x = 0 := by simp [supDist]
  change (supDist x x : ℝ) ≤ R
  rwa [h, Nat.cast_zero]

/-- The boundary value of a diagonal block about a source of `𝒜_J(x)` is bounded below by `¼J^{-ν₀}`. -/
lemma diagonal_lower {J : ℝ} {x x' : Site} (hB : 1 ≤ B) (hJ : 1 ≤ J) (hsize : PositiveSize ν₀ C J)
    (h : LevelFacts Φ I' B ν₀ C J x) {E : ℝ} (hE : E ∈ I') (hx' : x' ∈ boxAround x (J ^ (120 : ℝ)))
    {Bxx : Matrix (Fin M) (Fin M) ℂ} (hBxx : IsBoundaryBlock Φ E x' x' Bxx) :
    (matImPart Bxx - (((1 / 4 : ℝ) * J ^ (-ν₀) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hs := (h.1 E hE (etaOf J) (etaOf_pow_le hB hJ) le_rfl x' hx' x').2.2.2.2.1
  have hsum := (h.2 E hE x' hx' x').2.1 Bxx hBxx
  refine QD.Lib.ImPartPerturb.posSemidef_imPart_perturb (e := (1 / 4 : ℝ) * J ^ (-ν₀))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hJ0 _)) hs (hsum.trans hsize.1) (le_of_eq (by ring))

/-- **The positivity assertions of Proposition 15.3 on one path**. -/
lemma positive_of (hB : 200 ≤ B) (hν : ν₀ < 1 / 4) (hC : 0 ≤ C)
    (hsize : ∀ j, PositiveSize ν₀ C (lengthJ M B j))
    (hlim : ∀ x y : Site, ∀ E ∈ I', ∃ L, IsBoundaryBlock Φ E x y L)
    (hlev : ∀ x : Site, ∀ᶠ j in atTop, LevelFacts Φ I' B ν₀ C (lengthJ M B j) x) :
    (∀ x : Site, ∀ E ∈ I', (∃ Bxx, IsBoundaryBlock Φ E x x Bxx) ∧
        ∀ Bxx, IsBoundaryBlock Φ E x x Bxx → (matImPart Bxx).PosDef) ∧
      ∀ᶠ j in atTop,
        let J := lengthJ M B j
        ∀ E ∈ I', ∀ S : Finset Site, S.card = ⌊J ^ (10 : ℝ)⌋₊ →
          (∀ x ∈ S, (supDist x 0 : ℝ) ≤ J ^ (120 : ℝ)) →
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → J ^ (100 : ℝ) ≤ (supDist x y : ℝ)) →
          (∃ A, IsImBoundaryMatrix Φ E S A) ∧ ∀ A, IsImBoundaryMatrix Φ E S A → A.PosDef := by
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  obtain ⟨hmono, h1⟩ := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1
  have h0 : ∀ j, 0 < lengthJ M B j := fun j => one_pos.trans_le (h1 j)
  have hpos : ∀ j, (0 : ℝ) < (1 / 4) * lengthJ M B j ^ (-ν₀) := fun j =>
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (h0 j) _)
  refine ⟨fun x E hE => ⟨hlim x x E hE, fun Bxx hBxx => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := (hlev x).exists
    exact posDef_of_sub (hpos j) (diagonal_lower hB1 (h1 j) (hsize j) hj hE
      (self_mem_boxAround x (Real.rpow_nonneg (h0 j).le _)) hBxx)
  filter_upwards [hlev 0, (tendsto_add_atTop_nat 1).eventually (hlev 0)] with j hj hj1
  intro J E hE S hS hbox hsep
  have hJ : 1 ≤ J := h1 j
  have hJ0 : 0 < J := h0 j
  have hex : ∀ s t : S, ∃ L, IsBoundaryBlock Φ E s.1 t.1 L := fun s t => hlim s.1 t.1 E hE
  choose Bf hBf using hex
  refine ⟨⟨_, Bf, hBf, rfl⟩, fun A hA => ?_⟩
  obtain ⟨B', hB', rfl⟩ := hA
  have hmem : ∀ s : S, s.1 ∈ boxAround 0 (J ^ (120 : ℝ)) := fun s => hbox s.1 s.2
  have hmem1 : ∀ s : S, s.1 ∈ boxAround 0 (lengthJ M B (j + 1) ^ (120 : ℝ)) := fun s =>
    le_trans (α := ℝ) (hmem s) (Real.rpow_le_rpow hJ0.le (hmono (Nat.le_succ j)) (by norm_num))
  refine posDef_imBoundaryMatrix B' (β := (2 + C) * J ^ (-25 : ℝ))
    (mul_nonneg (add_nonneg zero_le_two hC) (Real.rpow_nonneg hJ0.le _))
    (fun s => diagonal_lower hB1 hJ (hsize j) hj hE (hmem s) (hB' s s)) (fun s t hst => ?_) ?_
  · have hne : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
    have hsp := ((hj.1 E hE (etaOf J) (etaOf_pow_le hB1 hJ) le_rfl t.1 (hmem t) s.1).2.2.2.2.2
      (hsep s.1 s.2 t.1 t.2 hne)).1
    have hsum := (hj1.2 E hE t.1 (hmem1 t) s.1).2.1 (B' s t) (hB' s t)
    have hsum' : ‖B' s t - latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) s.1 t.1‖ ≤
        C * (J ^ B) ^ (-(1 / 4 : ℝ)) := hsum
    have htail : (J ^ B) ^ (-(1 / 4 : ℝ)) ≤ J ^ (-25 : ℝ) := by
      rw [← Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hB])
    have hsp' : ‖latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) s.1 t.1‖ ≤
        2 * J ^ (-25 : ℝ) := hsp
    have h := norm_le_norm_add_norm_sub' (B' s t)
      (latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) s.1 t.1)
    refine h.trans ((add_le_add hsp' (hsum'.trans (mul_le_mul_of_nonneg_left htail hC))).trans_eq ?_)
    ring
  · have hcard : (S.card : ℝ) ≤ J ^ (10 : ℝ) := hS ▸ Nat.floor_le (Real.rpow_nonneg hJ0.le _)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcard
      (mul_nonneg (add_nonneg zero_le_two hC) (Real.rpow_nonneg hJ0.le _))) ?_
    have e1 : J ^ (-25 : ℝ) * J ^ (10 : ℝ) = J ^ (-15 : ℝ) := by
      rw [← Real.rpow_add hJ0]
      norm_num
    have e2 : J ^ (15 - ν₀) * J ^ (-15 : ℝ) = J ^ (-ν₀) := by
      rw [← Real.rpow_add hJ0]
      ring_nf
    have hJJ : J ≤ J ^ (15 - ν₀) :=
      (Real.rpow_one J).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν]))
    have h := mul_lt_mul_of_pos_right ((hsize j).2.trans_le hJJ) (Real.rpow_pos_of_pos hJ0 (-15 : ℝ))
    rw [e2] at h
    rw [mul_assoc, e1]
    linarith only [h]

end QD.PPositivity
