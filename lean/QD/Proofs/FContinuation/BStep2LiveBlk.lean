module

public import QD.Proofs.FContinuation.BStep2Box
public import QD.Proofs.FContinuation.BStep2Loc

/-!
# Proposition 11.5, Step 2: the relative norm of a sum over the blocks of the cube

proof of Proposition 11.5 ("Partition `Λ` into boxes with sides comparable to `n'` ... The first part has bounded
overlap and Proposition 6.10 gives the bound ... up to these tails"). The groups of roots are the blocks of side
`L` met by the cube (`Blocks`, a root goes to the block of its site, `blockOf`); the block `k` enlarged by `R₁` and by `R₂` are the
boxes `U₁ k`, `U₂ k` of `relNorm_sum_boxes`, anchored at a site of the block (`blockAnchor`); `U₂ k` has `(L + 2R₂)³` sites
(`card_blockBox`). For matrices `Y k` with zero sums, norm at most `β`, and entries at most `δ₁` in `(U₂ k × U₂ k) ∖ (U₁ k × U₁ k)`
and `δ₂` off `U₂ k × U₂ k`, `relNorm_blocks` bounds the relative norm of their sum by `step2Bound`, in which `δ₁` is multiplied
only by the block-local count `(L + 2R₂)⁶`.
-/

@[expose] public section

open Set
open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The blocks of side `L` (offset `o`) met by `Λ`. -/
abbrev Blocks (Λ : Finset (Fin 3 → ℤ)) (o : Fin 3 → ℤ) (L : ℕ) : Type :=
  ↥(Λ.image (blockIdx o L))

/-- The block of a root: that of its site. -/
def blockOf (o : Fin 3 → ℤ) (L : ℕ) (r : Root Λ) : Blocks Λ o L :=
  ⟨blockIdx o L (Root.site r).1, Finset.mem_image_of_mem _ (Root.site r).2⟩

/-- A site of `Λ` in the block `k`. -/
noncomputable def blockAnchor {o : Fin 3 → ℤ} {L : ℕ} (k : Blocks Λ o L) : Λ :=
  ⟨(Finset.mem_image.1 k.2).choose, (Finset.mem_image.1 k.2).choose_spec.1⟩

lemma blockIdx_blockAnchor {o : Fin 3 → ℤ} {L : ℕ} (k : Blocks Λ o L) : blockIdx o L (blockAnchor k).1 = k.1 :=
  (Finset.mem_image.1 k.2).choose_spec.2

lemma card_blocks_le (o : Fin 3 → ℤ) (L : ℕ) : Fintype.card (Blocks Λ o L) ≤ Fintype.card Λ := by
  rw [Fintype.card_coe, Fintype.card_coe]
  exact Finset.card_image_le

/-- The enlargements of the blocks by `R` overlap at most `(2(R/L + 1) + 1)³` times. -/
lemma hasOverlapAtMost_blocks (o : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) (R : ℕ) :
    HasOverlapAtMost ((2 * (R / L + 1) + 1) ^ 3) (fun k : Blocks Λ o L => blockBox o L R k.1) := by
  intro x
  refine le_trans ?_ (card_filter_mem_blockBox_le (a := o) (R := R) hL (Λ.image (blockIdx o L)) x)
  refine Finset.card_le_card_of_injOn (fun k => k.1) (fun k hk => ?_) (fun k _ k' _ h => Subtype.ext h)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hk
  simp only [Finset.coe_filter, mem_ofPred_eq]
  exact ⟨k.2, hk⟩

/-- The enlarged block has `(L + 2R)³` sites. -/
lemma card_blockBox (o j : Fin 3 → ℤ) (L R : ℕ) : ((blockBox o L R j).card : ℝ) = ((L : ℝ) + 2 * R) ^ 3 := by
  have e : ∀ i : Fin 3, (Finset.Icc (o i + 1 + L * j i - R) (o i + L * j i + L + R)).card = L + 2 * R := fun i => by
    rw [Int.card_Icc]
    have : o i + L * j i + L + R + 1 - (o i + 1 + L * j i - R) = ((L + 2 * R : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [blockBox, box, Pi.card_Icc, Finset.prod_congr rfl fun i _ => e i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  ring

/-- The bound of Step 2 for the relative norm of the sum over the blocks (`N = |Λ|`, `V = (L + 2R₂)³` sites in a larger box). -/
noncomputable def step2Bound (C r : ℝ) (L R₁ R₂ : ℕ) (Kg N β δ₁ δ₂ : ℝ) : ℝ :=
  C * (((2 * (R₁ / L + 1) + 1) ^ 3 : ℕ) : ℝ) * (((L : ℝ) + 2 * R₁) / r) ^ 2 *
      (β + 4 * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * δ₁) + 4 * (N ^ 2 * δ₂)) +
    C * (((2 * (R₂ / L + 1) + 1) ^ 3 : ℕ) : ℝ) * (((L : ℝ) + 2 * R₂) / r) ^ 2 * (4 * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * δ₁)) +
    Kg * (N * (4 * (N ^ 2 * δ₂)))

/-- **The relative norm of a sum over the blocks** (Proposition 6.10 through `relNorm_sum_boxes`). -/
theorem relNorm_blocks (hlocz : QD.M2Localization.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r (1 / 2) →
    ∀ Kg : ℝ, 0 ≤ Kg → (∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z → relNorm ℰ Z ≤ ENNReal.ofReal (Kg * ‖Z‖)) →
    ∀ (o : Fin 3 → ℤ) (L R₁ R₂ : ℕ), 0 < L → R₁ ≤ R₂ → r ≤ (L : ℝ) + 2 * R₁ →
    ∀ (Y : Blocks Λ o L → Matrix Λ Λ ℂ) (β δ₁ δ₂ : ℝ), 0 ≤ β → 0 ≤ δ₁ → 0 ≤ δ₂ →
    (∀ k, HasZeroSums (Y k)) → (∀ k, ‖Y k‖ ≤ β) →
    (∀ k (x y : Λ), (x.1 ∈ blockBox o L R₂ k.1 ∧ y.1 ∈ blockBox o L R₂ k.1) →
      ¬(x.1 ∈ blockBox o L R₁ k.1 ∧ y.1 ∈ blockBox o L R₁ k.1) → ‖Y k x y‖ ≤ δ₁) →
    (∀ k (x y : Λ), ¬(x.1 ∈ blockBox o L R₂ k.1 ∧ y.1 ∈ blockBox o L R₂ k.1) → ‖Y k x y‖ ≤ δ₂) →
    relNorm ℰ (∑ k, Y k) ≤ ENNReal.ofReal (step2Bound C r L R₁ R₂ Kg (Fintype.card Λ) β δ₁ δ₂) := by
  obtain ⟨C, hC, hB⟩ := relNorm_sum_boxes hlocz hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg0 hKg o L R₁ R₂ hL hR hrL Y β δ₁ δ₂ hβ hδ₁ hδ₂ hY0 hYn h₁ h₂ =>
    ?_⟩
  have hU : ∀ k : Blocks Λ o L, blockBox o L R₁ k.1 ⊆ blockBox o L R₂ k.1 ∧ (blockAnchor k).1 ∈ blockBox o L R₁ k.1 :=
    fun k => ⟨blockBox_mono hR _, by
      have := mem_blockBox_blockIdx (a := o) (R := R₁) hL (blockAnchor k).1
      rwa [blockIdx_blockAnchor] at this⟩
  have hR' : (L : ℝ) + 2 * R₁ ≤ (L : ℝ) + 2 * R₂ := by
    have : (R₁ : ℝ) ≤ R₂ := by exact_mod_cast hR
    linarith
  refine (hB n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg0 hKg (Blocks Λ o L) Y hY0 (fun k => blockBox o L R₁ k.1)
    (fun k => blockBox o L R₂ k.1) blockAnchor _ _ _ _ hU
    (fun k => ⟨isBoxWithSidesAtMost_blockBox hL _, isBoxWithSidesAtMost_blockBox hL _⟩)
    (hasOverlapAtMost_blocks o hL R₁) (hasOverlapAtMost_blocks o hL R₂) hrL hR' _ (by positivity)
    (fun k => (card_blockBox o k.1 L R₂).le) β δ₁ δ₂ hβ hδ₁ hδ₂ hYn h₁ h₂).trans
    (ENNReal.ofReal_le_ofReal ?_)
  unfold step2Bound
  have hK : (Fintype.card (Blocks Λ o L) : ℝ) ≤ Fintype.card Λ := by exact_mod_cast card_blocks_le o L
  have hX : 0 ≤ 4 * ((Fintype.card Λ : ℝ) ^ 2 * δ₂) := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hX) hKg0
  linarith

end QD.FContinuation
