module

public import QD.Proofs.M9Tails.Psi

/-!
# Lemma 14.18: the tails of `G'`

`Ψ₀` is block diagonal in the components and supported on `𝒜`, so its blocks have range below `|𝒜|ρ`; the blocks of `Υ'` join
different components, so they lie at distance above `ρ` and are blocks of `G̃`. In the retained terms of
`Ψ = ∑_{k<K} (-Ψ₀Υ')^k Ψ₀ + (-Ψ₀Υ')^K Ψ` the factors `Υ'` are truncated at the radius `r₁` of `G̃`; the last term is small in norm.
"Thus `G'` has both tails to the required precision at this radius."
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Replace the row-sum bound of a `Spread`. -/
lemma Spread.rowSum {R r t R' : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : Spread R r t Z)
    (hR : ∀ x, ∑ y, ‖block Z x y‖ ≤ R') (hC : ∀ y, ∑ x, ‖block Z x y‖ ≤ R') : Spread R' r t Z := by
  refine ⟨fun x => ⟨hR x, (h.1 x).2⟩, fun x => ⟨?_, (h.2 x).2⟩⟩
  refine le_trans (le_of_eq ?_) (hC x)
  refine sum_congr rfl fun y _ => ?_
  rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose]

/-- A row of a matrix supported on the sites of `A`, with blocks at most `b`. -/
lemma sum_row_le_of_support {A : Finset (Fin 3 → ℤ)} {b : ℝ} (hb0 : 0 ≤ b) (f : Λ → ℝ) (hf : ∀ y, f y ≤ b)
    (hfA : ∀ y : Λ, y.1 ∉ A → f y = 0) : ∑ y, f y ≤ A.card * b := by
  calc ∑ y, f y = ∑ y ∈ univ.filter (fun y : Λ => y.1 ∈ A), f y := by
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        split_ifs with h
        · rfl
        · exact hfA y h
    _ ≤ ∑ _y ∈ univ.filter (fun y : Λ => y.1 ∈ A), b := sum_le_sum fun y _ => hf y
    _ = (univ.filter (fun y : Λ => y.1 ∈ A)).card * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ A.card * b := by
        gcongr
        exact_mod_cast QD.Lib.M9RemovalSupport.card_filter_mem_le A

/-- A matrix supported on `A × A` with blocks at most `b`: row and column sums at most `|A| b`. -/
lemma Spread.of_support {A : Finset (Fin 3 → ℤ)} {b R r t : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : Spread R r t Z) (hb : ∀ x y, ‖block Z x y‖ ≤ b) (hs : ∀ x y, block Z x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A) :
    Spread (A.card * b) r t Z := by
  have hb0 : ∀ x y : Λ, 0 ≤ b := fun x y => (norm_nonneg _).trans (hb x y)
  refine h.rowSum (fun x => ?_) (fun y => ?_)
  · by_cases hx : ∃ y : Λ, True
    · obtain ⟨y0, -⟩ := hx
      refine sum_row_le_of_support (hb0 x y0) _ (fun y => hb x y) fun y hy => ?_
      by_contra hne
      exact hy (hs x y (fun h0 => hne (by rw [h0, norm_zero]))).2
    · exact absurd ⟨x, trivial⟩ hx
  · refine sum_row_le_of_support (hb0 y y) (fun x => ‖block Z x y‖) (fun x => hb x y) fun x hx => ?_
    by_contra hne
    exact hx (hs x y (fun h0 => hne (by rw [h0, norm_zero]))).1

section Support

variable {At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {ρ : ℕ}

lemma block_gBetween (x y : Λ) : block (gBetween ρ A At) x y =
    if x.1 ∈ A ∧ y.1 ∈ A ∧ compLabel A ρ x ≠ compLabel A ρ y then block At⁻¹ x y else 0 := by
  rw [gBetween, QD.Lib.M9RemovalBlocks.block_sub, gInside, block_labelMask, QD.Lib.M9RemovalSupport.block_mul_proj,
    QD.Lib.M9RemovalSupport.block_proj_mul]
  by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A <;> by_cases hk : compLabel A ρ x = compLabel A ρ y <;> simp [hx, hy, hk]

lemma norm_block_gBetween_le (x y : Λ) : ‖block (gBetween ρ A At) x y‖ ≤ ‖block At⁻¹ x y‖ := by
  rw [block_gBetween]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- The blocks of `Υ'` lie between sites of `𝒜` at distance above `ρ`. -/
lemma gBetween_far {x y : Λ} (h : block (gBetween ρ A At) x y ≠ 0) :
    x.1 ∈ A ∧ y.1 ∈ A ∧ (ρ : ℝ) < supDist x.1 y.1 := by
  rw [block_gBetween] at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2.1, ?_⟩
    by_contra hle
    push Not at hle
    apply hc.2.2
    rw [compLabel_eq_iff]
    exact Relation.ReflTransGen.single ⟨hc.1, hc.2.1, by exact_mod_cast hle⟩
  · exact absurd rfl h

variable (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A) (hV : IsRangeOne V) (hρ : 1 ≤ ρ)

include hVA hV hρ in
/-- `Ψ₀` has blocks only inside a component of `𝒜`. -/
lemma psiInside_support {x y : Λ} (h : block (psiInside ρ A At V) x y ≠ 0) :
    x.1 ∈ A ∧ y.1 ∈ A ∧ supDist x.1 y.1 < A.card * ρ := by
  have hbd : BlockDiag (compLabel A ρ) (psiInside ρ A At V) :=
    ((blockDiag_one.add ((blockDiag_compLabel_of_rangeOne hρ hV hVA).mul blockDiag_labelMask)).inv).mul
      (blockDiag_compLabel_of_rangeOne hρ hV hVA)
  have hj : Joined A ρ x y := by
    rw [← compLabel_eq_iff]
    by_contra hne
    exact h (hbd.block_eq_zero hne)
  obtain ⟨-, h2⟩ := QD.Lib.M9RemovalSupport.proj_mul_of_support (M := M) hVA
  have hP : psiInside ρ A At V * orbProjSet M A = psiInside ρ A At V := by
    rw [psiInside, Matrix.mul_assoc, h2]
  have hy : y.1 ∈ A := by
    by_contra hy
    rw [← hP, QD.Lib.M9RemovalSupport.block_mul_proj] at h
    simp [hy] at h
  by_cases hxy : x = y
  · subst hxy
    refine ⟨hy, hy, ?_⟩
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.mul_pos (card_pos.2 ⟨x.1, hy⟩) hρ
  · refine ⟨?_, hy, supDist_lt_of_joined hρ hj hxy⟩
    by_contra hx
    exact hxy (eq_of_joined_of_notMem hj hx).symm

include hVA hV hρ in
lemma spread_psiInside {ψ₀ : ℝ} (hψ₀ : ‖psiInside ρ A At V‖ ≤ ψ₀) :
    Spread (A.card * ψ₀) (A.card * ρ) 0 (psiInside ρ A At V) := by
  have h0 : Spread (Λ.card * ψ₀) (A.card * ρ) (Λ.card * 0) (psiInside ρ A At V) := by
    refine Spread.of_bounds (fun x y => (QD.Lib.norm_block_le _ x y).trans hψ₀) (fun x y hxy => ?_) le_rfl
    by_contra hne
    have hb : block (psiInside ρ A At V) x y ≠ 0 := fun h0 => hne (by rw [h0, norm_zero])
    have := (psiInside_support hVA hV hρ hb).2.2
    have : (supDist x.1 y.1 : ℝ) < A.card * ρ := by exact_mod_cast this
    linarith
  rw [mul_zero] at h0
  exact h0.of_support (fun x y => (QD.Lib.norm_block_le _ x y).trans hψ₀)
    fun x y hxy => ⟨(psiInside_support hVA hV hρ hxy).1, (psiInside_support hVA hV hρ hxy).2.1⟩

end Support

end QD.M9Tails
