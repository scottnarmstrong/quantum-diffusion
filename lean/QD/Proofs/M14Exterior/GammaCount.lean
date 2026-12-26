module

public import QD.Statements.M5.Products
public import QD.Lib.PosProducts
public import QD.Lib.VarsigmaCont
public import QD.Lib.CountFrames

/-!
# Lemma 19.6, Step 2: many large eigenvalues of `Φ = -Im 𝒦`

If `Im Y` (with `Y = G^e_{ΩΩ}`) has `q₁` eigenvalues at least `τ`, then by
Proposition 9.3 and the product bound for `Φ` the `q₂`-th eigenvalue `λ` of `Φ` satisfies
`τ^{q₁} ≤ ς(Y)² ς(𝒦) λ^{q₁ - q₂ + 1}` (`pow_le_gamma`). With `ς(Y), ς(𝒦) ≤ J^{ν_* M}` this is the count of `Φ`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.PosProducts

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The first `k` eigenvalues of a positive semidefinite matrix: those before `q` multiply to at most `ς`, the others are at
most the `q`-th. -/
lemma prod_eigDesc_le_vs_mul_pow {A : Matrix n n ℂ} (hA : A.PosSemidef) {q k : ℕ} (hq : 1 ≤ q) (hqk : q ≤ k)
    (hk : k ≤ Fintype.card n) :
    ∏ j ∈ Finset.Icc 1 k, eigDesc A j ≤ varsigma A * eigDesc A q ^ (k - q + 1) := by
  have hnn : ∀ j ∈ Finset.Icc 1 k, 0 ≤ eigDesc A j := fun j hj =>
    (eigDesc_nonneg_antitone hA (Finset.mem_Icc.1 hj).1 le_rfl ((Finset.mem_Icc.1 hj).2.trans hk)).1
  have hU : Finset.Icc 1 k = Finset.Icc 1 (q - 1) ∪ Finset.Icc q k := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hD : Disjoint (Finset.Icc 1 (q - 1)) (Finset.Icc q k) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have := (Finset.mem_Icc.1 h1).2
    have := (Finset.mem_Icc.1 h2).1
    omega
  rw [hU, Finset.prod_union hD]
  have h1 : ∏ j ∈ Finset.Icc 1 (q - 1), eigDesc A j ≤ varsigma A := prod_eigDesc_le_varsigma hA (by omega)
  have h2 : ∏ j ∈ Finset.Icc q k, eigDesc A j ≤ eigDesc A q ^ (k - q + 1) := by
    have e : eigDesc A q ^ (k - q + 1) = ∏ _j ∈ Finset.Icc q k, eigDesc A q := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1
      omega
    rw [e]
    refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
    · exact (eigDesc_nonneg_antitone hA (hq.trans (Finset.mem_Icc.1 hj).1) le_rfl
        ((Finset.mem_Icc.1 hj).2.trans hk)).1
    · exact (eigDesc_nonneg_antitone hA hq (Finset.mem_Icc.1 hj).1 ((Finset.mem_Icc.1 hj).2.trans hk)).2
  refine mul_le_mul h1 h2 (Finset.prod_nonneg fun j hj => ?_) (zero_le_one.trans (QD.Lib.VarsigmaCont.one_le_vs A))
  have := Finset.mem_Icc.1 hj
  exact (eigDesc_nonneg_antitone hA (hq.trans this.1) le_rfl (this.2.trans hk)).1

/-- A count of eigenvalues `≥ τ` bounds the first eigenvalues from below. -/
lemma le_eigDesc_of_count {A : Matrix n n ℂ} (hA : A.PosSemidef) {τ : ℝ} {q : ℕ} (hq : q ≤ eigCountAtLeast A τ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ q) : τ ≤ eigDesc A j := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : q ≤ Fintype.card n := hq.trans (QD.Lib.CountFrames.eigCountAtLeast_le_card A τ)
  have hsub : ((Finset.range (Fintype.card n)).filter fun i => τ ≤ eigDesc A (i + 1)) ⊆ Finset.range (j - 1) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    by_contra hij
    push Not at hij
    have := (eigDesc_nonneg_antitone hA hj1 (by omega : j ≤ i + 1) (by omega)).2
    linarith [hi.2]
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  have e : eigCountAtLeast A τ = ((Finset.range (Fintype.card n)).filter fun i => τ ≤ eigDesc A (i + 1)).card := by
    unfold eigCountAtLeast
    congr
  omega

/-- **The count of `Φ`**: `τ^{q₁} ≤ ς(Y)² ς(𝒦) λ_{q₂}(Φ)^{q₁ - q₂ + 1}`. -/
lemma pow_le_gamma (hP : QD.Products.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (I : Finset ι) (hΓ : (compressionGamma H z I).PosSemidef)
    (hW : (matImPart (compressedResolvent H z I)).PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) {q₁ q₂ : ℕ} (hq₂ : 1 ≤ q₂)
    (hq₁₂ : q₂ ≤ q₁) (hq₁ : q₁ ≤ eigCountAtLeast (matImPart (compressedResolvent H z I)) τ) :
    τ ^ q₁ ≤ varsigma (compressedResolvent H z I) ^ 2 * varsigma (compressionInverse H z I) *
      eigDesc (compressionGamma H z I) q₂ ^ (q₁ - q₂ + 1) := by
  have hcard : q₁ ≤ I.card := by
    have := hq₁.trans (QD.Lib.CountFrames.eigCountAtLeast_le_card _ τ)
    rwa [Fintype.card_coe] at this
  have hc' : q₁ ≤ Fintype.card I := by rwa [Fintype.card_coe]
  -- the product of the first `q₁` eigenvalues of `Im Y`
  have h1 : τ ^ q₁ ≤ ∏ j ∈ Finset.Icc 1 q₁, eigDesc (matImPart (compressedResolvent H z I)) j := by
    have e : τ ^ q₁ = ∏ _j ∈ Finset.Icc 1 q₁, τ := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [e]
    exact Finset.prod_le_prod₀ (fun _ _ => hτ) fun j hj =>
      le_eigDesc_of_count hW hq₁ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have h2 := hP.2 ι H hH z hz I q₁ (hq₂.trans hq₁₂) hcard
  -- `ς(Φ) ≤ ς(𝒦)`
  have hneg : matImPart (-compressionInverse H z I) = compressionGamma H z I := by
    simp only [compressionGamma, matImPart, Matrix.conjTranspose_neg]
    module
  have hvs : varsigma (compressionGamma H z I) ≤ varsigma (compressionInverse H z I) := by
    have h := hP.1 I (-compressionInverse H z I) (hneg ▸ hΓ)
    rw [hneg] at h
    refine h.trans_eq ?_
    simp only [varsigma, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h3 := prod_eigDesc_le_vs_mul_pow hΓ hq₂ hq₁₂ hc'
  have h0 : 0 ≤ eigDesc (compressionGamma H z I) q₂ ^ (q₁ - q₂ + 1) :=
    pow_nonneg (eigDesc_nonneg_antitone hΓ hq₂ le_rfl (hq₁₂.trans hc')).1 _
  calc τ ^ q₁ ≤ _ := h1.trans h2
    _ ≤ varsigma (compressedResolvent H z I) ^ 2 *
        (varsigma (compressionGamma H z I) * eigDesc (compressionGamma H z I) q₂ ^ (q₁ - q₂ + 1)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvs h0) (sq_nonneg _)

end QD.M14Exterior
