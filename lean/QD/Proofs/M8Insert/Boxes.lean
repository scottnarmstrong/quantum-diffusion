module

public import QD.Defs.M8.Insertion
public import QD.Statements.M2.M2SplitClaim
public import QD.Lib.BlockTools
public import QD.Lib.SplitSums
public import QD.Lib.M8Shared
public import QD.Lib.TruncatedPart
public import QD.Lib.TruncatedPartExposed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Int.Interval

/-!
# Lemma 13.6: the boxes

The coordinate embedding `ι_Q` of a box, the displacement of an embedded matrix expanded about
the corner `x_Q` ((6.13)), the boxes near a given box (the paper colours the boxes), and the assignment of the diagonal blocks
and bonds of `Y'` to the boxes.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.TruncatedPart (mem_layerEnlarge_bounds)
open QD.Lib.TruncatedPartExposed (boxIncl)

namespace QD.M8Insert

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The embedding of a box -/

lemma boxIncl_mul_siteProj (Q : Finset (Fin 3 → ℤ)) (w : M8.BoxSites Λ Q) :
    boxIncl M Λ Q * siteProj M w = siteProj M w.1 * boxIncl M Λ Q := by
  ext p r
  rw [siteProj, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul, boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : id p = (r.1.1, r.2)
  · have e : p.1 = w.1 ↔ r.1 = w := by
      change p = (r.1.1, r.2) at h
      rw [h]
      exact Subtype.ext_iff.symm
    rw [ite_eq_left h, one_mul, mul_one]
    exact if_congr e.symm rfl rfl
  · rw [ite_eq_right h, zero_mul, mul_zero]

lemma boxRestrict_eq (Q : Finset (Fin 3 → ℤ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.boxRestrict Q A = (boxIncl M Λ Q)ᴴ * A * boxIncl M Λ Q := by
  rw [boxIncl, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  ext p q
  simp [M8.boxRestrict, Matrix.mul_apply, Matrix.one_apply]

/-- A matrix supported on the orbitals of `Q` is the embedding of its compression. -/
lemma boxEmbed_boxRestrict {Q : Finset (Fin 3 → ℤ)} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hZ : ∀ p q, Z p q ≠ 0 → p.1.1 ∈ Q ∧ q.1.1 ∈ Q) : M8.boxEmbed Q (M8.boxRestrict Q Z) = Z := by
  ext p q
  rcases eq_or_ne (Z p q) 0 with h | h
  · simp only [M8.boxEmbed, M8.boxRestrict, Matrix.submatrix_apply, Prod.mk.eta, h, dite_eq_ite, ite_self]
  · obtain ⟨hp, hq⟩ := hZ p q h
    simp only [M8.boxEmbed, M8.boxRestrict, Matrix.submatrix_apply, Prod.mk.eta, hp, hq, dite_true]

/-! ### The displacement about the corner ((6.13)) -/

lemma conjTranspose_boxMultiplier (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) :
    (M8.boxMultiplier Q xQ γ k : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)ᴴ =
      M8.boxMultiplier Q xQ γ k := by
  rw [M8.boxMultiplier, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

lemma norm_boxMultiplier_le {Q : Finset (Fin 3 → ℤ)} {xQ : Fin 3 → ℤ} {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {r : ℝ}
    (hγr : ∀ j, r ^ j ≤ γ j) (hQ : ∀ x ∈ Q, ∀ i, |((x i - xQ i : ℤ) : ℝ)| ≤ r) (k : Fin 3 → ℕ) :
    ‖(M8.boxMultiplier Q xQ γ k : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)‖ ≤ 1 := by
  rw [M8.boxMultiplier]
  refine QD.Lib.M8Shared.norm_diagonal_le_of zero_le_one fun p => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hγ _), div_le_one (hγ _)]
  refine le_trans ?_ (hγr _)
  rw [displacementMonomial, Int.cast_prod, Finset.abs_prod, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [Int.cast_pow, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hQ _ p.1.2 i) _

/-- (6.13) about the point `x_Q`, with the two outer factors on the two sides. -/
lemma split_about (hsplit : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) (k : Fin 3 → ℕ)
    (x y xQ : Fin 3 → ℤ) :
    (displacementMonomial k (x - y) : ℝ) / γ (multiIndexAbs k) =
      ∑ a ∈ Finset.Iic k, splitCoeff γ a (k - a) 0 * (-1) ^ multiIndexAbs (k - a) *
        ((displacementMonomial a (x - xQ) : ℝ) / γ (multiIndexAbs a)) *
        ((displacementMonomial (k - a) (y - xQ) : ℝ) / γ (multiIndexAbs (k - a))) := by
  set F : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun a b => splitCoeff γ a b 0 *
    ((displacementMonomial a (x - xQ) : ℝ) / γ (multiIndexAbs a)) *
    ((displacementMonomial b (xQ - y) : ℝ) / γ (multiIndexAbs b)) with hF
  have h1 : (displacementMonomial k (x - y) : ℝ) / γ (multiIndexAbs k) =
      ∑ t ∈ (Finset.Iic k ×ˢ Finset.Iic k).filter (fun t => t.1 + t.2 = k), F t.1 t.2 := by
    have h2 := (hsplit γ hγ k).1 x xQ y y
    rw [h2, sub_self]
    have h0 : ∀ c : Fin 3 → ℕ, c ≠ 0 → displacementMonomial c 0 = 0 := by
      intro c hc
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by simpa using hi))
    symm
    refine Finset.sum_of_injOn (fun t => (t.1, t.2, 0)) ?_ ?_ ?_ ?_
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2, fun _ => Nat.zero_le _⟩, by rw [add_zero]; exact ht.2⟩
    · intro t ht hnot
      have ht3 : t.2.2 ≠ 0 := by
        intro h3
        refine hnot ⟨(t.1, t.2.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
          exact ⟨⟨ht.1.1, ht.1.2.1⟩, by rw [← ht.2, h3, add_zero]⟩
        · exact Prod.ext rfl (Prod.ext rfl h3.symm)
      rw [h0 _ ht3, Int.cast_zero, zero_div, mul_zero]
    · intro t _
      have e1 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := by simp [multiIndexAbs]
      have e2 : displacementMonomial (0 : Fin 3 → ℕ) 0 = 1 := by simp [displacementMonomial]
      simp only [hF, e1, e2, hγ.2, Int.cast_one, div_one, mul_one]
  rw [h1, QD.Lib.SplitSums.sum_splits_two k F]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : xQ - y = -(y - xQ) := (neg_sub y xQ).symm
  rw [hF]
  dsimp only
  rw [e, QD.Lib.displacementMonomial_neg]
  push_cast
  ring

/-- The displacement of an embedded matrix, expanded about `x_Q`. -/
lemma orbDisplaceNorm_boxEmbed (hsplit : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) (k : Fin 3 → ℕ)
    (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (C : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ) :
    orbDisplaceNorm γ k (M8.boxEmbed Q C) =
      ∑ a ∈ Finset.Iic k, ((splitCoeff γ a (k - a) 0 * (-1) ^ multiIndexAbs (k - a) : ℝ) : ℂ) •
        M8.boxEmbed Q (M8.boxMultiplier Q xQ γ a * C * M8.boxMultiplier Q xQ γ (k - a)) := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul, M8.boxEmbed]
  by_cases hp : p.1.1 ∈ Q
  swap
  · simp only [hp, dite_false, mul_zero, Finset.sum_const_zero]
  by_cases hq : q.1.1 ∈ Q
  swap
  · simp only [hq, dite_false, dite_eq_ite, ite_self, mul_zero, Finset.sum_const_zero]
  simp only [hp, hq, dite_true, M8.boxMultiplier, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h := congrArg (fun r : ℝ => (r : ℂ)) (split_about hsplit hγ k p.1.1 q.1.1 xQ)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast] at h
  have e : ((γ (multiIndexAbs k) : ℝ) : ℂ)⁻¹ * ((displacementMonomial k (p.1.1 - q.1.1) : ℂ) *
        C (⟨p.1, hp⟩, p.2) (⟨q.1, hq⟩, q.2)) =
      (displacementMonomial k (p.1.1 - q.1.1) : ℂ) / (γ (multiIndexAbs k) : ℂ) *
        C (⟨p.1, hp⟩, p.2) (⟨q.1, hq⟩, q.2) := by ring
  rw [e, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

/-! ### The boxes near a box -/

/-- Two sets of sites are near: some of their points differ by less than `2h̃` in every coordinate. -/
def Near (hT : ℝ) (Q Q' : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ Q', ∀ c, |((x c - y c : ℤ) : ℝ)| < 2 * hT

lemma Near.symm {hT : ℝ} {Q Q' : Finset (Fin 3 → ℤ)} (h : Near hT Q Q') : Near hT Q' Q := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨y, hy, x, hx, fun c => ?_⟩
  have := hxy c
  rwa [Int.cast_sub, abs_sub_comm, ← Int.cast_sub] at this

/-- The multiplier of the Fejér average vanishes between boxes which are not near. -/
lemma boxIncl_fejer_eq_zero {hT : ℝ} (hhT : 0 < hT) {Q Q' : Finset (Fin 3 → ℤ)} (h : ¬ Near hT Q Q')
    (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (boxIncl M Λ Q)ᴴ * M8.fejerMultiplier hT Ψ * boxIncl M Λ Q' = 0 := by
  have e : (boxIncl M Λ Q)ᴴ * M8.fejerMultiplier hT Ψ * boxIncl M Λ Q' =
      (M8.fejerMultiplier hT Ψ).submatrix (fun p : M8.BoxSites Λ Q × Fin M => (p.1.1, p.2))
        (fun p : M8.BoxSites Λ Q' × Fin M => (p.1.1, p.2)) := by
    rw [boxIncl, boxIncl, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  ext p q
  rw [Matrix.submatrix_apply, M8.fejerMultiplier, Matrix.of_apply, Matrix.zero_apply]
  have h1 : ∃ c, ¬ |((p.1.1.1 c - q.1.1.1 c : ℤ) : ℝ)| < 2 * hT := by
    by_contra h2
    push Not at h2
    exact h ⟨_, p.1.2, _, q.1.2, h2⟩
  obtain ⟨c, hc⟩ := h1
  have h3 : max (1 - |((p.1.1.1 c - q.1.1.1 c : ℤ) : ℝ)| / (2 * hT)) 0 = 0 := by
    refine max_eq_right (sub_nonpos.2 ?_)
    rw [one_le_div (by positivity)]
    exact not_lt.1 hc
  rw [Finset.prod_eq_zero (Finset.mem_univ c) h3, Complex.ofReal_zero, zero_mul]

/-- The number of boxes near a given box: the boxes are disjoint and of side lengths comparable to `h̃`. -/
lemma card_near_le {c₁ C₁ hT : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hhT : 1 ≤ hT) {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)}
    (hsub : ∀ i, B i ⊆ Λ) (hpart : ∀ x ∈ Λ, ∃! i, x ∈ B i)
    (hbox : ∀ i, ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ B i = box lo hi ∧
      ∀ k, c₁ * hT ≤ (boxSide lo hi k : ℝ) ∧ (boxSide lo hi k : ℝ) ≤ C₁ * hT)
    (i : Fin N) (S : Finset (Fin N))
    (hS : ∀ j ∈ S, Near hT (M8.layerEnlarge Λ (B i)) (M8.layerEnlarge Λ (B j))) :
    (S.card : ℝ) ≤ ((4 * C₁ + 5) / c₁) ^ 3 := by
  have hT0 : 0 < hT := by linarith
  obtain ⟨lo, hi, -, hBi, hside⟩ := hbox i
  set r : ℤ := ⌊(2 * C₁ + 2) * hT⌋ with hr
  have hr0 : 0 ≤ r := Int.floor_nonneg.2 (mul_nonneg (by linarith) hT0.le)
  set T : Finset (Fin 3 → ℤ) := Finset.Icc (fun c => lo c - r) (fun c => lo c + r) with hTdef
  have hBT : ∀ j ∈ S, B j ⊆ T := by
    intro j hj z hz
    obtain ⟨lo', hi', -, hBj, hside'⟩ := hbox j
    obtain ⟨x, hx, y, hy, hxy⟩ := hS j hj
    rw [hBi] at hx
    have hxb := mem_layerEnlarge_bounds hx
    rw [hBj] at hy hz
    have hyb := mem_layerEnlarge_bounds hy
    rw [box, Finset.mem_Icc] at hz
    have key : ∀ c, |((z c - lo c : ℤ) : ℝ)| ≤ (2 * C₁ + 2) * hT := by
      intro c
      have h1 := (hside c).2
      have h2 := (hside' c).2
      rw [boxSide] at h1 h2
      have h3 := abs_lt.1 (hxy c)
      have h4 := hz.1 c
      have h5 := hz.2 c
      have h6 := (hxb c).1
      have h7 := (hxb c).2
      have h8 := (hyb c).1
      have h9 := (hyb c).2
      have h4' : (lo' c : ℝ) ≤ z c := by exact_mod_cast h4
      have h5' : (z c : ℝ) ≤ hi' c := by exact_mod_cast h5
      have h6' : (lo c : ℝ) - 1 ≤ x c := by exact_mod_cast h6
      have h7' : (x c : ℝ) ≤ hi c + 1 := by exact_mod_cast h7
      have h8' : (lo' c : ℝ) - 1 ≤ y c := by exact_mod_cast h8
      have h9' : (y c : ℝ) ≤ hi' c + 1 := by exact_mod_cast h9
      push_cast at h1 h2 h3 ⊢
      rw [abs_le]
      constructor <;> nlinarith [h3.1, h3.2]
    have key' : ∀ c, -r ≤ z c - lo c ∧ z c - lo c ≤ r := by
      intro c
      have h1 := abs_le.1 (key c)
      refine ⟨?_, Int.le_floor.2 h1.2⟩
      have h2 : -(z c - lo c) ≤ r := Int.le_floor.2 (by rw [Int.cast_neg]; linarith [h1.1])
      omega
    rw [hTdef, Finset.mem_Icc]
    exact ⟨fun c => by have := (key' c).1; change lo c - r ≤ z c; omega,
      fun c => by have := (key' c).2; change z c ≤ lo c + r; omega⟩
  have hdisj : (S : Set (Fin N)).PairwiseDisjoint B := by
    intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hne ((hpart z (hsub j hz)).unique hz hz')
  have hsum : ∑ j ∈ S, (B j).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 hBT)
  have hlow : ∀ j ∈ S, (c₁ * hT) ^ 3 ≤ ((B j).card : ℝ) := by
    intro j _
    obtain ⟨lo', hi', hle, hBj, hside'⟩ := hbox j
    have h1 : ((B j).card : ℝ) = ∏ c, (boxSide lo' hi' c : ℝ) := by
      rw [hBj, box, Pi.card_Icc, Nat.cast_prod]
      refine Finset.prod_congr rfl fun c _ => ?_
      have h2 : 0 ≤ hi' c + 1 - lo' c := by
        have : lo' c ≤ hi' c := hle c
        omega
      rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h2, boxSide]
      congr 1
      ring
    rw [h1, show (c₁ * hT) ^ 3 = ∏ _c : Fin 3, c₁ * hT by simp]
    exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos hc₁ hT0).le) fun c _ => (hside' c).1
  have hTcard : (T.card : ℝ) ≤ ((4 * C₁ + 5) * hT) ^ 3 := by
    have h1 : T.card = ((2 * r + 1).toNat) ^ 3 := by
      rw [hTdef, Pi.card_Icc]
      have : ∀ c : Fin 3, (Finset.Icc (lo c - r) (lo c + r)).card = (2 * r + 1).toNat := by
        intro c
        rw [Int.card_Icc]
        congr 1
        ring
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.cast_pow, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    have h2 : (r : ℝ) ≤ (2 * C₁ + 2) * hT := Int.floor_le _
    refine pow_le_pow_left₀ (by exact_mod_cast (show (0 : ℤ) ≤ 2 * r + 1 by omega)) ?_ 3
    push_cast
    linarith
  have h1 : (S.card : ℝ) * (c₁ * hT) ^ 3 ≤ ((4 * C₁ + 5) * hT) ^ 3 := by
    refine le_trans ?_ hTcard
    refine le_trans ?_ (show ((∑ j ∈ S, (B j).card : ℕ) : ℝ) ≤ T.card by exact_mod_cast hsum)
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hlow
  rw [div_pow, le_div_iff₀ (pow_pos hc₁ 3)]
  rw [mul_pow, mul_pow, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos hT0 3)

end QD.M8Insert
