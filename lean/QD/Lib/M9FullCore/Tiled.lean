module

public import QD.Lib.M9FullCore.Tiles
public import QD.Lib.M9FullCore.Agree
public import QD.Defs.M9.Replacement

/-!
# Lemma 14.20: the conjugate errors of the cube from those of its subcubes

proof of Lemma 14.20 (step 2): for the weighted errors `ω(x - y) (X - K)_{xy}` (the plain error `τ(X - K)` and the
displacement errors), the far part is bounded by the block tails of `G` and the decay of the walk kernel, and near every site the
entries agree with those of a subcube, whose error is small; `QD.Lib.M9FullCore.norm_le_of_local` assembles the bound.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

variable {Λ Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entrywise weight `ω(y - w)` of a matrix on sites. -/
noncomputable def wt (ω : (Fin 3 → ℤ) → ℂ) (A : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun y w => ω (y.1 - w.1) * A y w

lemma wt_apply (ω : (Fin 3 → ℤ) → ℂ) (A : Matrix Λ Λ ℂ) (y w : Λ) : wt ω A y w = ω (y.1 - w.1) * A y w := rfl

lemma ext_wt (h : Λ₂ ⊆ Λ₁) (ω : (Fin 3 → ℤ) → ℂ) (A : Matrix Λ₂ Λ₂ ℂ) : ext h (wt ω A) = wt ω (ext h A) := by
  ext y w
  rw [wt_apply, ext_apply, ext_apply]
  by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [hy, hw, wt]

/-! ### Entries -/

lemma norm_twoRes_entry_le_norm (hM : 1 ≤ M) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes A B x y‖ ≤ ‖block A x y‖ * ‖B‖ :=
  (norm_twoRes_entry_le hM A B x y).trans
    (mul_le_mul_of_nonneg_left (QD.Lib.norm_block_le B y x) (norm_nonneg _))

/-- The same-sign two-resolvent entries in an agreeing row and column. -/
lemma norm_twoRes_self_sub_le (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ₁) (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ₁) {η : ℝ}
    (hr : ‖block (G₁ - extendByZero G₂) y w‖ ≤ η) (hc : ‖block (G₁ - extendByZero G₂) w y‖ ≤ η) :
    ‖twoRes G₁ G₁ y w - ext h (twoRes G₂ G₂) y w‖ ≤ η * (2 * ‖G₁‖ + η) := by
  rw [← twoRes_extendByZero h]
  set E : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ := extendByZero G₂
  have e : twoRes G₁ G₁ y w - twoRes E E y w = twoRes (G₁ - E) G₁ y w + twoRes E (G₁ - E) y w := by
    simp only [twoRes, Matrix.sub_apply]
    rw [← mul_sub, ← mul_add]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hη : 0 ≤ η := (norm_nonneg _).trans hr
  have h1 := (norm_twoRes_entry_le hM (G₁ - E) G₁ y w).trans
    (mul_le_mul hr (QD.Lib.norm_block_le G₁ w y) (norm_nonneg _) hη)
  have hE : ‖block E y w‖ ≤ ‖G₁‖ + η := by
    have : block E y w = block G₁ y w - block (G₁ - E) y w := by
      funext a b
      simp [block]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (QD.Lib.norm_block_le _ y w) hr)
  have h2 := (norm_twoRes_entry_le hM E (G₁ - E) y w).trans
    (mul_le_mul hE hc (norm_nonneg _) (by linarith [norm_nonneg G₁]))
  nlinarith

/-- The opposite-sign entries in an agreeing row (block form of `QD.Lib.M9FullCore.norm_twoRes_row_le`). -/
lemma norm_twoRes_conj_row_le (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ₁) (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ₁) {η : ℝ}
    (hr : ‖block (G₁ - extendByZero G₂) y w‖ ≤ η) :
    ‖twoRes G₁ G₁ᴴ y w - ext h (twoRes G₂ G₂ᴴ) y w‖ ≤ η * (2 * ‖G₁‖ + η) := by
  rw [← twoRes_extendByZero h, ← conjTranspose_extendByZero]
  refine (norm_twoRes_conj_sub_le hM _ _ y w).trans ?_
  have h1 : ‖block G₁ y w‖ ≤ ‖G₁‖ := QD.Lib.norm_block_le _ y w
  have hη : 0 ≤ η := (norm_nonneg _).trans hr
  have h2 : ‖block (extendByZero (Λ₁ := Λ₁) G₂) y w‖ ≤ ‖G₁‖ + η := by
    have : block (extendByZero (Λ₁ := Λ₁) G₂) y w = block G₁ y w - block (G₁ - extendByZero G₂) y w := by
      funext a b
      simp [block]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add h1 hr)
  calc ‖block (G₁ - extendByZero G₂) y w‖ * (‖block G₁ y w‖ + ‖block (extendByZero (Λ₁ := Λ₁) G₂) y w‖)
      ≤ η * (‖G₁‖ + (‖G₁‖ + η)) :=
        mul_le_mul hr (add_le_add h1 h2) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hη
    _ = η * (2 * ‖G₁‖ + η) := by ring

/-! ### Far parts -/

lemma sum_far_le_rowBeyond (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)), ‖block G y w‖ ≤ absBlockRowSumBeyond r G :=
  le_ciSup (f := fun x : Λ => ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist x.1 w.1 : ℝ)),
    matOpNorm (block G x w)) (Set.finite_range _).bddAbove y

lemma sum_far_le_colBeyond (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ) :
    ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)), ‖block G y w‖ ≤ absBlockColSumBeyond r G :=
  le_ciSup (f := fun x : Λ => ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 x.1 : ℝ)),
    matOpNorm (block G y x)) (Set.finite_range _).bddAbove w

/-- The far part of a weighted error: block tails of `G` and a pointwise bound on the far entries of `K`. -/
lemma far_wt_le (hM : 1 ≤ M) (ω : (Fin 3 → ℤ) → ℂ) {Wt : ℝ} (hWt0 : 0 ≤ Wt) (hWt : ∀ y w : Λ, ‖ω (y.1 - w.1)‖ ≤ Wt)
    (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (K : Matrix Λ Λ ℂ) (r : ℝ) {tl kf : ℝ} (hkf : 0 ≤ kf)
    (htl : BlockTailsAtMost r tl G) (hK : ∀ y w : Λ, r < (supDist y.1 w.1 : ℝ) → ‖K y w‖ ≤ kf) :
    (∀ y, ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)), ‖wt ω (twoRes G G' - K) y w‖ ≤
        Wt * (‖G'‖ * tl + Λ.card * kf)) ∧
      ∀ w, ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)), ‖wt ω (twoRes G G' - K) y w‖ ≤
        Wt * (‖G'‖ * tl + Λ.card * kf) := by
  have hent : ∀ y w : Λ, r < (supDist y.1 w.1 : ℝ) →
      ‖wt ω (twoRes G G' - K) y w‖ ≤ Wt * (‖G'‖ * ‖block G y w‖ + kf) := by
    intro y w hyw
    rw [wt_apply, norm_mul, Matrix.sub_apply]
    refine mul_le_mul (hWt y w) ((norm_sub_le _ _).trans (add_le_add ?_ (hK y w hyw))) (norm_nonneg _) hWt0
    rw [mul_comm]
    exact norm_twoRes_entry_le_norm hM G G' y w
  have hcard : ∀ s : Finset Λ, (s.card : ℝ) ≤ Λ.card := fun s => by
    have := Finset.card_le_univ s
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  constructor
  · intro y
    refine (Finset.sum_le_sum fun w hw => hent y w (Finset.mem_filter.1 hw).2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      ((sum_far_le_rowBeyond r G y).trans htl.1) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hcard _) hkf)) hWt0
  · intro w
    refine (Finset.sum_le_sum fun y hy => hent y w (Finset.mem_filter.1 hy).2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      ((sum_far_le_colBeyond r G w).trans htl.2) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hcard _) hkf)) hWt0

/-- The two signs of the second resolvent: `G` (same sign) or `Gᴴ` (opposite sign). -/
def sg {n : Type*} (σ : Bool) (G : Matrix n n ℂ) : Matrix n n ℂ := if σ then G else Gᴴ

lemma norm_twoRes_sg_sub_le (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ₁) (σ : Bool) (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ₁) {η : ℝ}
    (hr : ‖block (G₁ - extendByZero G₂) y w‖ ≤ η) (hc : ‖block (G₁ - extendByZero G₂) w y‖ ≤ η) :
    ‖twoRes G₁ (sg σ G₁) y w - ext h (twoRes G₂ (sg σ G₂)) y w‖ ≤ η * (2 * ‖G₁‖ + η) := by
  cases σ
  · exact norm_twoRes_conj_row_le hM h G₁ G₂ y w hr
  · exact norm_twoRes_self_sub_le hM h G₁ G₂ y w hr hc

/-- **The weighted error of the cube from those of its subcubes** (proof of Lemma 14.20). -/
theorem norm_wt_twoRes_le (hM : 1 ≤ M) (a : Fin 3 → ℤ) {L : ℕ} (hL : 0 < L) {r : ℝ} (hrL : r ≤ L)
    (ω : (Fin 3 → ℤ) → ℂ) {Wt : ℝ} (hWt0 : 0 ≤ Wt) (hWt : ∀ y w : Λ₁, ‖ω (y.1 - w.1)‖ ≤ Wt) (σ : Bool)
    (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (K₁ : Matrix Λ₁ Λ₁ ℂ) {Bfar e η ηK : ℝ} (he : 0 ≤ e) (hη : 0 ≤ η)
    (hηK : 0 ≤ ηK) (hB : 0 ≤ Bfar)
    (hrow : ∀ y, ∑ w ∈ Finset.univ.filter (fun w : Λ₁ => r < (supDist y.1 w.1 : ℝ)),
      ‖wt ω (twoRes G₁ (sg σ G₁) - K₁) y w‖ ≤ Bfar)
    (hcol : ∀ w, ∑ y ∈ Finset.univ.filter (fun y : Λ₁ => r < (supDist y.1 w.1 : ℝ)),
      ‖wt ω (twoRes G₁ (sg σ G₁) - K₁) y w‖ ≤ Bfar)
    (hloc : ∀ x : Λ₁, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
      (K₂ : Matrix Λ₂ Λ₂ ℂ), ‖trunc r (wt ω (twoRes G₂ (sg σ G₂) - K₂))‖ ≤ e ∧
      ∀ y w : Λ₁, (supDist y.1 x.1 : ℝ) ≤ L → (supDist y.1 w.1 : ℝ) ≤ r →
        ‖block (G₁ - extendByZero G₂) y w‖ ≤ η ∧ ‖block (G₁ - extendByZero G₂) w y‖ ≤ η ∧
        ‖K₁ y w - ext h K₂ y w‖ ≤ ηK) :
    ‖wt ω (twoRes G₁ (sg σ G₁) - K₁)‖ ≤ √27 * (e + Λ₁.card * (Wt * (η * (2 * ‖G₁‖ + η) + ηK))) + Bfar := by
  have hη' : 0 ≤ Wt * (η * (2 * ‖G₁‖ + η) + ηK) :=
    mul_nonneg hWt0 (add_nonneg (mul_nonneg hη (by positivity)) hηK)
  refine norm_le_of_local _ a hL hrL he hη' hB hrow hcol fun x => ?_
  obtain ⟨Λ₂, h, G₂, K₂, htr, hent⟩ := hloc x
  refine ⟨Λ₂, h, wt ω (twoRes G₂ (sg σ G₂) - K₂), htr, fun y w hyx hyw => ?_⟩
  obtain ⟨hr, hc, hK⟩ := hent y w hyx hyw
  rw [ext_wt, wt_apply, wt_apply, ← mul_sub, norm_mul, ext_sub, Matrix.sub_apply, Matrix.sub_apply,
    show twoRes G₁ (sg σ G₁) y w - K₁ y w - (ext h (twoRes G₂ (sg σ G₂)) y w - ext h K₂ y w) =
      (twoRes G₁ (sg σ G₁) y w - ext h (twoRes G₂ (sg σ G₂)) y w) - (K₁ y w - ext h K₂ y w) by ring]
  exact mul_le_mul (hWt y w) ((norm_sub_le _ _).trans (add_le_add (norm_twoRes_sg_sub_le hM h σ G₁ G₂ y w hr hc) hK))
    (norm_nonneg _) hWt0

end QD.Lib.M9FullCore
