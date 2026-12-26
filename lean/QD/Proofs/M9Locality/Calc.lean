module

public import QD.Defs.M9.Replacement
public import QD.Lib.SupDist
public import QD.Lib.MatrixNorms
public import QD.Lib.Walk

/-!
# Lemma 14.10: entrywise calculus of banded matrices and of matrices localized near a set of sites

`Band pos ρ ε Y`: the entries of `Y` at site distance `> ρ` are at most `ε`. `Near pos Q ρ ε Y`: the entries of `Y` with one of
the two indices farther than `ρ` from `Q` are at most `ε`. This is the bookkeeping of the sentences "both indices nearby" and
"of range" of the proof of Lemma 14.10.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Locality

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι → Fin 3 → ℤ)

/-- All entries of `Y` are at most `B`. -/
def Bd {ι : Type*} (B : ℝ) (Y : Matrix ι ι ℂ) : Prop := ∀ i j, ‖Y i j‖ ≤ B

/-- The entries of `Y` at site distance beyond `ρ` are at most `ε`. -/
def Band {ι : Type*} (pos : ι → Fin 3 → ℤ) (ρ ε : ℝ) (Y : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ρ < supDist (pos i) (pos j) → ‖Y i j‖ ≤ ε

/-- The index `i` is farther than `ρ` from `Q`. -/
def Far {ι : Type*} (pos : ι → Fin 3 → ℤ) (Q : Finset (Fin 3 → ℤ)) (ρ : ℝ) (i : ι) : Prop :=
  ∀ q ∈ Q, ρ < supDist q (pos i)

/-- The entries of `Y` with an index farther than `ρ` from `Q` are at most `ε`. -/
def Near {ι : Type*} (pos : ι → Fin 3 → ℤ) (Q : Finset (Fin 3 → ℤ)) (ρ ε : ℝ) (Y : Matrix ι ι ℂ) : Prop :=
  ∀ i j, Far pos Q ρ i ∨ Far pos Q ρ j → ‖Y i j‖ ≤ ε

variable {pos} {Q : Finset (Fin 3 → ℤ)} {ρ ρ' β β' ε ε' B B' c : ℝ} {Y Z : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma Far.mono {i : ι} (h : Far pos Q ρ' i) (hρ : ρ ≤ ρ') : Far pos Q ρ i :=
  fun q hq => hρ.trans_lt (h q hq)

omit [Fintype ι] [DecidableEq ι] in
lemma far_of_far_add {i j : ι} (h : Far pos Q (ρ + β) i) (hd : (supDist (pos j) (pos i) : ℝ) ≤ β) : Far pos Q ρ j := by
  intro q hq
  have h1 := h q hq
  have h2 : (supDist q (pos i) : ℝ) ≤ supDist q (pos j) + supDist (pos j) (pos i) := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle q (pos j) (pos i)
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma Near.mono (h : Near pos Q ρ ε Y) (hρ : ρ ≤ ρ') (hε : ε ≤ ε') : Near pos Q ρ' ε' Y :=
  fun i j hij => (h i j (hij.imp (fun a => a.mono hρ) (fun a => a.mono hρ))).trans hε

omit [Fintype ι] [DecidableEq ι] in
lemma Band.mono (h : Band pos ρ ε Y) (hρ : ρ ≤ ρ') (hε : ε ≤ ε') : Band pos ρ' ε' Y :=
  fun i j hij => (h i j (hρ.trans_lt hij)).trans hε

omit [Fintype ι] [DecidableEq ι] in
lemma Bd.mono (h : Bd B Y) (hB : B ≤ B') : Bd B' Y := fun i j => (h i j).trans hB

omit [Fintype ι] [DecidableEq ι] in
lemma Near.add {ε₁ ε₂ : ℝ} (h : Near pos Q ρ ε₁ Y) (h' : Near pos Q ρ ε₂ Z) : Near pos Q ρ (ε₁ + ε₂) (Y + Z) :=
  fun i j hij => (norm_add_le _ _).trans (add_le_add (h i j hij) (h' i j hij))

omit [Fintype ι] [DecidableEq ι] in
lemma Near.neg (h : Near pos Q ρ ε Y) : Near pos Q ρ ε (-Y) :=
  fun i j hij => by simpa using h i j hij

omit [Fintype ι] [DecidableEq ι] in
lemma Near.smul (h : Near pos Q ρ ε Y) {a : ℂ} (ha : ‖a‖ ≤ c) (hc : 0 ≤ c) : Near pos Q ρ (c * ε) (a • Y) := by
  intro i j hij
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_mul ha (h i j hij) (norm_nonneg _) hc

omit [Fintype ι] [DecidableEq ι] in
lemma Near.transpose (h : Near pos Q ρ ε Y) : Near pos Q ρ ε Yᵀ :=
  fun i j hij => h j i hij.symm

omit [Fintype ι] [DecidableEq ι] in
lemma Bd.sub {B₁ B₂ : ℝ} (h : Bd B₁ Y) (h' : Bd B₂ Z) : Bd (B₁ + B₂) (Y - Z) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))

omit [Fintype ι] [DecidableEq ι] in
lemma Bd.transpose (h : Bd B Y) : Bd B Yᵀ := fun i j => h j i

omit [Fintype ι] [DecidableEq ι] in
lemma Band.transpose (h : Band pos ρ ε Y) : Band pos ρ ε Yᵀ :=
  fun i j hij => h j i (by rwa [QD.Lib.SupDist.supDist_comm])

lemma Bd.of_norm (h : ‖Y‖ ≤ B) : Bd B Y := fun i j => (QD.Lib.Walk.norm_entry_le_norm Y i j).trans h

/-- The operator norm is at most the number of indices times the largest entry. -/
lemma norm_le_of_bd (h : Bd B Y) (hB : 0 ≤ B) (hc : (Fintype.card ι : ℝ) ≤ c) : ‖Y‖ ≤ c * B := by
  have h1 : ‖Y‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * B) ^ 2 := by
    refine (QD.Lib.MatrixNorms.norm_sq_le_sum Y).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  exact (le_of_sq_le_sq h1 (mul_nonneg (Nat.cast_nonneg _) hB)).trans (mul_le_mul_of_nonneg_right hc hB)

omit [DecidableEq ι] in
/-- A sum over the indices of terms bounded by `t`. -/
lemma norm_sum_le_card {f : ι → ℂ} {t : ℝ} (h : ∀ i, ‖f i‖ ≤ t) (ht : 0 ≤ t) (hc : (Fintype.card ι : ℝ) ≤ c) :
    ‖∑ i, f i‖ ≤ c * t := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ht

omit [DecidableEq ι] in
lemma Bd.mul {B₁ B₂ : ℝ} (h : Bd B₁ Y) (h' : Bd B₂ Z) (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (hc : (Fintype.card ι : ℝ) ≤ c) :
    Bd (c * (B₁ * B₂)) (Y * Z) := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_le_card (fun k => ?_) (mul_nonneg h₁ h₂) hc
  rw [norm_mul]
  exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) h₁

omit [DecidableEq ι] in
lemma Band.mul {β₁ β₂ ε₁ ε₂ B₁ B₂ : ℝ} (h : Band pos β₁ ε₁ Y) (h' : Band pos β₂ ε₂ Z) (hY : Bd B₁ Y) (hZ : Bd B₂ Z)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hc : (Fintype.card ι : ℝ) ≤ c) :
    Band pos (β₁ + β₂) (c * (ε₁ * B₂ + B₁ * ε₂)) (Y * Z) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine norm_sum_le_card (fun k => ?_) (add_nonneg (mul_nonneg hε₁ hB₂) (mul_nonneg hB₁ hε₂)) hc
  rw [norm_mul]
  have h2 : (supDist (pos i) (pos j) : ℝ) ≤ supDist (pos i) (pos k) + supDist (pos k) (pos j) := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle (pos i) (pos k) (pos j)
  by_cases h3 : β₁ < supDist (pos i) (pos k)
  · exact (mul_le_mul (h i k h3) (hZ k j) (norm_nonneg _) hε₁).trans (le_add_of_nonneg_right (mul_nonneg hB₁ hε₂))
  · have h4 : β₂ < supDist (pos k) (pos j) := by linarith [not_lt.1 h3]
    exact (mul_le_mul (hY i k) (h' k j h4) (norm_nonneg _) hB₁).trans (le_add_of_nonneg_left (mul_nonneg hε₁ hB₂))

omit [DecidableEq ι] in
lemma Near.mul_band (h : Near pos Q ρ ε Y) (h' : Band pos β ε' Z) (hY : Bd B Y) (hZ : Bd B' Z) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hβ : 0 ≤ β) (hc : (Fintype.card ι : ℝ) ≤ c) :
    Near pos Q (ρ + β) (c * (ε * B' + B * ε')) (Y * Z) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine norm_sum_le_card (fun k => ?_) (add_nonneg (mul_nonneg hε hB') (mul_nonneg hB hε')) hc
  rw [norm_mul]
  have first : Far pos Q ρ i ∨ Far pos Q ρ k →
      ‖Y i k‖ * ‖Z k j‖ ≤ ε * B' + B * ε' := fun hfar =>
    (mul_le_mul (h i k hfar) (hZ k j) (norm_nonneg _) hε).trans (le_add_of_nonneg_right (mul_nonneg hB hε'))
  rcases hij with hi | hj
  · exact first (Or.inl (hi.mono (le_add_of_nonneg_right hβ)))
  by_cases hk : Far pos Q ρ k
  · exact first (Or.inr hk)
  have h4 : β < supDist (pos k) (pos j) := by
    by_contra h5
    exact hk (far_of_far_add hj (not_lt.1 h5))
  exact (mul_le_mul (hY i k) (h' k j h4) (norm_nonneg _) hB).trans (le_add_of_nonneg_left (mul_nonneg hε hB'))

omit [DecidableEq ι] in
lemma Near.band_mul (h : Near pos Q ρ ε Y) (h' : Band pos β ε' Z) (hY : Bd B Y) (hZ : Bd B' Z) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hβ : 0 ≤ β) (hc : (Fintype.card ι : ℝ) ≤ c) :
    Near pos Q (ρ + β) (c * (ε * B' + B * ε')) (Z * Y) := by
  have := (h.transpose.mul_band h'.transpose hY.transpose hZ.transpose hε hε' hB hB' hβ hc).transpose
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at this

/-! ### Site functions -/

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The values of `f` at sites farther than `ρ` from `Q` are at most `ε`. -/
def VNear (Q : Finset (Fin 3 → ℤ)) (ρ ε : ℝ) (f : Λ → ℂ) : Prop := ∀ x : Λ, Far Subtype.val Q ρ x → ‖f x‖ ≤ ε

lemma VNear.mulVec {f : Λ → ℂ} {F : ℝ} {Z : Matrix Λ Λ ℂ} (h : VNear Q ρ ε f) (hf : ∀ x, ‖f x‖ ≤ F)
    (h' : Band Subtype.val β ε' Z) (hZ : Bd B Z) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hc : (Fintype.card Λ : ℝ) ≤ c) : VNear Q (ρ + β) (c * (B * ε + ε' * F)) (Z *ᵥ f) := by
  intro x hx
  refine norm_sum_le_card (fun y => ?_) (add_nonneg (mul_nonneg hB hε) (mul_nonneg hε' hF)) hc
  rw [norm_mul]
  by_cases hy : Far Subtype.val Q ρ y
  · exact (mul_le_mul (hZ x y) (h y hy) (norm_nonneg _) hB).trans (le_add_of_nonneg_right (mul_nonneg hε' hF))
  have h4 : β < supDist x.1 y.1 := by
    by_contra h5
    rw [QD.Lib.SupDist.supDist_comm] at h5
    exact hy (far_of_far_add (pos := Subtype.val) hx (not_lt.1 h5))
  exact (mul_le_mul (h' x y h4) (hf y) (norm_nonneg _) hε').trans (le_add_of_nonneg_left (mul_nonneg hB hε))

/-! ### Traces and two-resolvent matrices -/

variable {M : ℕ}

lemma norm_twoRes_apply_le {σ : Type*} {G G' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {x y : σ} {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : ∀ a b, ‖G (x, a) (y, b)‖ ≤ u) (h' : ∀ a b, ‖G' (y, b) (x, a)‖ ≤ v) :
    ‖twoRes G G' x y‖ ≤ M * (u * v) := by
  have h1 : ‖∑ a, ∑ b, G (x, a) (y, b) * G' (y, b) (x, a)‖ ≤ M * (M * (u * v)) := by
    refine norm_sum_le_card (fun a => ?_) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu hv)) (by simp)
    refine norm_sum_le_card (fun b => ?_) (mul_nonneg hu hv) (by simp)
    rw [norm_mul]
    exact mul_le_mul (h a b) (h' a b) (norm_nonneg _) hu
  rw [twoRes, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
  rcases eq_or_ne (M : ℝ) 0 with h0 | h0
  · simp [h0]
  rw [inv_mul_cancel_left₀ h0]

lemma norm_siteTrace_le {σ : Type*} {Z : Matrix (σ × Fin M) (σ × Fin M) ℂ} {x : σ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ a, ‖Z (x, a) (x, a)‖ ≤ u) : ‖siteTrace Z x‖ ≤ u := by
  have h1 : ‖∑ a, Z (x, a) (x, a)‖ ≤ M * u := norm_sum_le_card h hu (by simp)
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
  rcases eq_or_ne (M : ℝ) 0 with h0 | h0
  · simp [h0, hu]
  rw [inv_mul_cancel_left₀ h0]

end QD.M9Locality
