module

public import QD.Lib.Approx
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixNorms
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.Schur

/-!
# Lemma 14.20: local comparison of site matrices of a cube and of a subcube

proof of Lemma 14.20 ("Each retained product has range `O_N(J² log n)` and sees the same grid, trace and
inverse to the chosen precision in a box of radius `10J^9` about the center"). A matrix of a subcube `Λ₂ ⊆ Λ` is extended by
zero to `Λ` (`ext`); two matrices of `Λ` are compared on the rows of a ball by `‖cut (ball x ρ) * (A - A')‖`. Products of
matrices of finite range compare factor by factor (`norm_cut_mul_sub_le`), the radius growing by the range.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The sites within `ℓ^∞` distance `ρ` of `x`. -/
def ball (x : Fin 3 → ℤ) (ρ : ℝ) : Set (Fin 3 → ℤ) := {y | (supDist y x : ℝ) ≤ ρ}

lemma mem_ball {x y : Fin 3 → ℤ} {ρ : ℝ} : y ∈ ball x ρ ↔ (supDist y x : ℝ) ≤ ρ := Iff.rfl

lemma ball_mono {x : Fin 3 → ℤ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : ball x ρ ⊆ ball x ρ' := fun _ hy => le_trans hy h

/-- The diagonal projection onto the sites of `R`. -/
noncomputable def cut (R : Set (Fin 3 → ℤ)) : Matrix Λ Λ ℂ :=
  Matrix.diagonal fun y => R.indicator 1 y.1

lemma cut_apply (R : Set (Fin 3 → ℤ)) (y w : Λ) :
    (cut R : Matrix Λ Λ ℂ) y w = if y = w then R.indicator 1 y.1 else 0 := by
  rw [cut, Matrix.diagonal_apply]

lemma norm_cut_le (R : Set (Fin 3 → ℤ)) : ‖(cut R : Matrix Λ Λ ℂ)‖ ≤ 1 :=
  QD.Lib.norm_diagonal_le zero_le_one fun y => by
    by_cases h : y.1 ∈ R <;> simp [Set.indicator, h]

lemma cut_mul_cut (R R' : Set (Fin 3 → ℤ)) :
    (cut R : Matrix Λ Λ ℂ) * cut R' = cut (R ∩ R') := by
  rw [cut, cut, cut, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  by_cases h : y.1 ∈ R <;> by_cases h' : y.1 ∈ R' <;> simp [Set.indicator, h, h']

lemma cut_congr {R R' : Set (Fin 3 → ℤ)} (h : ∀ y : Λ, y.1 ∈ R ↔ y.1 ∈ R') :
    (cut R : Matrix Λ Λ ℂ) = cut R' := by
  rw [cut, cut]
  congr 1
  funext y
  by_cases hy : y.1 ∈ R
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((h y).1 hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h' => hy ((h y).2 h')]

/-- Restricting to a smaller ball decreases the restricted norm. -/
lemma norm_cut_mono (x : Fin 3 → ℤ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (D : Matrix Λ Λ ℂ) :
    ‖cut (ball x ρ) * D‖ ≤ ‖cut (ball x ρ') * D‖ := by
  have e : (cut (ball x ρ) : Matrix Λ Λ ℂ) = cut (ball x ρ) * cut (ball x ρ') := by
    rw [cut_mul_cut, Set.inter_eq_left.2 (ball_mono h)]
  rw [e, Matrix.mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le _))

lemma norm_cut_mul_le (R : Set (Fin 3 → ℤ)) (D : Matrix Λ Λ ℂ) : ‖cut R * D‖ ≤ ‖D‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le _))

lemma norm_mul_cut_le (R : Set (Fin 3 → ℤ)) (D : Matrix Λ Λ ℂ) : ‖D * cut R‖ ≤ ‖D‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_cut_le _))

/-- A matrix of range `r` maps the rows of a ball into the columns of the ball enlarged by `r`. -/
lemma cut_mul_of_rng {A : Matrix Λ Λ ℂ} {r : ℝ} (hA : Rng id r A) (x : Fin 3 → ℤ) (ρ : ℝ) :
    cut (ball x ρ) * A = cut (ball x ρ) * A * cut (ball x (ρ + r)) := by
  ext y w
  simp only [cut, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hA0 : A y w = 0
  · simp [hA0]
  by_cases hy : y.1 ∈ ball x ρ
  · have hw : w.1 ∈ ball x (ρ + r) := by
      have h1 : (supDist y.1 w.1 : ℝ) ≤ r := hA y w hA0
      have h2 : (supDist w.1 x : ℝ) ≤ supDist w.1 y.1 + supDist y.1 x := by
        exact_mod_cast QD.Lib.Walk.supDist_triangle w.1 y.1 x
      rw [QD.Lib.SupDist.supDist_comm w.1 y.1] at h2
      rw [mem_ball] at hy ⊢
      linarith
    rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hy, zero_mul, zero_mul]

/-- **The product rule.** -/
lemma norm_cut_mul_sub_le {A A' B B' : Matrix Λ Λ ℂ} {r : ℝ} (hA' : Rng id r A') (x : Fin 3 → ℤ) (ρ : ℝ) :
    ‖cut (ball x ρ) * (A * B - A' * B')‖ ≤
      ‖cut (ball x ρ) * (A - A')‖ * ‖B‖ + ‖A'‖ * ‖cut (ball x (ρ + r)) * (B - B')‖ := by
  have e : cut (ball x ρ) * (A * B - A' * B') =
      cut (ball x ρ) * (A - A') * B + cut (ball x ρ) * A' * (cut (ball x (ρ + r)) * (B - B')) := by
    rw [← Matrix.mul_assoc, ← cut_mul_of_rng hA' x ρ]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_cut_mul_le _ _) (norm_nonneg _))

/-! ### Extension by zero -/

/-- The inclusion of the sites of `Λ₂ ⊆ Λ`. -/
def incl (_h : Λ₂ ⊆ Λ) : Matrix Λ Λ₂ ℂ := fun y w => if y.1 = w.1 then 1 else 0

/-- A matrix of the subcube, extended by zero to `Λ`. -/
noncomputable def ext (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) : Matrix Λ Λ ℂ :=
  incl h * A * (incl h)ᴴ

lemma incl_conj_mul (h : Λ₂ ⊆ Λ) : (incl h)ᴴ * incl h = 1 := by
  ext w w'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨w.1, h w.2⟩]
  · simp only [Matrix.conjTranspose_apply, incl, ite_true, star_one, one_mul]
    by_cases hw : w = w'
    · rw [ite_eq_left (congrArg Subtype.val hw), ite_eq_left hw]
    · rw [ite_eq_right fun e => hw (Subtype.ext e), ite_eq_right hw]
  · intro y _ hy
    have : ¬ y.1 = w.1 := fun e => hy (Subtype.ext e)
    simp [Matrix.conjTranspose_apply, incl, this]
  · exact fun h' => absurd (Finset.mem_univ _) h'

lemma norm_incl_le (h : Λ₂ ⊆ Λ) : ‖incl h‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (incl h)
  rw [incl_conj_mul] at e
  have h1 : ‖incl h‖ * ‖incl h‖ ≤ 1 := e ▸ norm_one_le
  nlinarith [norm_nonneg (incl h)]

lemma norm_ext_le (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) : ‖ext h A‖ ≤ ‖A‖ := by
  rw [ext]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  have h1 := norm_incl_le h
  calc ‖incl h * A‖ * ‖incl h‖ ≤ (‖incl h‖ * ‖A‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) h1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖A‖ := by nlinarith [norm_nonneg A]

lemma ext_mul (h : Λ₂ ⊆ Λ) (A B : Matrix Λ₂ Λ₂ ℂ) : ext h (A * B) = ext h A * ext h B := by
  simp only [ext, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (incl h)ᴴ (incl h), incl_conj_mul, Matrix.one_mul]

lemma ext_add (h : Λ₂ ⊆ Λ) (A B : Matrix Λ₂ Λ₂ ℂ) : ext h (A + B) = ext h A + ext h B := by
  simp only [ext, Matrix.mul_add, Matrix.add_mul]

lemma ext_sub (h : Λ₂ ⊆ Λ) (A B : Matrix Λ₂ Λ₂ ℂ) : ext h (A - B) = ext h A - ext h B := by
  simp only [ext, Matrix.mul_sub, Matrix.sub_mul]

lemma ext_smul (h : Λ₂ ⊆ Λ) (c : ℂ) (A : Matrix Λ₂ Λ₂ ℂ) : ext h (c • A) = c • ext h A := by
  simp only [ext, Matrix.mul_smul, Matrix.smul_mul]

lemma ext_zero (h : Λ₂ ⊆ Λ) : ext h (0 : Matrix Λ₂ Λ₂ ℂ) = 0 := by
  simp only [ext, Matrix.mul_zero, Matrix.zero_mul]

lemma mul_incl_conj_apply (h : Λ₂ ⊆ Λ) (B : Matrix Λ Λ₂ ℂ) (y w : Λ) :
    (B * (incl h)ᴴ) y w = if hw : w.1 ∈ Λ₂ then B y ⟨w.1, hw⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hw : w.1 ∈ Λ₂
  · rw [dite_eq_left hw, Finset.sum_eq_single ⟨w.1, hw⟩]
    · simp [Matrix.conjTranspose_apply, incl]
    · intro u _ hu
      have : ¬ w.1 = u.1 := fun e => hu (Subtype.ext e.symm)
      simp [Matrix.conjTranspose_apply, incl, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [dite_eq_right hw]
    refine Finset.sum_eq_zero fun u _ => ?_
    have : ¬ w.1 = u.1 := fun e => hw (e ▸ u.2)
    simp [Matrix.conjTranspose_apply, incl, this]

lemma incl_mul_apply (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) (y : Λ) (v : Λ₂) :
    (incl h * A) y v = if hy : y.1 ∈ Λ₂ then A ⟨y.1, hy⟩ v else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : y.1 ∈ Λ₂
  · rw [dite_eq_left hy, Finset.sum_eq_single ⟨y.1, hy⟩]
    · simp [incl]
    · intro u _ hu
      have : ¬ y.1 = u.1 := fun e => hu (Subtype.ext e.symm)
      simp [incl, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [dite_eq_right hy]
    refine Finset.sum_eq_zero fun u _ => ?_
    have : ¬ y.1 = u.1 := fun e => hy (e ▸ u.2)
    simp [incl, this]

lemma ext_apply (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) (y w : Λ) :
    ext h A y w = if hy : y.1 ∈ Λ₂ then if hw : w.1 ∈ Λ₂ then A ⟨y.1, hy⟩ ⟨w.1, hw⟩ else 0 else 0 := by
  rw [ext, mul_incl_conj_apply]
  by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [incl_mul_apply, hy, hw]

lemma ext_one (h : Λ₂ ⊆ Λ) : ext h (1 : Matrix Λ₂ Λ₂ ℂ) = cut (Λ₂ : Set (Fin 3 → ℤ)) := by
  ext y w
  rw [ext_apply, cut_apply]
  by_cases e : y = w
  · subst e
    by_cases hy : y.1 ∈ Λ₂ <;> simp [hy, Set.indicator]
  · have e' : ∀ (hy : y.1 ∈ Λ₂) (hw : w.1 ∈ Λ₂), (⟨y.1, hy⟩ : Λ₂) ≠ ⟨w.1, hw⟩ := fun _ _ h' =>
      e (Subtype.ext (Subtype.mk.inj h'))
    by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [hy, hw, e, e']

lemma rng_ext (h : Λ₂ ⊆ Λ) {r : ℝ} {A : Matrix Λ₂ Λ₂ ℂ} (hA : Rng id r A) : Rng id r (ext h A) := by
  intro y w hyw
  by_cases hy : y.1 ∈ Λ₂
  · by_cases hw : w.1 ∈ Λ₂
    · exact hA ⟨y.1, hy⟩ ⟨w.1, hw⟩ (by rwa [ext_apply, dite_eq_left hy, dite_eq_left hw] at hyw)
    · exact absurd (by rw [ext_apply, dite_eq_left hy, dite_eq_right hw]) hyw
  · exact absurd (by rw [ext_apply, dite_eq_right hy]) hyw

lemma ext_transpose (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) : (ext h A)ᵀ = ext h Aᵀ := by
  ext y w
  rw [Matrix.transpose_apply, ext_apply, ext_apply]
  by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [hy, hw]

/-- On rows of `Λ₂` the extended identity is the identity. -/
lemma cut_mul_ext_one (h : Λ₂ ⊆ Λ) {R : Set (Fin 3 → ℤ)} (hR : ∀ y : Λ, y.1 ∈ R → y.1 ∈ Λ₂) :
    cut R * ext h (1 : Matrix Λ₂ Λ₂ ℂ) = cut R := by
  rw [ext_one, cut_mul_cut]
  exact cut_congr fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, hR y hy⟩⟩

/-! ### Truncation at a distance -/

/-- The entries of `A` at distance at most `r`. -/
noncomputable def trunc (r : ℝ) (A : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  fun y w => if (supDist y.1 w.1 : ℝ) ≤ r then A y w else 0

lemma rng_trunc (r : ℝ) (A : Matrix Λ Λ ℂ) : Rng id r (trunc r A) := by
  intro y w hyw
  by_contra h
  exact hyw (ite_eq_right h)

lemma trunc_sub (r : ℝ) (A B : Matrix Λ Λ ℂ) : trunc r (A - B) = trunc r A - trunc r B := by
  ext y w
  simp only [trunc, Matrix.sub_apply]
  split_ifs <;> simp

lemma trunc_ext (h : Λ₂ ⊆ Λ) (r : ℝ) (A : Matrix Λ₂ Λ₂ ℂ) : trunc r (ext h A) = ext h (trunc r A) := by
  ext y w
  rw [trunc, ext_apply, ext_apply]
  by_cases hy : y.1 ∈ Λ₂ <;> by_cases hw : w.1 ∈ Λ₂ <;> simp [hy, hw, trunc]

/-- The far part of `A` is bounded by its absolute row and column sums beyond `r` (Schur). -/
lemma norm_sub_trunc_le (r : ℝ) (A : Matrix Λ Λ ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ y, ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)), ‖A y w‖ ≤ B)
    (hcol : ∀ w, ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)), ‖A y w‖ ≤ B) :
    ‖A - trunc r A‖ ≤ B := by
  have e : ∀ y w, (A - trunc r A) y w = if r < (supDist y.1 w.1 : ℝ) then A y w else 0 := by
    intro y w
    simp only [Matrix.sub_apply, trunc]
    by_cases h : (supDist y.1 w.1 : ℝ) ≤ r
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), sub_self]
    · rw [ite_eq_right h, ite_eq_left (not_le.1 h), sub_zero]
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ hB (fun y => ?_) fun w => ?_
  · refine le_trans (le_of_eq ?_) (hrow y)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => by rw [e]; split_ifs <;> simp
  · refine le_trans (le_of_eq ?_) (hcol w)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [e]; split_ifs <;> simp

/-- The restricted norm is at most the Frobenius norm of the restricted rows. -/
lemma norm_cut_mul_le_entry (R : Set (Fin 3 → ℤ)) (D : Matrix Λ Λ ℂ) {e : ℝ} (he : 0 ≤ e)
    (hD : ∀ y w : Λ, y.1 ∈ R → ‖D y w‖ ≤ e) : ‖cut R * D‖ ≤ Λ.card * e := by
  have hsq := QD.Lib.MatrixNorms.norm_sq_le_sum (cut R * D)
  have hent : ∀ y w : Λ, ‖((cut R : Matrix Λ Λ ℂ) * D) y w‖ ≤ e := by
    intro y w
    rw [cut, Matrix.diagonal_mul]
    by_cases hy : y.1 ∈ R
    · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
      exact hD y w hy
    · rw [Set.indicator_of_notMem hy, zero_mul, norm_zero]
      exact he
  have h2 : ∑ y : Λ, ∑ w : Λ, ‖((cut R : Matrix Λ Λ ℂ) * D) y w‖ ^ 2 ≤ ((Λ.card : ℝ) * e) ^ 2 := by
    calc ∑ y : Λ, ∑ w : Λ, ‖((cut R : Matrix Λ Λ ℂ) * D) y w‖ ^ 2 ≤ ∑ _y : Λ, ∑ _w : Λ, e ^ 2 :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun w _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hent y w) 2
      _ = ((Λ.card : ℝ) * e) ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
          simp only [nsmul_eq_mul]
          ring
  exact le_of_sq_le_sq (hsq.trans h2) (mul_nonneg (Nat.cast_nonneg _) he)

end QD.Lib.M9FullCore
