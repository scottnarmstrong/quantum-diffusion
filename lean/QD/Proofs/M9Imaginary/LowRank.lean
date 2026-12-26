module

public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Defs.M1.Matrices
public import QD.Lib.BlockSchur
public import QD.Lib.SchattenNorm
public import QD.Lib.SingularEig

/-!
# Lemma 14.7: coordinate projections, the low-rank splitting from the minors, and the norm on few sites

proof of Lemma 14.7. If every minor of order `a` of `G_{𝒜𝒜}` is small then `s_a(G_{𝒜𝒜})` is small
(`ExteriorPowerFormula`), so `G_{𝒜𝒜}` is a matrix of rank at most `a` plus one of small norm (`exists_split`). A matrix
restricted to few sites has norm at most the number of sites times its largest block (`norm_sites_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Imaginary

/-! ### Coordinate projections -/

section Ind

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal projection onto a set of coordinates. -/
def ind (B : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal fun p => if p ∈ B then 1 else 0

lemma norm_ind_le (B : Finset n) : ‖ind B‖ ≤ 1 := by
  rw [ind, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
  split_ifs <;> simp

lemma ind_mul_ind_of_subset {B C : Finset n} (h : B ⊆ C) : ind B * ind C = ind B ∧ ind C * ind B = ind B := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ind, ind, Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases hp : p ∈ B
    · simp [hp, h hp]
    · simp [hp]

omit [Fintype n] in
lemma ind_conjTranspose (B : Finset n) : (ind B)ᴴ = ind B := by
  rw [ind, Matrix.diagonal_conjTranspose]
  refine congrArg _ (funext fun p => ?_)
  rw [Pi.star_apply]
  split_ifs <;> simp

lemma ind_compress_apply (B : Finset n) (Z : Matrix n n ℂ) (p q : n) :
    (ind B * Z * ind B) p q = if p ∈ B ∧ q ∈ B then Z p q else 0 := by
  rw [ind, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : p ∈ B <;> by_cases hq : q ∈ B <;> simp [hp, hq]

/-- The norm of a matrix squeezed between two projections. -/
lemma norm_ind_sandwich_le (B C : Finset n) (Z : Matrix n n ℂ) : ‖ind B * Z * ind C‖ ≤ ‖Z‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_ind_le C)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_ind_le B))

end Ind

/-! ### The splitting from the minors -/

/-- If all minors of order `a` of `G` on the coordinates `B` are at most `t` and `|B|^a t ≤ τ^a`, then the compression of `G`
to `B` is a matrix of rank at most `a` plus one of norm at most `τ` (proof of Lemma 14.7). -/
lemma exists_split (hE : QD.ExteriorPowerFormula.Stmt) {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ)
    (B : Finset n) {a : ℕ} (ha : 0 < a) {t τ : ℝ} (ht0 : 0 ≤ t) (hτ : 0 ≤ τ)
    (hmin : ∀ f g : Fin a ↪ B, ‖(G.submatrix (fun i => (f i : n)) (fun i => (g i : n))).det‖ ≤ t)
    (ht : (B.card : ℝ) ^ a * t ≤ τ ^ a) :
    ∃ F N : Matrix n n ℂ, ind B * G * ind B = F + N ∧ F.rank ≤ a ∧ ‖N‖ ≤ τ := by
  set Z : Matrix B B ℂ := G.submatrix (fun i => (i : n)) (fun i => (i : n)) with hZ
  set s := (Matrix.toEuclideanLin Z).singularValues with hs
  have hs0 : ∀ j, 0 ≤ s j := (Matrix.toEuclideanLin Z).singularValues_nonneg
  have hcard : (Fintype.card (Fin a ↪ B) : ℝ) ≤ (B.card : ℝ) ^ a := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hprod : ∏ j ∈ Finset.range a, s j ≤ τ ^ a := by
    have h1 := (hE B B B).2.2.1 a Z
    have h2 : ∑ f : Fin a ↪ B, ∑ g : Fin a ↪ B, ‖(Z.submatrix f g).det‖ ^ 2 ≤ ((B.card : ℝ) ^ a * t) ^ 2 := by
      refine (Finset.sum_le_sum fun (f : Fin a ↪ B) _ => Finset.sum_le_sum fun (g : Fin a ↪ B) _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hmin f g) 2).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_pow, sq ((B.card : ℝ) ^ a), mul_assoc]
      exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)
    have h3 : (a.factorial : ℝ) * ∏ j ∈ Finset.range a, s j ≤ (B.card : ℝ) ^ a * t :=
      (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => hs0 j))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ht0) two_ne_zero).1 (h1.trans h2)
    refine le_trans (le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => hs0 j) ?_) (h3.trans ht)
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos a)
  have hlast : s (a - 1) ≤ τ := by
    have h1 : s (a - 1) ^ a ≤ ∏ j ∈ Finset.range a, s j := by
      have h2 := Finset.prod_le_prod₀ (s := Finset.range a) (f := fun _ => s (a - 1)) (g := fun j => s j)
        (fun _ _ => hs0 _) fun j hj => (Matrix.toEuclideanLin Z).singularValues_antitone
          (by have := Finset.mem_range.1 hj; omega)
      simpa using h2
    exact (pow_le_pow_iff_left₀ (hs0 _) hτ ha.ne').1 (h1.trans hprod)
  have hsv : QD.Lib.SchattenNorm.sv Z (a - 1) ≤ τ := by
    by_cases hk : a - 1 < Fintype.card B
    · have h1 : QD.Lib.SchattenNorm.sv Z (a - 1) = s (a - 1) := by
        refine (pow_left_inj₀ (QD.Lib.SchattenNorm.sv_nonneg _ _) (hs0 _) two_ne_zero).1 ?_
        rw [QD.Lib.SchattenNorm.sv_sq Z hk, QD.Lib.SingularEig.eigenvalues₀_eq_sq]
      rw [h1]
      exact hlast
    · rw [QD.Lib.SchattenNorm.sv_of_le Z (Nat.le_of_not_lt hk)]
      exact hτ
  obtain ⟨R, hR, hRn⟩ := QD.Lib.SchattenNorm.exists_rank_le_norm_sub_le Z (a - 1)
  set E : Matrix n B ℂ := (1 : Matrix n n ℂ).submatrix id (fun i => (i : n)) with hEdef
  have hEE : Eᴴ * E = 1 := by
    rw [hEdef, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one _ Subtype.val_injective
  have hEn : ‖E‖ ≤ 1 := by
    have h1 : ‖(1 : Matrix B B ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
    rw [← hEE, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
    exact (mul_self_le_mul_self_iff (norm_nonneg E) zero_le_one).2 (by rwa [mul_one])
  have hEZ : E * Z * Eᴴ = ind B * G * ind B := by
    have hmul : ∀ (p : n) (i : B), E p i = if p = i.1 then 1 else 0 := fun _ _ => by
      rw [hEdef, Matrix.submatrix_apply, Matrix.one_apply, id]
    ext p q
    rw [ind_compress_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hmul, ite_mul, one_mul, zero_mul]
    by_cases hp : p ∈ B
    · have h1 : ∀ j : B, (∑ i : B, if p = i.1 then Z i j else 0) = Z ⟨p, hp⟩ j := by
        intro j
        rw [Finset.sum_eq_single (⟨p, hp⟩ : B)]
        · exact ite_eq_left rfl
        · exact fun i _ hi => ite_eq_right fun h => hi (Subtype.ext h.symm)
        · exact fun h => (h (Finset.mem_univ _)).elim
      simp_rw [h1]
      by_cases hq : q ∈ B
      · rw [ite_eq_left ⟨hp, hq⟩, Finset.sum_eq_single (⟨q, hq⟩ : B)]
        · rw [ite_eq_left rfl, star_one, mul_one, hZ, Matrix.submatrix_apply]
        · intro j _ hj
          rw [ite_eq_right fun h => hj (Subtype.ext h.symm), star_zero, mul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right fun h => hq h.2]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right fun h => hq (by rw [h]; exact j.2), star_zero, mul_zero]
    · rw [ite_eq_right fun h => hp h.1]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hp (by rw [h]; exact i.2), zero_mul]
  refine ⟨E * R * Eᴴ, E * (Z - R) * Eᴴ, ?_, ?_, ?_⟩
  · rw [← hEZ, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
  · exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hR.trans (Nat.sub_le _ _))
  · have h1 : ‖Eᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose E).le.trans hEn
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hEn).trans ?_)
    exact hRn.trans hsv

/-! ### Few sites -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orbitals of the sites of `U`. -/
def orbOf (M : ℕ) (U : Finset Λ) : Finset (Λ × Fin M) :=
  Finset.univ.filter fun p => p.1 ∈ U

lemma mem_orbOf {U : Finset Λ} {p : Λ × Fin M} : p ∈ orbOf M U ↔ p.1 ∈ U := by
  simp [orbOf]

lemma orbOf_mono {U V : Finset Λ} (h : U ⊆ V) : orbOf M U ⊆ orbOf M V := fun _ hp =>
  mem_orbOf.2 (h (mem_orbOf.1 hp))

/-- The number of orbitals of `U`. -/
lemma card_orbOf (U : Finset Λ) : (orbOf M U).card = U.card * M := by
  have h : orbOf M U = U ×ˢ Finset.univ := by
    ext p
    simp [orbOf]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- A matrix on the orbitals of few sites has norm at most the number of sites times its largest block. -/
lemma norm_sites_le (U : Finset Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x y, ‖block Z x y‖ ≤ b) : ‖ind (orbOf M U) * Z * ind (orbOf M U)‖ ≤ U.card * b := by
  have hK : ∀ x y : Λ, (0 : ℝ) ≤ if x ∈ U ∧ y ∈ U then b else 0 := fun x y => by
    split_ifs
    exacts [hb, le_rfl]
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun x y => if x ∈ U ∧ y ∈ U then b else 0) _
    (mul_nonneg (Nat.cast_nonneg _) hb) hK (fun x y => ite_congr (propext and_comm) (fun _ => rfl) fun _ => rfl)
    (fun x => ?_) fun x y => ?_
  · refine (Finset.sum_le_sum fun y _ => show (if x ∈ U ∧ y ∈ U then b else 0) ≤ if y ∈ U then b else 0 by
      by_cases hy : y ∈ U <;> by_cases hx : x ∈ U <;> simp [hx, hy, hb]).trans_eq ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  · have e : block (ind (orbOf M U) * Z * ind (orbOf M U)) x y = if x ∈ U ∧ y ∈ U then block Z x y else 0 := by
      ext i j
      rw [block, ind_compress_apply]
      simp only [mem_orbOf]
      split_ifs
      exacts [rfl, rfl]
    rw [e]
    split_ifs
    · exact h x y
    · rw [norm_zero]

end QD.M9Imaginary
