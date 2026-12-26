module

public import QD.Lib.TransposeBasics
public import QD.Lib.Schur
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemma 16.7: comparison of a matrix on a cube with a matrix on a smaller cube, near its centre

The argument of the proof of Lemma 16.7 (the auxiliary cubes agree with the large cube in their interiors, and the
inverse in (16.2) preserves this). For matrices `A` on `α` and `B` on `β ⊆ α`, `Loc G A B r K m ε` says that both have
norm at most `K`, both have commutators of norm at most `m` with every Lipschitz function, and `A`, `B` (and their transposes)
agree up to `ε` on the vectors supported within distance `r` of the centre. The property is preserved by sums, products,
transposes and inverses.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The commutator of a matrix with the multiplication by a function. -/
def comm (φ : α → ℝ) (A : Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.diagonal (fun a => (φ a : ℂ)) * A - A * Matrix.diagonal (fun a => (φ a : ℂ))

lemma comm_apply (φ : α → ℝ) (A : Matrix α α ℂ) (x y : α) : comm φ A x y = ((φ x - φ y : ℝ) : ℂ) * A x y := by
  rw [comm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

/-- Norm at most `K` and commutators of norm at most `m` with the functions which are Lipschitz for `d`. -/
def Nice (d : α → α → ℝ) (A : Matrix α α ℂ) (K m : ℝ) : Prop :=
  ‖A‖ ≤ K ∧ ∀ φ : α → ℝ, (∀ a a', |φ a - φ a'| ≤ d a a') → ‖comm φ A‖ ≤ m

/-- The extension by zero from `β` to `α`. -/
def extMat (ι : β → α) : Matrix α β ℂ :=
  Matrix.of fun a b => if ι b = a then 1 else 0

/-- The indicator of a set as a diagonal matrix. -/
noncomputable def ind (p : β → Prop) : Matrix β β ℂ :=
  open Classical in Matrix.diagonal fun b => if p b then 1 else 0

lemma norm_ind_le (p : β → Prop) : ‖ind p‖ ≤ 1 := by
  classical
  rw [ind, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
  split_ifs <;> simp

omit [Fintype β] [DecidableEq β] in
lemma mul_extMat (ι : β → α) (A : Matrix α α ℂ) (a : α) (b : β) : (A * extMat ι) a b = A a (ι b) := by
  simp [extMat, Matrix.mul_apply, mul_ite]

omit [Fintype α] in
lemma extMat_mul_apply {ι : β → α} (hι : Function.Injective ι) (B : Matrix β β ℂ) (b' b : β) :
    (extMat ι * B) (ι b') b = B b' b := by
  simp [extMat, Matrix.mul_apply, ite_mul, hι.eq_iff]

omit [Fintype α] [DecidableEq β] in
lemma extMat_mul_of_notMem {ι : β → α} (B : Matrix β β ℂ) {a : α} (h : ∀ b', ι b' ≠ a) (b : β) :
    (extMat ι * B) a b = 0 := by
  simp [extMat, Matrix.mul_apply, h]

omit [Fintype β] in
lemma extMat_conjTranspose_mul {ι : β → α} (hι : Function.Injective ι) : (extMat ι)ᴴ * extMat ι = 1 := by
  ext b b'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : ∀ a, (extMat ι)ᴴ b a * extMat ι a b' = if ι b = a then (if b = b' then (1 : ℂ) else 0) else 0 := by
    intro a
    simp only [extMat, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
    by_cases h1 : ι b = a
    · subst h1
      simp [hι.eq_iff, eq_comm]
    · simp [h1]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

lemma norm_extMat_le {ι : β → α} (hι : Function.Injective ι) : ‖extMat ι‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (extMat ι)
  rw [extMat_conjTranspose_mul hι] at h
  have h1 : ‖(1 : Matrix β β ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (extMat ι)]

omit [DecidableEq α] in
/-- A rectangular matrix with small entries has a small norm. -/
lemma norm_le_of_entries (A : Matrix α β ℂ) {η : ℝ} (hη : 0 ≤ η) (h : ∀ a b, ‖A a b‖ ≤ η) :
    ‖A‖ ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * η := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w := (LinearEquiv.trans Matrix.toEuclideanLin LinearMap.toContinuousLinearMap) A v with hw
  have happ : ∀ a, w a = ∑ b, A a b * v b := fun a => rfl
  have h1 : ∀ a, ‖w a‖ ≤ (Fintype.card β : ℝ) * η * ‖v‖ := by
    intro a
    rw [happ]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => (norm_mul_le _ _).trans
      (mul_le_mul (h a b) (PiLp.norm_apply_le v b) (norm_nonneg _) hη)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0]
  have h2 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast h0
  have h3 : (Fintype.card α : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((Fintype.card β : ℝ) * η * ‖v‖))
  refine h4.trans_eq ?_
  ring

/-- Schur's test for the commutators of a matrix. -/
lemma norm_comm_le {d : α → α → ℝ} (A : Matrix α α ℂ) {m : ℝ} (hm : 0 ≤ m) (hrow : ∀ x, ∑ y, ‖A x y‖ * d x y ≤ m)
    (hcol : ∀ y, ∑ x, ‖A x y‖ * d x y ≤ m) (φ : α → ℝ) (hφ : ∀ a a', |φ a - φ a'| ≤ d a a') :
    ‖comm φ A‖ ≤ m := by
  have h : ∀ x y, ‖comm φ A x y‖ ≤ ‖A x y‖ * d x y := fun x y => by
    rw [comm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hφ x y) (norm_nonneg _)
  exact QD.Lib.Schur.norm_le_of_row_col_sum _ hm (fun x => (Finset.sum_le_sum fun y _ => h x y).trans (hrow x))
    fun y => (Finset.sum_le_sum fun x _ => h x y).trans (hcol y)

lemma Nice.nonneg {d : α → α → ℝ} {A : Matrix α α ℂ} {K m : ℝ} (h : Nice d A K m) (hd : ∀ a a', 0 ≤ d a a') :
    0 ≤ K ∧ 0 ≤ m :=
  ⟨(norm_nonneg _).trans h.1, (norm_nonneg _).trans (h.2 (fun _ => 0) fun a a' => by simpa using hd a a')⟩

lemma Nice.transpose {d : α → α → ℝ} {A : Matrix α α ℂ} {K m : ℝ} (h : Nice d A K m) : Nice d Aᵀ K m := by
  refine ⟨(QD.Lib.TransposeBasics.norm_transpose_eq A).trans_le h.1, fun φ hφ => ?_⟩
  have e : comm φ Aᵀ = -(comm φ A)ᵀ := by
    ext x y
    rw [Matrix.neg_apply, Matrix.transpose_apply, comm_apply, comm_apply, Matrix.transpose_apply]
    push_cast
    ring
  rw [e, norm_neg, QD.Lib.TransposeBasics.norm_transpose_eq]
  exact h.2 φ hφ

/-- Far from the support of its argument, a matrix with small commutators gives a small value. -/
lemma norm_prop_le {d : α → α → ℝ} {D : Matrix α α ℂ} {K m : ℝ} (h : Nice d D K m) {ρ : α → ℝ}
    (hρ : ∀ a a', |ρ a - ρ a'| ≤ d a a') (r : ℝ) {w : ℝ} (hw : 0 < w) :
    ‖(1 - ind fun a => ρ a ≤ r + w) * D * ind fun a => ρ a ≤ r‖ ≤ m / w := by
  classical
  set φ : α → ℝ := fun a => min w (max 0 (ρ a - r)) with hφdef
  have hφ : ∀ a a', |φ a - φ a'| ≤ d a a' := by
    intro a a'
    refine le_trans ?_ (hρ a a')
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) (le_of_eq ?_))
    congr 1
    ring
  set P : Matrix α α ℂ := ind fun a => ρ a ≤ r with hP
  set Q : Matrix α α ℂ := 1 - ind fun a => ρ a ≤ r + w with hQ
  set F : Matrix α α ℂ := Matrix.diagonal fun a => (φ a : ℂ) with hF
  have h1 : F * P = 0 := by
    rw [hF, hP, ind, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext a
    split_ifs with h
    · have : φ a = 0 := by
        rw [hφdef]
        change min w (max 0 (ρ a - r)) = 0
        rw [max_eq_left (by linarith), min_eq_right hw.le]
      rw [this, Complex.ofReal_zero, zero_mul]
    · rw [mul_zero]
  have hQd : Q = Matrix.diagonal fun a => if ρ a ≤ r + w then 0 else 1 := by
    rw [hQ, ind, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext a
    split_ifs <;> simp
  have h2 : (w : ℂ) • Q = Q * F := by
    rw [hQd, hF, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext a
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [mul_zero, zero_mul]
    · have : φ a = w := by
        rw [hφdef]
        change min w (max 0 (ρ a - r)) = w
        rw [min_eq_left]
        exact le_max_of_le_right (by linarith [not_le.1 h])
      rw [this, mul_one, one_mul]
  have h3 : (w : ℂ) • (Q * D * P) = Q * comm φ D * P := by
    have e : comm φ D * P = F * D * P := by
      rw [comm, ← hF, sub_mul, Matrix.mul_assoc D F P, h1, Matrix.mul_zero, sub_zero]
    rw [Matrix.mul_assoc Q (comm φ D), e, ← Matrix.smul_mul, ← Matrix.smul_mul, h2]
    simp only [Matrix.mul_assoc]
  have hQ1 : ‖Q‖ ≤ 1 := by
    rw [hQd, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
    split_ifs <;> simp
  have h4 : ‖Q * comm φ D * P‖ ≤ m := by
    have hm : ‖comm φ D‖ ≤ m := h.2 φ hφ
    have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hQ1 hm (norm_nonneg _) zero_le_one))
      (norm_ind_le _) (norm_nonneg _) (by rw [one_mul]; exact hm0)).trans_eq ?_
    ring
  rw [← h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le] at h4
  rw [le_div_iff₀ hw, mul_comm]
  exact h4

/-! ### Agreement near the centre -/

/-- `A` on `α` and `B` on `β` agree up to `ε` on the vectors of `β` supported within distance `r` of the centre. -/
def Half (ι : β → α) (ρ : α → ℝ) (A : Matrix α α ℂ) (B : Matrix β β ℂ) (r ε : ℝ) : Prop :=
  ‖(A * extMat ι - extMat ι * B) * ind fun b => ρ (ι b) ≤ r‖ ≤ ε

variable {ι : β → α} {ρ : α → ℝ} {A C : Matrix α α ℂ} {B D : Matrix β β ℂ} {r r' ε ε₁ ε₂ : ℝ}

lemma Half.mono (h : Half ι ρ A B r ε) (hr : r' ≤ r) (hε : ε ≤ ε₁) : Half ι ρ A B r' ε₁ := by
  classical
  have e : (ind fun b => ρ (ι b) ≤ r') = (ind fun b => ρ (ι b) ≤ r) * ind fun b => ρ (ι b) ≤ r' := by
    rw [ind, ind, Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    by_cases h' : ρ (ι b) ≤ r'
    · simp [h', h'.trans hr]
    · simp [h']
  unfold Half at h ⊢
  rw [e, ← Matrix.mul_assoc]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul h (norm_ind_le _) (norm_nonneg _) ((norm_nonneg _).trans h)).trans ?_
  rw [mul_one]
  exact hε

lemma Half.nonneg (h : Half ι ρ A B r ε) : 0 ≤ ε :=
  (norm_nonneg _).trans h

lemma Half.add (h : Half ι ρ A B r ε₁) (h' : Half ι ρ C D r ε₂) : Half ι ρ (A + C) (B + D) r (ε₁ + ε₂) := by
  unfold Half at h h' ⊢
  have e : (A + C) * extMat ι - extMat ι * (B + D) =
      (A * extMat ι - extMat ι * B) + (C * extMat ι - extMat ι * D) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [e, Matrix.add_mul]
  exact (norm_add_le _ _).trans (add_le_add h h')

lemma Half.smul (h : Half ι ρ A B r ε) (c : ℂ) : Half ι ρ (c • A) (c • B) r (‖c‖ * ε) := by
  unfold Half at h ⊢
  have e : (c • A) * extMat ι - extMat ι * (c • B) = c • (A * extMat ι - extMat ι * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [e, Matrix.smul_mul, norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma norm_half_le (hι : Function.Injective ι) {K : ℝ} (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) :
    ‖A * extMat ι - extMat ι * B‖ ≤ 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have h1 : ‖A * extMat ι‖ ≤ K := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hA (norm_extMat_le hι) (norm_nonneg _) hK).trans_eq (mul_one K))
  have h2 : ‖extMat ι * B‖ ≤ K := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul (norm_extMat_le hι) hB (norm_nonneg _) zero_le_one).trans_eq (one_mul K))
  exact (norm_sub_le _ _).trans (by linarith)

/-- The part of `(A ∘ ext - ext ∘ B) Z` near the centre, when `Z` moves supports by little. -/
lemma norm_half_mul_le (hι : Function.Injective ι) {d : α → α → ℝ} (hρ : ∀ a a', |ρ a - ρ a'| ≤ d a a')
    {w K L m : ℝ} (hw : 0 < w) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) (h : Half ι ρ A B (r + w) ε)
    {Z : Matrix β β ℂ} (hZ : Nice (fun b b' => d (ι b) (ι b')) Z L m) :
    ‖(A * extMat ι - extMat ι * B) * Z * ind fun b => ρ (ι b) ≤ r‖ ≤ ε * L + 2 * K * (m / w) := by
  set X := A * extMat ι - extMat ι * B with hX
  set P : Matrix β β ℂ := ind fun b => ρ (ι b) ≤ r with hP
  set Q : Matrix β β ℂ := ind fun b => ρ (ι b) ≤ r + w with hQ
  have e : X * Z * P = X * Q * (Z * P) + X * ((1 - Q) * Z * P) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hZP : ‖Z * P‖ ≤ L := (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hZ.1 (norm_ind_le _) (norm_nonneg _) ((norm_nonneg _).trans hZ.1)).trans_eq (mul_one L))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h hZP (norm_nonneg _) h.nonneg)
  · have hp := norm_prop_le hZ (ρ := fun b => ρ (ι b)) (fun b b' => hρ _ _) r hw
    have hK : 0 ≤ K := (norm_nonneg _).trans hA
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_half_le hι hA hB) hp (norm_nonneg _) (mul_nonneg zero_le_two hK))

lemma Half.mul (hι : Function.Injective ι) {d : α → α → ℝ} (hρ : ∀ a a', |ρ a - ρ a'| ≤ d a a')
    {w K L m : ℝ} (hw : 0 < w) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) (h : Half ι ρ A B (r + w) ε₁)
    (h' : Half ι ρ C D r ε₂) (hD : Nice (fun b b' => d (ι b) (ι b')) D L m) :
    Half ι ρ (A * C) (B * D) r (K * ε₂ + ε₁ * L + 2 * K * (m / w)) := by
  unfold Half at h' ⊢
  have e : A * C * extMat ι - extMat ι * (B * D) =
      A * (C * extMat ι - extMat ι * D) + (A * extMat ι - extMat ι * B) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [e, Matrix.add_mul, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_half_mul_le hι hρ hw hA hB h hD))
  rw [Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA h' (norm_nonneg _) ((norm_nonneg _).trans hA))

/-! ### The calculus -/

/-- The geometry: the smaller set of sites, a distance and the distance from the centre. -/
structure Geo (α β : Type*) where
  /-- The inclusion. -/
  ι : β → α
  /-- The distance. -/
  d : α → α → ℝ
  /-- The distance from the centre. -/
  ρ : α → ℝ
  inj : Function.Injective ι
  d_nonneg : ∀ a a', 0 ≤ d a a'
  lip : ∀ a a', |ρ a - ρ a'| ≤ d a a'

/-- Both matrices are nice and they and their transposes agree near the centre. -/
structure Loc (G : Geo α β) (A : Matrix α α ℂ) (B : Matrix β β ℂ) (r K m ε : ℝ) : Prop where
  left : Nice G.d A K m
  right : Nice (fun b b' => G.d (G.ι b) (G.ι b')) B K m
  half : Half G.ι G.ρ A B r ε
  halfT : Half G.ι G.ρ Aᵀ Bᵀ r ε

variable {G : Geo α β} {K K' K₁ K₂ m m' m₁ m₂ : ℝ}

lemma Loc.nonneg (h : Loc G A B r K m ε) : 0 ≤ K ∧ 0 ≤ m ∧ 0 ≤ ε :=
  ⟨(h.left.nonneg G.d_nonneg).1, (h.left.nonneg G.d_nonneg).2, h.half.nonneg⟩

lemma Loc.mono (h : Loc G A B r K m ε) (hr : r' ≤ r) (hK : K ≤ K') (hm : m ≤ m') (hε : ε ≤ ε₁) :
    Loc G A B r' K' m' ε₁ :=
  ⟨⟨h.left.1.trans hK, fun φ hφ => (h.left.2 φ hφ).trans hm⟩,
    ⟨h.right.1.trans hK, fun φ hφ => (h.right.2 φ hφ).trans hm⟩, h.half.mono hr hε, h.halfT.mono hr hε⟩

lemma Loc.transpose (h : Loc G A B r K m ε) : Loc G Aᵀ Bᵀ r K m ε :=
  ⟨h.left.transpose, h.right.transpose, h.halfT, by
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact h.half⟩

lemma Nice.add {d : α → α → ℝ} (h : Nice d A K₁ m₁) (h' : Nice d C K₂ m₂) : Nice d (A + C) (K₁ + K₂) (m₁ + m₂) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 h'.1), fun φ hφ => ?_⟩
  have e : comm φ (A + C) = comm φ A + comm φ C := by
    unfold comm
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h.2 φ hφ) (h'.2 φ hφ))

lemma Nice.smul {d : α → α → ℝ} (h : Nice d A K m) (c : ℂ) : Nice d (c • A) (‖c‖ * K) (‖c‖ * m) := by
  refine ⟨(norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)), fun φ hφ => ?_⟩
  have e : comm φ (c • A) = c • comm φ A := by
    unfold comm
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [e]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h.2 φ hφ) (norm_nonneg _))

lemma Loc.add (h : Loc G A B r K₁ m₁ ε₁) (h' : Loc G C D r K₂ m₂ ε₂) :
    Loc G (A + C) (B + D) r (K₁ + K₂) (m₁ + m₂) (ε₁ + ε₂) :=
  ⟨h.left.add h'.left, h.right.add h'.right, h.half.add h'.half, by
    rw [Matrix.transpose_add, Matrix.transpose_add]
    exact h.halfT.add h'.halfT⟩

lemma Loc.smul (h : Loc G A B r K m ε) (c : ℂ) : Loc G (c • A) (c • B) r (‖c‖ * K) (‖c‖ * m) (‖c‖ * ε) :=
  ⟨h.left.smul c, h.right.smul c, h.half.smul c, by
    rw [Matrix.transpose_smul, Matrix.transpose_smul]
    exact h.halfT.smul c⟩

lemma Loc.sub (h : Loc G A B r K₁ m₁ ε₁) (h' : Loc G C D r K₂ m₂ ε₂) :
    Loc G (A - C) (B - D) r (K₁ + K₂) (m₁ + m₂) (ε₁ + ε₂) := by
  have := h.add (h'.smul (-1))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, norm_neg, norm_one, one_mul, one_mul,
    one_mul] at this
  exact this

lemma Nice.one {d : α → α → ℝ} : Nice d (1 : Matrix α α ℂ) 1 0 := by
  refine ⟨?_, fun φ _ => ?_⟩
  · rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  · have e : comm φ (1 : Matrix α α ℂ) = 0 := by
      rw [comm, Matrix.mul_one, Matrix.one_mul, sub_self]
    rw [e, norm_zero]

lemma Loc.one (G : Geo α β) (r : ℝ) : Loc G (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) r 1 0 0 := by
  have h : Half G.ι G.ρ (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) r 0 := by
    unfold Half
    rw [Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.zero_mul, norm_zero]
  refine ⟨Nice.one, Nice.one, h, ?_⟩
  rw [Matrix.transpose_one, Matrix.transpose_one]
  exact h

lemma Nice.mul {d : α → α → ℝ} (h : Nice d A K₁ m₁) (h' : Nice d C K₂ m₂) (hd : ∀ a a', 0 ≤ d a a') :
    Nice d (A * C) (K₁ * K₂) (K₁ * m₂ + m₁ * K₂) := by
  have hK1 := (h.nonneg hd).1
  refine ⟨(Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h.1 h'.1 (norm_nonneg _) hK1), fun φ hφ => ?_⟩
  have e : comm φ (A * C) = A * comm φ C + comm φ A * C := by
    unfold comm
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h.1 (h'.2 φ hφ) (norm_nonneg _) hK1)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (h.2 φ hφ) h'.1 (norm_nonneg _) (h.nonneg hd).2)

lemma Loc.mul {w : ℝ} (hw : 0 < w) (h : Loc G A B (r + w) K₁ m₁ ε₁) (h' : Loc G C D (r + w) K₂ m₂ ε₂) :
    Loc G (A * C) (B * D) r (K₁ * K₂) (K₁ * m₂ + m₁ * K₂)
      (K₁ * ε₂ + ε₁ * K₂ + 2 * (K₁ * m₂ + m₁ * K₂) / w) := by
  obtain ⟨k1, n1, e1⟩ := h.nonneg
  obtain ⟨k2, n2, e2⟩ := h'.nonneg
  have hr : r ≤ r + w := le_add_of_nonneg_right hw.le
  have hB := h.right.transpose
  refine ⟨h.left.mul h'.left G.d_nonneg, h.right.mul h'.right fun _ _ => G.d_nonneg _ _, ?_, ?_⟩
  · refine (Half.mul G.inj G.lip hw h.left.1 h.right.1 h.half (h'.half.mono hr le_rfl) h'.right).mono le_rfl ?_
    have h1 : 2 * K₁ * (m₂ / w) ≤ 2 * (K₁ * m₂ + m₁ * K₂) / w := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hw]
      linarith [mul_nonneg n1 k2]
    linarith
  · rw [Matrix.transpose_mul, Matrix.transpose_mul]
    refine (Half.mul G.inj G.lip hw h'.left.transpose.1 h'.right.transpose.1 h'.halfT
      (h.halfT.mono hr le_rfl) hB).mono le_rfl ?_
    have h1 : 2 * K₂ * (m₁ / w) ≤ 2 * (K₁ * m₂ + m₁ * K₂) / w := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hw]
      linarith [mul_nonneg k1 n2]
    have e : K₂ * ε₁ + ε₂ * K₁ = K₁ * ε₂ + ε₁ * K₂ := by ring
    linarith

lemma Nice.inv {d : α → α → ℝ} (h : Nice d A K m) (hA : IsUnit A) {a : ℝ} (ha : ‖A⁻¹‖ ≤ a)
    (hd : ∀ x y, 0 ≤ d x y) : Nice d A⁻¹ a (a ^ 2 * m) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  refine ⟨ha, fun φ hφ => ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have e : comm φ A⁻¹ = -(A⁻¹ * comm φ A * A⁻¹) := by
    unfold comm
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
    congr 1
    · rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [e, norm_neg]
  have hm : 0 ≤ m := (h.nonneg hd).2
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ha (h.2 φ hφ) (norm_nonneg _) ha0)) ha
    (norm_nonneg _) (mul_nonneg ha0 hm)).trans_eq ?_
  ring

lemma Half.inv (hι : Function.Injective ι) {d : α → α → ℝ} (hρ : ∀ a a', |ρ a - ρ a'| ≤ d a a')
    (hd : ∀ x y, 0 ≤ d x y) {w a : ℝ} (hw : 0 < w) (hAu : IsUnit A) (hBu : IsUnit B) (ha : ‖A⁻¹‖ ≤ a)
    (hb : ‖B⁻¹‖ ≤ a) (hA : ‖A‖ ≤ K) (hB : Nice (fun b b' => d (ι b) (ι b')) B K m)
    (h : Half ι ρ A B (r + w) ε) : Half ι ρ A⁻¹ B⁻¹ r (a ^ 2 * ε + 2 * K * a ^ 3 * m / w) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hdA := (Matrix.isUnit_iff_isUnit_det A).1 hAu
  have hdB := (Matrix.isUnit_iff_isUnit_det B).1 hBu
  have hZ := hB.inv hBu hb fun _ _ => hd _ _
  have hmain := norm_half_mul_le hι hρ hw hA hB.1 h hZ
  have e : A⁻¹ * extMat ι - extMat ι * B⁻¹ = -(A⁻¹ * ((A * extMat ι - extMat ι * B) * B⁻¹)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, neg_sub]
    congr 1
    · rw [Matrix.mul_assoc (extMat ι), Matrix.mul_nonsing_inv _ hdB, Matrix.mul_one]
    · rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mul]
  unfold Half
  rw [e, Matrix.neg_mul, norm_neg, Matrix.mul_assoc]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul ha hmain (norm_nonneg _) ha0).trans_eq ?_)
  ring

lemma Loc.inv {w a : ℝ} (hw : 0 < w) (h : Loc G A B (r + w) K m ε) (hA : IsUnit A) (hB : IsUnit B)
    (ha : ‖A⁻¹‖ ≤ a) (hb : ‖B⁻¹‖ ≤ a) :
    Loc G A⁻¹ B⁻¹ r a (a ^ 2 * m) (a ^ 2 * ε + 2 * K * a ^ 3 * m / w) := by
  refine ⟨h.left.inv hA ha G.d_nonneg, h.right.inv hB hb fun _ _ => G.d_nonneg _ _,
    Half.inv G.inj G.lip G.d_nonneg hw hA hB ha hb h.left.1 h.right h.half, ?_⟩
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv]
  refine Half.inv G.inj G.lip G.d_nonneg hw ((Matrix.isUnit_transpose A).2 hA) ((Matrix.isUnit_transpose B).2 hB)
    ?_ ?_ h.left.transpose.1 h.right.transpose h.halfT
  · rw [← Matrix.transpose_nonsing_inv, QD.Lib.TransposeBasics.norm_transpose_eq]
    exact ha
  · rw [← Matrix.transpose_nonsing_inv, QD.Lib.TransposeBasics.norm_transpose_eq]
    exact hb

/-- Agreement without error from the entries of the columns near the centre. -/
lemma Half.of_eq (hι : Function.Injective ι)
    (h : ∀ b, ρ (ι b) ≤ r → (∀ b', A (ι b') (ι b) = B b' b) ∧ ∀ a, (∀ b', ι b' ≠ a) → A a (ι b) = 0) :
    Half ι ρ A B r 0 := by
  classical
  unfold Half
  have e : (A * extMat ι - extMat ι * B) * (ind fun b => ρ (ι b) ≤ r) = 0 := by
    ext a b
    rw [ind, Matrix.mul_diagonal, Matrix.zero_apply]
    split_ifs with hb
    · rw [Matrix.sub_apply, mul_extMat]
      by_cases ha : ∃ b', ι b' = a
      · obtain ⟨b', rfl⟩ := ha
        rw [extMat_mul_apply hι, (h b hb).1, sub_self, zero_mul]
      · push Not at ha
        rw [extMat_mul_of_notMem _ ha, (h b hb).2 a ha, sub_self, zero_mul]
    · rw [mul_zero]
  rw [e, norm_zero]

/-- Agreement from small entries of the columns near the centre. -/
lemma Half.of_entries {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ b, ρ (ι b) ≤ r → ∀ a, ‖(A * extMat ι - extMat ι * B) a b‖ ≤ η) :
    Half ι ρ A B r ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * η) := by
  classical
  unfold Half
  refine norm_le_of_entries _ hη fun a b => ?_
  rw [ind, Matrix.mul_diagonal]
  split_ifs with hb
  · rw [mul_one]
    exact h b hb a
  · rw [mul_zero, norm_zero]
    exact hη

lemma Nice.diag {d : α → α → ℝ} {u : α → ℂ} {K : ℝ} (hK : 0 ≤ K) (hu : ∀ c, ‖u c‖ ≤ K) :
    Nice d (Matrix.diagonal u) K 0 := by
  refine ⟨?_, fun φ _ => ?_⟩
  · rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hK).2 hu
  · have e : comm φ (Matrix.diagonal u) = 0 := by
      rw [comm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
      congr 1
      funext c
      ring
    rw [e, norm_zero]

/-- Diagonal matrices whose entries agree near the centre. -/
lemma Loc.diag {f : α → ℂ} {g : β → ℂ} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hf : ∀ a, ‖f a‖ ≤ K)
    (hg : ∀ b, ‖g b‖ ≤ K) (h : ∀ b, G.ρ (G.ι b) ≤ r → ‖f (G.ι b) - g b‖ ≤ ε) :
    Loc G (Matrix.diagonal f) (Matrix.diagonal g) r K 0 ε := by
  classical
  have hh : Half G.ι G.ρ (Matrix.diagonal f) (Matrix.diagonal g) r ε := by
    unfold Half
    set v : β → ℂ := fun b => if G.ρ (G.ι b) ≤ r then f (G.ι b) - g b else 0 with hv
    have e : (Matrix.diagonal f * extMat G.ι - extMat G.ι * Matrix.diagonal g) * (ind fun b => G.ρ (G.ι b) ≤ r) =
        extMat G.ι * Matrix.diagonal v := by
      ext a b
      rw [ind, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, hv]
      by_cases ha : G.ι b = a
      · subst ha
        by_cases hb : G.ρ (G.ι b) ≤ r <;> simp [extMat, hb, mul_sub]
      · simp [extMat, ha]
    rw [e]
    have hvn : ‖Matrix.diagonal v‖ ≤ ε := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg hε).2 fun b => ?_
      rw [hv]
      dsimp only
      split_ifs with hb
      · exact h b hb
      · rwa [norm_zero]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_mul (norm_extMat_le G.inj) hvn (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
  refine ⟨Nice.diag hK hf, Nice.diag hK hg, hh, ?_⟩
  rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose]
  exact hh

/-! ### Inverses of perturbations -/

/-- A matrix which is bounded below is invertible, with the corresponding bound for its inverse. -/
lemma isUnit_of_lower (A : Matrix α α ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace ℂ α, c * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hu : IsUnit A := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h1 := h (WithLp.toLp 2 (x - y))
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 (x - y)) = 0 := by
      rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_sub, hxy, sub_self, WithLp.toLp_zero]
    rw [h2, norm_zero] at h1
    have h3 : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℂ α)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (norm_nonneg _)
    rw [norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at h3
    exact h3
  refine ⟨hu, ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun v => ?_
  have h1 := h (Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ v)
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hu), map_one]
    rfl
  rw [h2] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h1

/-- A small perturbation of an invertible matrix is invertible, with a nearby inverse. -/
lemma isUnit_perturb {A B : Matrix α α ℂ} (hA : IsUnit A) {a δ : ℝ} (ha : 0 < a) (hAi : ‖A⁻¹‖ ≤ a)
    (hδ : ‖B - A‖ ≤ δ) (hsmall : a * δ ≤ 1 / 2) :
    IsUnit B ∧ ‖B⁻¹‖ ≤ 2 * a ∧ ‖B⁻¹ - A⁻¹‖ ≤ 2 * a ^ 2 * δ := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hlow : ∀ v : EuclideanSpace ℂ α, (2 * a)⁻¹ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ := by
    intro v
    set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) with hT
    have h1 : ‖v‖ ≤ a * ‖T A v‖ := by
      have e : T A⁻¹ (T A v) = v := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          Matrix.nonsing_inv_mul _ hdA, map_one]
        rfl
      calc ‖v‖ = ‖T A⁻¹ (T A v)‖ := by rw [e]
        _ ≤ ‖T A⁻¹‖ * ‖T A v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ a * ‖T A v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rwa [hT, ← Matrix.cstar_norm_def]
    have h2 : ‖T (B - A) v‖ ≤ δ * ‖v‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rwa [hT, ← Matrix.cstar_norm_def]
    have h3 : ‖T A v‖ ≤ ‖T B v‖ + ‖T (B - A) v‖ := by
      have e : T A v = T B v - T (B - A) v := by
        rw [map_sub, sub_apply, sub_sub_cancel]
      rw [e]
      exact norm_sub_le _ _
    rw [inv_mul_le_iff₀ (mul_pos two_pos ha)]
    have h4 : a * ‖T (B - A) v‖ ≤ ‖v‖ / 2 := by
      refine (mul_le_mul_of_nonneg_left h2 ha.le).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans_eq (by ring)
    have h5 := mul_le_mul_of_nonneg_left h3 ha.le
    rw [mul_add] at h5
    linarith
  obtain ⟨hB, hBi⟩ := isUnit_of_lower B (inv_pos.2 (mul_pos two_pos ha)) hlow
  rw [inv_inv] at hBi
  refine ⟨hB, hBi, ?_⟩
  have hdB := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have e : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdB, Matrix.one_mul]
  rw [e]
  have hAB : ‖A - B‖ ≤ δ := by rwa [norm_sub_rev]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hBi hAB (norm_nonneg _)
    (mul_nonneg zero_le_two ha.le))) hAi (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two ha.le) hδ0)).trans_eq ?_
  ring

end QD.M11Interior
