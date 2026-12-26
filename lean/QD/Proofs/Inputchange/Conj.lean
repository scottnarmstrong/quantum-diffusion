module

public import QD.Proofs.Inputchange.Blocks
public import QD.Proofs.Inputchange.Perturb
public import QD.Proofs.Inputchange.Roots
public import QD.Lib.Approx

/-!
# Proposition 12.3: exponential conjugation on the orbital space (Step 1)

"Conjugate `G⁻¹` by the exponential of the distance from a site with slope `cJ^{-4}`. Since the off-diagonal blocks of `H'` have
norm at most `J` and range one, the conjugation changes `G⁻¹` by at most `CJcJ^{-4} ≤ (2J³)⁻¹`. Thus the blocks of `G` are
bounded by `2J³ exp(-cJ^{-4}|x-y|_∞)`."

With `D̃_o = diag(e^{κ|x-o|_∞})` on `ℓ²(Λ; ℂ^M)`:
* `norm_owt_conj_sub_le`: for a range-one `Z` the conjugation changes `Z` by at most `4κ‖Z_off‖` (`QD.Lib.ExpConj.norm_conj_sub_le`);
* `norm_owt_conj_inv_le`, `norm_block_inv_le`: then `‖D̃_o Z⁻¹ D̃_o⁻¹‖ ≤ 2‖Z⁻¹‖` and the blocks of `Z⁻¹` decay;
* `wt_twoRes_wt'`: `D_o 𝒳(A, B) D_o⁻¹ = 𝒳(D̃_o A D̃_o⁻¹, B)`, so the conjugation defect of `X⁺⁺ = 𝒳(G, G)` is small
  (`norm_conj_twoRes_sub_le`), and so is that of `1 - τX⁺⁺S` (`norm_conj_jac_sub_le`);
* `jac_rows_le`: the inverse Jacobian `𝓘` decays (`Decay.inv_entry_le`) and its absolute row sums are at most
  `2b((2r+1)³ + |Λ|e^{-κr})` (the paper's `‖𝓘‖_{∞→∞} ≤ J^{12}`, proof of Proposition 12.3, by exponential decay in place of the band
  approximation).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orbital weight `D̃_o = diag(e^{κ|x-o|_∞})`. -/
noncomputable def owt (M : ℕ) (κ : ℝ) (o : Λ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.diagonal fun p => ((Real.exp (κ * supDist p.1.1 o.1) : ℝ) : ℂ)

/-- The inverse orbital weight. -/
noncomputable def owt' (M : ℕ) (κ : ℝ) (o : Λ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.diagonal fun p => ((Real.exp (-(κ * supDist p.1.1 o.1)) : ℝ) : ℂ)

lemma owt_eq (κ : ℝ) (o : Λ) :
    owt M κ o = Matrix.diagonal fun p : Λ × Fin M => ((Real.exp (κ * supDist p.1.1 o.1) : ℝ) : ℂ) := by
  rw [owt]

lemma owt'_eq (κ : ℝ) (o : Λ) :
    owt' M κ o = Matrix.diagonal fun p : Λ × Fin M => ((Real.exp (-(κ * supDist p.1.1 o.1)) : ℝ) : ℂ) := by
  rw [owt']

lemma owt_mul_owt' (κ : ℝ) (o : Λ) : owt M κ o * owt' M κ o = 1 := by
  rw [owt, owt', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

lemma owt'_mul_owt (κ : ℝ) (o : Λ) : owt' M κ o * owt M κ o = 1 :=
  mul_eq_one_comm.mp (owt_mul_owt' κ o)

lemma wt'_mul_wt (κ : ℝ) (o : Λ) : wt' κ o * wt κ o = 1 :=
  mul_eq_one_comm.mp (wt_mul_wt' κ o)

/-- The part of an orbital matrix off the diagonal blocks. -/
def offPart (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0

lemma offPart_apply (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    offPart Z p q = if p.1 = q.1 then 0 else Z p q := by
  rw [offPart, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma norm_offPart_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖offPart Z‖ ≤ 2 * ‖Z‖ := by
  refine (norm_sub_le _ _).trans ?_
  have := QD.Lib.ExpConj.norm_labelled_le Z (fun p : Λ × Fin M => p.1) (fun p => p.1)
  linarith

/-- The off-diagonal parts of the shifted argument and of the input agree. -/
lemma offPart_shiftedArg (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) :
    offPart (shiftedArg H S s z g) = offPart H := by
  ext p q
  simp only [offPart, Matrix.sub_apply, Matrix.of_apply]
  split_ifs with h
  · rw [sub_self, sub_self]
  · have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
    simp [shiftedArg, orbDiag, hpq]

lemma isRangeOne_shiftedArg {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsRangeOne H) (S : Matrix Λ Λ ℝ) (s : ℝ)
    (z : ℂ) (g : Λ → ℂ) : IsRangeOne (shiftedArg H S s z g) := by
  intro u v huv hnb
  ext a b
  have h := congrFun (congrFun (hH u v huv hnb) a) b
  have hpq : ((u, a) : Λ × Fin M) ≠ (v, b) := fun e => huv (congrArg Prod.fst e)
  simp only [block] at h ⊢
  simp [shiftedArg, orbDiag, hpq, h]

/-- The levels `|x-o|_∞` of two sites joined by a nonzero off-diagonal entry of a range-one matrix differ by at most one. -/
lemma levels_of_offPart {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) (o : Λ) (p q : Λ × Fin M)
    (h : offPart Z p q ≠ 0) :
    supDist p.1.1 o.1 ≤ supDist q.1.1 o.1 + 1 ∧ supDist q.1.1 o.1 ≤ supDist p.1.1 o.1 + 1 := by
  simp only [offPart, Matrix.sub_apply, Matrix.of_apply] at h
  split_ifs at h with hpq
  · simp at h
  rw [sub_zero] at h
  have hnb : IsNNBond p.1.1 q.1.1 := by
    by_contra hc
    exact h (congrFun (congrFun (hZ p.1 q.1 hpq hc) p.2) q.2)
  have h1 := supDist_le_one_of_isNNBond hnb
  have h2 : supDist q.1.1 p.1.1 ≤ 1 := by rw [QD.Lib.SupDist.supDist_comm]; exact h1
  have t1 := QD.Lib.Walk.supDist_triangle p.1.1 q.1.1 o.1
  have t2 := QD.Lib.Walk.supDist_triangle q.1.1 p.1.1 o.1
  omega

/-- The conjugation defect of a range-one orbital matrix. -/
lemma norm_owt_conj_sub_le {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (o : Λ) : ‖owt M κ o * Z * owt' M κ o - Z‖ ≤ 4 * κ * ‖offPart Z‖ := by
  have h := QD.Lib.ExpConj.norm_conj_sub_le Z (offPart Z) (fun p : Λ × Fin M => supDist p.1.1 o.1) κ
    (fun p q => ?_) (fun p q hpq => levels_of_offPart hZ o p q hpq) (by rwa [abs_of_nonneg hκ])
  · rwa [abs_of_nonneg hκ] at h
  · have e : (Real.exp (κ * supDist p.1.1 o.1) : ℂ) * Z p q * (Real.exp (-(κ * supDist q.1.1 o.1)) : ℂ) =
        (Real.exp (κ * ((supDist p.1.1 o.1 : ℝ) - supDist q.1.1 o.1)) : ℂ) * Z p q := by
      rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    rw [e]
    simp only [offPart, Matrix.sub_apply, Matrix.of_apply]
    split_ifs with hpq
    · simp [hpq]
    · push_cast
      ring

/-- The conjugated inverse is at most twice the inverse. -/
lemma norm_owt_conj_inv_le {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) (hu : IsUnit Z) {κ b₁ b₂ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hb₂ : 0 < b₂) (hoff : ‖offPart Z‖ ≤ b₁) (hinv : ‖Z⁻¹‖ ≤ b₂)
    (hsmall : 4 * κ * b₁ ≤ 1 / (2 * b₂)) (o : Λ) : ‖owt M κ o * Z⁻¹ * owt' M κ o‖ ≤ 2 * b₂ :=
  QD.Lib.ExpConj.norm_conj_inv_le Z _ _ b₂ hu (owt_mul_owt' κ o) hb₂
    ((norm_owt_conj_sub_le hZ hκ hκ1 o).trans ((mul_le_mul_of_nonneg_left hoff (by positivity)).trans hsmall)) hinv

/-- **The blocks of the inverse decay exponentially.** -/
lemma norm_block_inv_le {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) (hu : IsUnit Z) {κ b₁ b₂ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hb₂ : 0 < b₂) (hoff : ‖offPart Z‖ ≤ b₁) (hinv : ‖Z⁻¹‖ ≤ b₂)
    (hsmall : 4 * κ * b₁ ≤ 1 / (2 * b₂)) (x y : Λ) :
    ‖block Z⁻¹ x y‖ ≤ 2 * b₂ * Real.exp (-(κ * supDist x.1 y.1)) := by
  have h := (QD.Lib.norm_block_le _ x y).trans (norm_owt_conj_inv_le hZ hu hκ hκ1 hb₂ hoff hinv hsmall y)
  have e : block (owt M κ y * Z⁻¹ * owt' M κ y) x y = ((Real.exp (κ * supDist x.1 y.1) : ℝ) : ℂ) • block Z⁻¹ x y := by
    ext a b
    simp only [block, owt, owt', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      QD.Lib.Walk.supDist_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have e2 : Real.exp (-(κ * supDist x.1 y.1)) * Real.exp (κ * supDist x.1 y.1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ‖block Z⁻¹ x y‖ = Real.exp (-(κ * supDist x.1 y.1)) * (Real.exp (κ * supDist x.1 y.1) * ‖block Z⁻¹ x y‖) := by
        rw [← mul_assoc, e2, one_mul]
    _ ≤ Real.exp (-(κ * supDist x.1 y.1)) * (2 * b₂) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 2 * b₂ * Real.exp (-(κ * supDist x.1 y.1)) := mul_comm _ _

/-- The conjugation defect of the inverse: `‖D̃ Z⁻¹ D̃⁻¹ - Z⁻¹‖ ≤ 2b₂ · 4κb₁ · b₂`. -/
lemma norm_owt_conj_inv_sub_le {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hZ : IsRangeOne Z) (hu : IsUnit Z) {κ b₁ b₂ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hb₂ : 0 < b₂) (hoff : ‖offPart Z‖ ≤ b₁) (hinv : ‖Z⁻¹‖ ≤ b₂)
    (hsmall : 4 * κ * b₁ ≤ 1 / (2 * b₂)) (o : Λ) :
    ‖owt M κ o * Z⁻¹ * owt' M κ o - Z⁻¹‖ ≤ 2 * b₂ * (4 * κ * b₁) * b₂ := by
  have hd := (Matrix.isUnit_iff_isUnit_det Z).1 hu
  set D := owt M κ o
  set D' := owt' M κ o
  have hDD : D' * D = 1 := owt'_mul_owt κ o
  have e : D * Z⁻¹ * D' - Z⁻¹ = (D * Z⁻¹ * D') * (Z - D * Z * D') * Z⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (D * Z⁻¹ * D') Z, Matrix.mul_nonsing_inv Z hd, Matrix.mul_one]
    congr 1
    symm
    calc D * Z⁻¹ * D' * (D * Z * D') * Z⁻¹ = D * Z⁻¹ * (D' * D) * Z * D' * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D * (Z⁻¹ * Z) * D' * Z⁻¹ := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Z⁻¹ := by rw [Matrix.nonsing_inv_mul Z hd, Matrix.mul_one, owt_mul_owt', Matrix.one_mul]
  rw [e]
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans hoff
  have h1 := norm_owt_conj_inv_le hZ hu hκ hκ1 hb₂ hoff hinv hsmall o
  have h2 : ‖Z - D * Z * D'‖ ≤ 4 * κ * b₁ := by
    rw [norm_sub_rev]
    exact (norm_owt_conj_sub_le hZ hκ hκ1 o).trans (mul_le_mul_of_nonneg_left hoff (by positivity))
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
    (by positivity))) hinv (norm_nonneg _) (by positivity))

lemma owt_conj_apply (κ : ℝ) (o : Λ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    (owt M κ o * A * owt' M κ o) p q =
      ((Real.exp (κ * supDist p.1.1 o.1 - κ * supDist q.1.1 o.1) : ℝ) : ℂ) * A p q := by
  rw [owt, owt', Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
  ring

/-- `D 𝒳(A, B) D⁻¹ = 𝒳(D̃ A D̃⁻¹, B)`. -/
lemma wt_twoRes_wt' (κ : ℝ) (o : Λ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    wt κ o * twoRes A B * wt' κ o = twoRes (owt M κ o * A * owt' M κ o) B := by
  ext x y
  rw [conj_apply]
  change _ * ((M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A (x, a) (y, b) * B (y, b) (x, a)) =
    (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, (owt M κ o * A * owt' M κ o) (x, a) (y, b) * B (y, b) (x, a)
  simp only [owt_conj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The conjugation defect of a walk of range one: `‖D S D⁻¹ - S‖ ≤ 4κ‖S‖`. -/
lemma norm_wt_conj_walk_sub_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (o : Λ) : ‖wt κ o * cplx S * wt' κ o - cplx S‖ ≤ 4 * κ * ‖cplx S‖ := by
  set g : Λ → ℕ := fun x => supDist x.1 o.1 with hg
  have hO : ∀ p q, (Real.exp (κ * g p) : ℂ) * cplx S p q * (Real.exp (-(κ * g q)) : ℂ) - cplx S p q =
      ((Real.exp (κ * ((g p : ℝ) - g q)) - 1 : ℝ) : ℂ) * cplx S p q := by
    intro p q
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
    push_cast
    ring_nf
  have hlev : ∀ p q, cplx S p q ≠ 0 → g p ≤ g q + 1 ∧ g q ≤ g p + 1 := by
    intro p q hpq
    have h0 : S p q ≠ 0 := fun h0 => hpq (by simp [cplx, h0])
    have h1 := hS p q h0
    have h2 : supDist q.1 p.1 ≤ 1 := by rw [QD.Lib.SupDist.supDist_comm]; exact h1
    have t1 := QD.Lib.Walk.supDist_triangle p.1 q.1 o.1
    have t2 := QD.Lib.Walk.supDist_triangle q.1 p.1 o.1
    simp only [hg]
    omega
  have h := QD.Lib.ExpConj.norm_conj_sub_le (cplx S) (cplx S) g κ hO hlev (by rwa [abs_of_nonneg hκ])
  rw [abs_of_nonneg hκ] at h
  have e : wt κ o * cplx S * wt' κ o = Matrix.diagonal (fun p => (Real.exp (κ * g p) : ℂ)) * cplx S *
      Matrix.diagonal (fun p => (Real.exp (-(κ * g p)) : ℂ)) := by
    ext x y
    rw [conj_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
    ring
  rw [e]
  exact h

/-- The data of a shifted resolvent for the conjugation: a range-one argument `Z` with `‖Z_off‖ ≤ b₁`, `‖Z⁻¹‖ ≤ b₂`, and a
slope `κ` with `4κb₁ ≤ (2b₂)⁻¹`. -/
structure ConjData (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (κ b₁ b₂ : ℝ) : Prop where
  range : IsRangeOne Z
  unit : IsUnit Z
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  b₂0 : 0 < b₂
  off : ‖offPart Z‖ ≤ b₁
  inv : ‖Z⁻¹‖ ≤ b₂
  small : 4 * κ * b₁ ≤ 1 / (2 * b₂)

/-- The conjugation defect of `𝒳(G, G)`. -/
lemma ConjData.norm_twoRes_sub_le (hM : 0 < M) {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ}
    (h : ConjData Z κ b₁ b₂) (o : Λ) :
    ‖wt κ o * twoRes Z⁻¹ Z⁻¹ * wt' κ o - twoRes Z⁻¹ Z⁻¹‖ ≤ 2 * b₂ * (4 * κ * b₁) * b₂ * b₂ := by
  rw [wt_twoRes_wt', QD.Lib.Approx.twoRes_sub_tel, sub_self]
  have e : twoRes (Z⁻¹ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 0 = 0 := by
    ext x y
    simp [twoRes]
  rw [e, add_zero]
  exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul
    (norm_owt_conj_inv_sub_le h.range h.unit h.κ0 h.κ1 h.b₂0 h.off h.inv h.small o) h.inv (norm_nonneg _)
    (by have := h.b₂0; have := h.κ0; have := (norm_nonneg _).trans h.off; positivity))

/-- **The conjugation defect of the Jacobian** `1 - τ X⁺⁺ S`. -/
lemma ConjData.norm_jac_sub_le (hM : 0 < M) {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ}
    (h : ConjData Z κ b₁ b₂) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hS1 : ‖cplx S‖ ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (o : Λ) :
    ‖wt κ o * (1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S)) * wt' κ o - (1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S))‖ ≤
      τ * (κ * (40 * b₁ * b₂ ^ 3 + 4 * b₂ ^ 2)) := by
  set X := twoRes Z⁻¹ Z⁻¹
  set D := wt κ o
  set D' := wt' κ o
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans h.off
  have hκ := h.κ0
  have hb₂ := h.b₂0
  have e : D * (1 - (τ : ℂ) • (X * cplx S)) * D' - (1 - (τ : ℂ) • (X * cplx S)) =
      -((τ : ℂ) • ((D * X * D' - X) * (D * cplx S * D') + X * (D * cplx S * D' - cplx S))) := by
    have hDD : D' * D = 1 := wt'_mul_wt κ o
    have e1 : D * (X * cplx S) * D' = D * X * D' * (D * cplx S * D') := by
      calc D * (X * cplx S) * D' = D * X * (D' * D) * cplx S * D' := by
            rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, wt_mul_wt', Matrix.mul_smul, Matrix.smul_mul, e1,
      Matrix.sub_mul, Matrix.mul_sub]
    simp only [smul_add, smul_sub]
    abel
  rw [e, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  have hX : ‖X‖ ≤ b₂ * b₂ := (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul h.inv h.inv (norm_nonneg _)
    hb₂.le)
  have hSd := norm_wt_conj_walk_sub_le hS hκ h.κ1 o
  have hSd' : ‖D * cplx S * D' - cplx S‖ ≤ 4 * κ := hSd.trans (by nlinarith)
  have hSn : ‖D * cplx S * D'‖ ≤ 5 := by
    have := norm_le_insert' (D * cplx S * D') (cplx S)
    nlinarith [h.κ1]
  have hXd := h.norm_twoRes_sub_le hM o
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hXd hSn (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hX hSd' (norm_nonneg _) (by positivity)))).trans_eq ?_
  ring

/-- **The inverse Jacobian decays, and its absolute row sums are bounded.** -/
lemma ConjData.jac_rows_le (hM : 0 < M) {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ}
    (h : ConjData Z κ b₁ b₂) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hS1 : ‖cplx S‖ ≤ 1)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (hJ : IsUnit (1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S)))
    (hJn : ‖(1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S))⁻¹‖ ≤ b)
    (hdef : τ * (κ * (40 * b₁ * b₂ ^ 3 + 4 * b₂ ^ 2)) ≤ 1 / (2 * b)) (r : ℕ) :
    (∀ x y, ‖(1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S))⁻¹ x y‖ ≤ 2 * b * Real.exp (-(κ * supDist x.1 y.1))) ∧
    ∀ x, ∑ y, ‖(1 - (τ : ℂ) • (twoRes Z⁻¹ Z⁻¹ * cplx S))⁻¹ x y‖ ≤
      2 * b * (((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ * r))) := by
  have hent := fun x y => inv_entry_le hJ hb hJn (fun o => (h.norm_jac_sub_le hM hS hS1 hτ o).trans hdef) x y
  exact ⟨hent, fun x => row_sum_le h.κ0 (by positivity) hent r x⟩

end QD.Inputchange
