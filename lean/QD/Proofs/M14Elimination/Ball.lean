module

public import QD.Defs.M14.Exterior
public import QD.Lib.L1Shells

/-!
# Lemma 19.8: the inverse of `A(z)` on the ball

The imaginary part of the quadratic form bounds `u` on the outer shell;
the equation on
`𝒮_k` and the lower bound for the hopping give the descent (19.7).
-/

@[expose] public section

open Complex QD.Lib.L1Shells
open scoped Matrix

namespace QD.M14Elimination

variable {M : ℕ}

/-! ### Vectors on the orbitals, as functions on `ℤ³ × Fin M` -/

/-- The restriction of `f` to the orbitals of `S`. -/
def res (S : Finset Site) (f : Site × Fin M → ℂ) : S × Fin M → ℂ :=
  fun a => f (a.1.1, a.2)

/-- The extension by zero of a vector on the orbitals of `S`. -/
def zext (S : Finset Site) (u : S × Fin M → ℂ) : Site × Fin M → ℂ :=
  fun a => if h : a.1 ∈ S then u (⟨a.1, h⟩, a.2) else 0

/-- `∑_{b ∈ T × Fin M} K_{ab} f_b`. -/
def app (K : Mat M) (T : Finset Site) (f : Site × Fin M → ℂ) (a : Site × Fin M) : ℂ :=
  ∑ x ∈ T, ∑ o : Fin M, K a (x, o) * f (x, o)

/-- The norm of `f` on the orbitals of `S`. -/
noncomputable def nrm (S : Finset Site) (f : Site × Fin M → ℂ) : ℝ :=
  vecNorm2 (res S f)

lemma res_zext (S : Finset Site) (u : S × Fin M → ℂ) : res S (zext S u) = u := by
  funext a
  simp [res, zext]

lemma sum_orbitals {β : Type*} [AddCommMonoid β] (S : Finset Site) (g : Site × Fin M → β) :
    ∑ a : S × Fin M, g (a.1.1, a.2) = ∑ x ∈ S, ∑ o : Fin M, g (x, o) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort S fun x => ∑ o : Fin M, g (x, o)

lemma matCompress_mulVec (K : Mat M) (S T : Finset Site) (f : Site × Fin M → ℂ) :
    matCompress K S T *ᵥ res T f = res S (app K T f) := by
  funext a
  exact sum_orbitals T fun b => K (a.1.1, a.2) b * f b

lemma nrm_nonneg (S : Finset Site) (f : Site × Fin M → ℂ) : 0 ≤ nrm S f :=
  vecNorm2_nonneg _

lemma nrm_sq (S : Finset Site) (f : Site × Fin M → ℂ) : nrm S f ^ 2 = ∑ x ∈ S, ∑ o : Fin M, ‖f (x, o)‖ ^ 2 := by
  rw [nrm, vecNorm2_sq]
  exact sum_orbitals S fun b => ‖f b‖ ^ 2

lemma nrm_mono {S T : Finset Site} (h : S ⊆ T) (f : Site × Fin M → ℂ) : nrm S f ≤ nrm T f := by
  refine le_of_sq_le_sq ?_ (nrm_nonneg _ _)
  rw [nrm_sq, nrm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_dotProduct_le {n : Type*} [Fintype n] (u v : n → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vecNorm2 u * vecNorm2 v := by
  rw [vecNorm2_eq_norm, vecNorm2_eq_norm, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact norm_inner_le_norm _ _

lemma star_dotProduct_self {n : Type*} [Fintype n] (u : n → ℂ) : star u ⬝ᵥ u = ((vecNorm2 u ^ 2 : ℝ) : ℂ) := by
  rw [vecNorm2_eq_norm, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, ofReal_pow]
  rfl

/-! ### The entries between shells -/

/-- Entries between sites whose distances to `x₀` differ by at least `2` vanish. -/
lemma entry_eq_zero {K : Mat M} (hK : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0) (x₀ : Site)
    {a b : Site × Fin M} (h : Site.norm1 (a.1 - x₀) + 1 < Site.norm1 (b.1 - x₀) ∨
      Site.norm1 (b.1 - x₀) + 1 < Site.norm1 (a.1 - x₀)) : K a b = 0 := by
  refine hK a b ?_
  have tri : ∀ x y : Site, Site.norm1 (x - x₀) ≤ Site.norm1 (x - y) + Site.norm1 (y - x₀) := by
    intro x y
    unfold Site.norm1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact abs_sub_le (x i) (y i) (x₀ i)
  have symm : Site.norm1 (b.1 - a.1) = Site.norm1 (a.1 - b.1) :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm (b.1 i) (a.1 i)
  have h1 := tri a.1 b.1
  have h2 := tri b.1 a.1
  omega

lemma ballMatrix_mulVec (K : Mat M) (x₀ : Site) (l : ℕ) (z : ℂ) (f : Site × Fin M → ℂ) :
    ballMatrix K x₀ l z *ᵥ res (shellBall x₀ l) f =
      res (shellBall x₀ l) fun a => app K (shellBall x₀ l) f a - z * f a -
        I * if a.1 ∈ shellSet x₀ l then f a else 0 := by
  rw [ballMatrix, Matrix.sub_mulVec, Matrix.sub_mulVec, matCompress_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, res, ite_mul, one_mul, zero_mul]

/-! ### The descent -/

/-- The scalar recursion of (19.7) (proof of Lemma 19.8). -/
lemma descent {l : ℕ} {a : ℕ → ℝ} {v P Q : ℝ} (ha : ∀ k, 0 ≤ a k) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) (hP : ((l : ℝ) + 1) * 13 ^ (2 * l) ≤ P) (htop : a l ≤ √v) (hout : a (l + 1) = 0)
    (hrec : ∀ k < l, P⁻¹ * a k ≤ v + 5 * a (k + 1) + Q * (a (k + 1) + a (k + 2)))
    (hsum : ∑ k ∈ Finset.range (l + 1), a k ^ 2 = 1) : (P ^ (4 * l + 1))⁻¹ ≤ v := by
  have hP1 : 1 ≤ P := hQ.trans hQP
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  set B : ℝ := 13 * P ^ 2 with hB
  have hB1 : 1 ≤ B := by nlinarith
  have hsv : v ≤ √v := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have key : ∀ j ≤ l, a (l - j) ≤ B ^ j * √v ∧ a (l - j + 1) ≤ B ^ j * √v := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, one_mul, Nat.sub_zero, hout]
      exact ⟨htop, Real.sqrt_nonneg _⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have e1 : l - (j + 1) + 1 = l - j := by omega
      have e2 : l - (j + 1) + 2 = l - j + 1 := by omega
      set X : ℝ := B ^ j * √v with hX
      have hX0 : 0 ≤ X := by positivity
      have hvX : v ≤ X := hsv.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hB1))
      have hBX : B ^ (j + 1) * √v = B * X := by rw [hX, pow_succ']; ring
      rw [hBX, e1]
      refine ⟨?_, h1.trans (le_mul_of_one_le_left hX0 hB1)⟩
      have h := hrec (l - (j + 1)) (by omega)
      rw [e1, e2, inv_mul_le_iff₀ hP0] at h
      refine h.trans ?_
      have h3 : v + 5 * a (l - j) + Q * (a (l - j) + a (l - j + 1)) ≤ 13 * (P * X) := by
        have h4 : Q * (a (l - j) + a (l - j + 1)) ≤ P * (X + X) :=
          mul_le_mul hQP (add_le_add h1 h2) (add_nonneg (ha _) (ha _)) hP0.le
        have h5 : X ≤ P * X := le_mul_of_one_le_left hX0 hP1
        linarith
      refine (mul_le_mul_of_nonneg_left h3 hP0.le).trans_eq ?_
      rw [hB]
      ring
  have hall : ∀ k ∈ Finset.range (l + 1), a k ^ 2 ≤ (B ^ l) ^ 2 * v := by
    intro k hk
    have hk' : k ≤ l := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have h := (key (l - k) (Nat.sub_le _ _)).1
    rw [Nat.sub_sub_self hk'] at h
    have h' : a k ≤ B ^ l * √v :=
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (Nat.sub_le _ _)) (Real.sqrt_nonneg _))
    refine (pow_le_pow_left₀ (ha k) h' 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hv]
  have h := Finset.sum_le_sum hall
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have h1 : ((l : ℝ) + 1) * ((B ^ l) ^ 2 * v) = (((l : ℝ) + 1) * 13 ^ (2 * l)) * P ^ (4 * l) * v := by
    rw [hB]
    ring
  have h2 : 1 ≤ P ^ (4 * l + 1) * v := by
    rw [h1] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hv)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hP (pow_nonneg hP0.le _)
  rwa [inv_le_iff_one_le_mul₀' (pow_pos hP0 _)]

/-! ### The lower bound for `A(z)` -/

lemma leastSingularValue_mul_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : n → ℂ) :
    leastSingularValue A * vecNorm2 u ≤ vecNorm2 (A *ᵥ u) := by
  rcases (vecNorm2_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact vecNorm2_nonneg _
  have hc : ‖(((vecNorm2 u)⁻¹ : ℝ) : ℂ)‖ = (vecNorm2 u)⁻¹ := by
    rw [norm_real, Real.norm_of_nonneg (inv_nonneg.2 h.le)]
  have h1 : vecNorm2 ((((vecNorm2 u)⁻¹ : ℝ) : ℂ) • u) = 1 := by
    rw [vecNorm2_smul, hc, inv_mul_cancel₀ h.ne']
  have h2 : leastSingularValue A ≤ vecNorm2 (A *ᵥ ((((vecNorm2 u)⁻¹ : ℝ) : ℂ) • u)) :=
    ciInf_le (f := fun w : {w : n → ℂ // vecNorm2 w = 1} => vecNorm2 (A *ᵥ w.1))
      ⟨0, Set.forall_mem_range.2 fun _ => vecNorm2_nonneg _⟩ ⟨_, h1⟩
  rw [Matrix.mulVec_smul, vecNorm2_smul, hc] at h2
  rwa [← le_inv_mul_iff₀' h]

/-- The imaginary part of the quadratic form of `A(z)` (proof of Lemma 19.8). -/
lemma nrm_boundary_sq_le {K : Mat M} (hH : ∀ a b, star (K a b) = K b a) (x₀ : Site) (l : ℕ) {z : ℂ} (hz : 0 ≤ z.im)
    (f : Site × Fin M → ℂ) :
    nrm (shellSet x₀ l) f ^ 2 ≤
      nrm (shellBall x₀ l) f * vecNorm2 (ballMatrix K x₀ l z *ᵥ res (shellBall x₀ l) f) := by
  set C := shellBall x₀ l with hC
  set u := res C f with hu
  have hsub : shellSet x₀ l ⊆ C := fun x hx => mem_shellBall.2 (mem_shellSet.1 hx).le
  have hherm : (matCompress K C C).IsHermitian := by
    ext a b
    exact hH _ _
  set D : Matrix (C × Fin M) (C × Fin M) ℂ :=
    Matrix.diagonal fun a => if a.1.1 ∈ shellSet x₀ l then 1 else 0 with hD
  have hDform : star u ⬝ᵥ (D *ᵥ u) = ((nrm (shellSet x₀ l) f ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ a : C × Fin M, (star u) a * (D *ᵥ u) a =
        (((if a.1.1 ∈ shellSet x₀ l then ‖f (a.1.1, a.2)‖ ^ 2 else 0 : ℝ)) : ℂ) := by
      intro a
      rw [hD, Matrix.mulVec_diagonal]
      split_ifs
      · rw [one_mul, Pi.star_apply, star_def, conj_mul', ofReal_pow]
        rfl
      · rw [zero_mul, mul_zero, ofReal_zero]
    rw [dotProduct, Finset.sum_congr rfl fun a _ => h1 a, ← ofReal_sum, nrm_sq]
    congr 1
    refine (sum_orbitals C fun b => if b.1 ∈ shellSet x₀ l then ‖f b‖ ^ 2 else 0).trans ?_
    refine (Finset.sum_subset hsub fun x _ hx => ?_).symm.trans (Finset.sum_congr rfl fun x hx => ?_)
    · exact Finset.sum_eq_zero fun o _ => ite_eq_right hx
    · exact Finset.sum_congr rfl fun o _ => ite_eq_left hx
  have hform : (star u ⬝ᵥ (ballMatrix K x₀ l z *ᵥ u)).im =
      -(z.im * vecNorm2 u ^ 2) - nrm (shellSet x₀ l) f ^ 2 := by
    have h0 : (star u ⬝ᵥ (matCompress K C C *ᵥ u)).im = 0 := hherm.im_star_dotProduct_mulVec_self u
    have e : ballMatrix K x₀ l z = matCompress K C C - z • 1 - I • D := rfl
    rw [e, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hDform, star_dotProduct_self, sub_im, sub_im,
      h0, smul_eq_mul, smul_eq_mul, mul_im, mul_im, ofReal_re, ofReal_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have h1 := (abs_im_le_norm (star u ⬝ᵥ (ballMatrix K x₀ l z *ᵥ u))).trans (norm_dotProduct_le _ _)
  rw [hform] at h1
  have h2 := (neg_le_abs _).trans h1
  have h3 : 0 ≤ z.im * vecNorm2 u ^ 2 := mul_nonneg hz (sq_nonneg _)
  change _ ≤ vecNorm2 u * _
  linarith

/-- The equation on `𝒮_{k+1}` (proof of Lemma 19.8). -/
lemma shell_equation {K : Mat M} (hK : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0) (x₀ : Site)
    {l k : ℕ} (hk : k < l) (f : Site × Fin M → ℂ) {a : Site × Fin M} (ha : a.1 ∈ shellSet x₀ (k + 1)) :
    app K (shellSet x₀ k) f a = app K (shellBall x₀ l) f a -
      app K (shellBall x₀ l) (fun b => if Site.norm1 (b.1 - x₀) = (k + 1 : ℕ) ∨ Site.norm1 (b.1 - x₀) = (k + 2 : ℕ)
        then f b else 0) a := by
  have hsub : shellSet x₀ k ⊆ shellBall x₀ l := fun x hx =>
    mem_shellBall.2 (by rw [mem_shellSet.1 hx]; exact_mod_cast hk.le)
  have ha' := mem_shellSet.1 ha
  unfold app
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) (Finset.sum_subset hsub fun x _ hx => ?_)
  · have hx' := mem_shellSet.1 hx
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    dsimp only
    rw [ite_eq_right (by omega), mul_zero, sub_zero]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun o _ => ?_
    dsimp only
    split_ifs with h
    · exact sub_self _
    · have hx' : Site.norm1 (x - x₀) ≠ k := fun e => hx (mem_shellSet.2 e)
      have h0 : K a (x, o) = 0 := entry_eq_zero hK x₀ (by
        change _ + 1 < Site.norm1 (x - x₀) ∨ Site.norm1 (x - x₀) + 1 < _
        omega)
      rw [h0, zero_mul, zero_mul, sub_zero]

/-- The descent for one unit vector: `‖u‖ = 1` and `‖A(z) u‖ ≤ 1` force `‖A(z) u‖ ≥ J^{-(4l+1)ν₅}`. -/
lemma ball_lower_unit {K : Mat M} (hH : ∀ a b, star (K a b) = K b a)
    (hK : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0) (x₀ : Site) (l : ℕ) {z : ℂ} (hz : 0 ≤ z.im)
    (hz4 : ‖z‖ ≤ 4) {P Q : ℝ} (hQ : 1 ≤ Q) (hQP : Q ≤ P) (hP : ((l : ℝ) + 1) * 13 ^ (2 * l) ≤ P)
    (hW : ∀ k < l, P⁻¹ ≤ leastSingularValue (matCompress K (shellSet x₀ (k + 1)) (shellSet x₀ k)))
    (hC : matOpNorm (matCompress K (shellBall x₀ l) (shellBall x₀ l)) ≤ Q)
    (u : shellBall x₀ l × Fin M → ℂ) (hu : vecNorm2 u = 1) :
    (P ^ (4 * l + 1))⁻¹ ≤ vecNorm2 (ballMatrix K x₀ l z *ᵥ u) := by
  set f := zext (shellBall x₀ l) u with hf
  have hfu : res (shellBall x₀ l) f = u := res_zext (shellBall x₀ l) u
  set v := vecNorm2 (ballMatrix K x₀ l z *ᵥ u) with hv
  have hv0 : 0 ≤ v := vecNorm2_nonneg _
  have hP1 : 1 ≤ P := hQ.trans hQP
  rcases le_total 1 v with h1v | hv1
  · exact (inv_le_one_of_one_le₀ (one_le_pow₀ hP1)).trans h1v
  have hsub : ∀ k ≤ l, shellSet x₀ k ⊆ shellBall x₀ l := fun k hk x hx =>
    mem_shellBall.2 (by rw [mem_shellSet.1 hx]; exact_mod_cast hk)
  have hnC : nrm (shellBall x₀ l) f = 1 := by rw [nrm, hfu, hu]
  have htop : nrm (shellSet x₀ l) f ≤ √v := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := nrm_boundary_sq_le hH x₀ l hz f
    rwa [hnC, one_mul, hfu] at h
  have hout : nrm (shellSet x₀ (l + 1)) f = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    rw [nrm_sq]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun o _ => ?_
    have hxC : x ∉ shellBall x₀ l := fun c => by
      have h1 := mem_shellSet.1 hx
      have h2 := mem_shellBall.1 c
      omega
    rw [hf, zext, dite_eq_right hxC, norm_zero, zero_pow two_ne_zero]
  have hsum : ∑ k ∈ Finset.range (l + 1), nrm (shellSet x₀ k) f ^ 2 = 1 := by
    have hdisj : (Finset.range (l + 1) : Set ℕ).PairwiseDisjoint (shellSet x₀) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun x hi hj => hij ?_
      have h1 := mem_shellSet.1 hi
      have h2 := mem_shellSet.1 hj
      omega
    have hunion : (Finset.range (l + 1)).biUnion (shellSet x₀) = (shellBall x₀ l) := by
      ext x
      rw [Finset.mem_biUnion, mem_shellBall]
      constructor
      · rintro ⟨k, hk, hx⟩
        have h1 := Finset.mem_range.1 hk
        have h2 := mem_shellSet.1 hx
        omega
      · intro hx
        have h0 : 0 ≤ Site.norm1 (x - x₀) := Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact ⟨(Site.norm1 (x - x₀)).toNat, Finset.mem_range.2 (by omega), mem_shellSet.2 (by omega)⟩
    have h := nrm_sq (shellBall x₀ l) f
    rw [hnC, one_pow] at h
    rw [h, ← hunion, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun k _ => nrm_sq _ _
  refine descent (a := fun k => nrm (shellSet x₀ k) f) (fun k => nrm_nonneg _ _) hv0 hv1 hQ hQP hP htop hout
    (fun k hk => ?_) hsum
  set g : Site × Fin M → ℂ := fun b =>
    if Site.norm1 (b.1 - x₀) = (k + 1 : ℕ) ∨ Site.norm1 (b.1 - x₀) = (k + 2 : ℕ) then f b else 0 with hg
  set Af : Site × Fin M → ℂ := fun a => app K (shellBall x₀ l) f a - z * f a -
      I * if a.1 ∈ shellSet x₀ l then f a else 0 with hAf
  set χ : Site × Fin M → ℂ := fun a => if a.1 ∈ shellSet x₀ l then f a else 0 with hχ
  set T := shellSet x₀ (k + 1) with hT
  have hTC : T ⊆ shellBall x₀ l := hsub _ hk
  have eq : res T (app K (shellSet x₀ k) f) = res T Af + z • res T f +
      I • res T χ - res T (app K (shellBall x₀ l) g) := by
    funext b
    have h := shell_equation hK x₀ hk f (a := (b.1.1, b.2)) b.1.2
    simp only [res, hAf, hχ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    ring
  have h1 : nrm T Af ≤ v := by
    refine (nrm_mono hTC Af).trans_eq ?_
    rw [hv, ← hfu, ballMatrix_mulVec]
    rfl
  have h2 : ‖z‖ * nrm T f ≤ 4 * nrm T f := mul_le_mul_of_nonneg_right hz4 (nrm_nonneg _ _)
  have h3 : nrm T χ ≤ nrm T f := by
    refine le_of_sq_le_sq ?_ (nrm_nonneg _ _)
    rw [nrm_sq, nrm_sq]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun o _ => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [hχ]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have h4 : nrm (shellBall x₀ l) g ≤ nrm T f + nrm (shellSet x₀ (k + 2)) f := by
    refine le_of_sq_le_sq ?_ (add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _))
    have hle : nrm (shellBall x₀ l) g ^ 2 ≤ nrm T f ^ 2 + nrm (shellSet x₀ (k + 2)) f ^ 2 := by
      have hd : Disjoint T (shellSet x₀ (k + 2)) := by
        refine Finset.disjoint_left.2 fun x hi hj => ?_
        have h1 := mem_shellSet.1 hi
        have h2 := mem_shellSet.1 hj
        omega
      have hmem : ∀ x, x ∈ T ∪ shellSet x₀ (k + 2) ↔
          Site.norm1 (x - x₀) = (k + 1 : ℕ) ∨ Site.norm1 (x - x₀) = (k + 2 : ℕ) := fun x => by
        rw [Finset.mem_union, hT, mem_shellSet, mem_shellSet]
      rw [nrm_sq, nrm_sq, nrm_sq, ← Finset.sum_union hd]
      have hg2 : ∀ x, ∑ o : Fin M, ‖g (x, o)‖ ^ 2 =
          if x ∈ T ∪ shellSet x₀ (k + 2) then ∑ o : Fin M, ‖f (x, o)‖ ^ 2 else 0 := by
        intro x
        simp only [hg, hmem]
        split_ifs
        · rfl
        · simp
      rw [Finset.sum_congr rfl fun x _ => hg2 x, Finset.sum_ite_mem]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [nrm_nonneg T f, nrm_nonneg (shellSet x₀ (k + 2)) f]
  have h5 : nrm T (app K (shellBall x₀ l) g) ≤ Q * (nrm T f + nrm (shellSet x₀ (k + 2)) f) := by
    refine (nrm_mono hTC _).trans ?_
    have e : res (shellBall x₀ l) (app K (shellBall x₀ l) g) =
        matCompress K (shellBall x₀ l) (shellBall x₀ l) *ᵥ res (shellBall x₀ l) g :=
        (matCompress_mulVec K (shellBall x₀ l) (shellBall x₀ l) g).symm
    rw [nrm, e]
    refine (vecNorm2_mulVec_le _ _).trans ?_
    exact mul_le_mul hC h4 (nrm_nonneg _ _) (zero_le_one.trans hQ)
  have h6 : P⁻¹ * nrm (shellSet x₀ k) f ≤ nrm T (app K (shellSet x₀ k) f) := by
    refine (mul_le_mul_of_nonneg_right (hW k hk) (nrm_nonneg _ _)).trans ?_
    refine (leastSingularValue_mul_le _ _).trans_eq ?_
    rw [matCompress_mulVec]
    rfl
  have h7 : nrm T (app K (shellSet x₀ k) f) ≤ nrm T Af + ‖z‖ * nrm T f +
      nrm T χ + nrm T (app K (shellBall x₀ l) g) := by
    unfold nrm
    rw [eq]
    refine (vecNorm2_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (vecNorm2_add_le _ _).trans (add_le_add ((vecNorm2_add_le _ _).trans_eq ?_) (le_of_eq ?_))
    · rw [vecNorm2_smul]
    · rw [vecNorm2_smul, norm_I, one_mul]
  change P⁻¹ * nrm (shellSet x₀ k) f ≤ v + 5 * nrm T f + Q * (nrm T f + nrm (shellSet x₀ (k + 2)) f)
  linarith

/-- `‖A(z) u‖ ≥ J^{-(4l+1)ν₅} ‖u‖`. -/
lemma ball_lower {K : Mat M} (hH : ∀ a b, star (K a b) = K b a)
    (hK : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → K a b = 0) (x₀ : Site) (l : ℕ) {z : ℂ} (hz : 0 ≤ z.im)
    (hz4 : ‖z‖ ≤ 4) {P Q : ℝ} (hQ : 1 ≤ Q) (hQP : Q ≤ P) (hP : ((l : ℝ) + 1) * 13 ^ (2 * l) ≤ P)
    (hW : ∀ k < l, P⁻¹ ≤ leastSingularValue (matCompress K (shellSet x₀ (k + 1)) (shellSet x₀ k)))
    (hC : matOpNorm (matCompress K (shellBall x₀ l) (shellBall x₀ l)) ≤ Q)
    (u : shellBall x₀ l × Fin M → ℂ) : vecNorm2 u ≤ P ^ (4 * l + 1) * vecNorm2 (ballMatrix K x₀ l z *ᵥ u) := by
  have hP0 : 0 < P := zero_lt_one.trans_le (hQ.trans hQP)
  rcases (vecNorm2_nonneg u).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (pow_nonneg hP0.le _) (vecNorm2_nonneg _)
  have hc : ‖(((vecNorm2 u)⁻¹ : ℝ) : ℂ)‖ = (vecNorm2 u)⁻¹ := by
    rw [norm_real, Real.norm_of_nonneg (inv_nonneg.2 h.le)]
  have h1 : vecNorm2 ((((vecNorm2 u)⁻¹ : ℝ) : ℂ) • u) = 1 := by
    rw [vecNorm2_smul, hc, inv_mul_cancel₀ h.ne']
  have h2 := ball_lower_unit hH hK x₀ l hz hz4 hQ hQP hP hW hC _ h1
  rw [Matrix.mulVec_smul, vecNorm2_smul, hc, le_inv_mul_iff₀ h] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hP0.le (4 * l + 1))
  rwa [← mul_assoc, mul_comm (P ^ (4 * l + 1)) (vecNorm2 u), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hP0.ne'),
    mul_one] at h3

end QD.M14Elimination
