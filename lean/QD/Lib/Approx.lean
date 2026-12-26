module

public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Ito
public import QD.Defs.M7.ContinuationIto
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.MatrixNorms
public import QD.Lib.NormSq
public import QD.Lib.Eigenbasis
public import QD.Lib.SiteTrace
public import QD.Lib.MatrixBasics
public import QD.Lib.Direction
public import QD.Lib.WalkOps

/-!
# Library: calculus of localized approximants (§7, Lemma 7.10)

`Ap W δ ν P N x`: `x` has size at most `W ^ N` and an approximant with the property `P`, of size at most `W ^ N`, to accuracy
`W ^ N δ`. The rules are the telescoping estimates of the proof of Lemma 7.10. Then:

* the norm and support bounds for site traces, the two-resolvent matrix and diagonals;
* the localization of the noise and drift coefficients of `G`, `g`, `X`, `𝒴` and `v` at one root, from band
  approximations of the resolvents (`ResOK`) and of the continuation factors (`PairOK`). The radius is a multiple of the width
  unit `U` of the band approximations; the exponents are multiples of the unit `u` with `M ≤ W ^ u` (`Scales`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Approx

section Rules

variable {E F G H : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]

/-- `x` has size at most `W ^ N` and an approximant with property `P`, of size at most `W ^ N`, to accuracy `W ^ N δ`. -/
def Ap (W δ : ℝ) (ν : AddGroupSeminorm E) (P : E → Prop) (N : ℕ) (x : E) : Prop :=
  ν x ≤ W ^ N ∧ ∃ x', P x' ∧ ν x' ≤ W ^ N ∧ ν (x - x') ≤ W ^ N * δ

variable {W δ : ℝ} {ν : AddGroupSeminorm E} {μ : AddGroupSeminorm F} {ρ : AddGroupSeminorm G} {κ : AddGroupSeminorm H}
  {P : E → Prop} {Q : F → Prop} {R : G → Prop} {N N' N'' M : ℕ} {x : E} {y : F} {z : G}

lemma Ap.le (h : Ap W δ ν P N x) : ν x ≤ W ^ N := h.1

lemma Ap.mono (h : Ap W δ ν P N x) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hN : N ≤ M) : Ap W δ ν P M x := by
  have hp : W ^ N ≤ W ^ M := pow_le_pow_right₀ (by linarith) hN
  obtain ⟨h1, x', h2, h3, h4⟩ := h
  exact ⟨h1.trans hp, x', h2, h3.trans hp, h4.trans (mul_le_mul_of_nonneg_right hp hδ)⟩

lemma Ap.imp {P' : E → Prop} (h : Ap W δ ν P N x) (hP : ∀ a, P a → P' a) : Ap W δ ν P' N x := by
  obtain ⟨h1, x', h2, h3, h4⟩ := h
  exact ⟨h1, x', hP _ h2, h3, h4⟩

lemma Ap.exact (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hx : P x) (hb : ν x ≤ W ^ N) : Ap W δ ν P N x := by
  refine ⟨hb, x, hx, hb, ?_⟩
  rw [sub_self, map_zero]
  exact mul_nonneg (pow_nonneg (by linarith) _) hδ

lemma Ap.map {L : E → F} {m : ℕ} (h : Ap W δ ν P N x) (hW : 2 ≤ W) (hsub : ∀ a b, L (a - b) = L a - L b)
    (hν : ∀ a, μ (L a) ≤ W ^ m * ν a) (hP : ∀ a, P a → Q (L a)) (hM : N + m ≤ M) (hδ : 0 ≤ δ) : Ap W δ μ Q M (L x) := by
  obtain ⟨h1, x', h2, h3, h4⟩ := h
  have hW0 : 0 ≤ W ^ m := pow_nonneg (by linarith) _
  have hp : W ^ m * W ^ N ≤ W ^ M := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨(hν _).trans ((mul_le_mul_of_nonneg_left h1 hW0).trans hp), L x', hP _ h2,
    (hν _).trans ((mul_le_mul_of_nonneg_left h3 hW0).trans hp), ?_⟩
  rw [← hsub]
  refine (hν _).trans ((mul_le_mul_of_nonneg_left h4 hW0).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hδ

lemma two_pow_le {W : ℝ} (hW : 2 ≤ W) {a M : ℕ} (h : a + 1 ≤ M) : 2 * W ^ a ≤ W ^ M := by
  have h0 : 0 ≤ W ^ a := pow_nonneg (by linarith) _
  refine (mul_le_mul_of_nonneg_right hW h0).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) h

lemma Ap.add {y : E} (hx : Ap W δ ν P N x) (hy : Ap W δ ν P N' y) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hP : ∀ a b, P a → P b → P (a + b)) (hM : N < M) (hM' : N' < M) : Ap W δ ν P M (x + y) := by
  obtain ⟨K, hK, hKM⟩ : ∃ K, (N ≤ K ∧ N' ≤ K) ∧ K + 1 ≤ M :=
    ⟨max N N', ⟨le_max_left _ _, le_max_right _ _⟩, by omega⟩
  obtain ⟨h1, x', h2, h3, h4⟩ := hx.mono hW hδ hK.1
  obtain ⟨g1, y', g2, g3, g4⟩ := hy.mono hW hδ hK.2
  have hp := two_pow_le hW hKM
  refine ⟨(map_add_le_add ν _ _).trans (by linarith), x' + y', hP _ _ h2 g2,
    (map_add_le_add ν _ _).trans (by linarith), ?_⟩
  rw [add_sub_add_comm]
  refine (map_add_le_add ν _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hp hδ
  linarith

lemma Ap.neg (hx : Ap W δ ν P N x) (hP : ∀ a, P a → P (-a)) : Ap W δ ν P N (-x) := by
  obtain ⟨h1, x', h2, h3, h4⟩ := hx
  refine ⟨by rwa [map_neg_eq_map], -x', hP _ h2, by rwa [map_neg_eq_map], ?_⟩
  rwa [neg_sub_neg, map_sub_rev]

lemma Ap.sub {y : E} (hx : Ap W δ ν P N x) (hy : Ap W δ ν P N' y) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hP : ∀ a b, P a → P b → P (a + b)) (hPn : ∀ a, P a → P (-a)) (hM : N < M) (hM' : N' < M) :
    Ap W δ ν P M (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add (hy.neg hPn) hW hδ hP hM hM'

lemma Ap.sum {ι : Type*} {s : Finset ι} {f : ι → E} {m : ℕ} (h : ∀ i ∈ s, Ap W δ ν P N (f i)) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hP0 : P 0) (hP : ∀ a b, P a → P b → P (a + b)) (hs : (s.card : ℝ) ≤ W ^ m) (hM : N + m ≤ M) :
    Ap W δ ν P M (∑ i ∈ s, f i) := by
  classical
  have hsum : ∀ (t : Finset ι) (g : ι → E), ν (∑ i ∈ t, g i) ≤ ∑ i ∈ t, ν (g i) := fun t g =>
    Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) t g
  choose! f' hf' using fun i hi => (h i hi).2
  have hN0 : 0 ≤ W ^ N := pow_nonneg (by linarith) _
  have hp : (s.card : ℝ) * W ^ N ≤ W ^ M := by
    refine (mul_le_mul_of_nonneg_right hs hN0).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have key : ∀ (g : ι → E) (c : ℝ), (∀ i ∈ s, ν (g i) ≤ c) → ν (∑ i ∈ s, g i) ≤ s.card * c := by
    intro g c hg
    refine (hsum s g).trans ((Finset.sum_le_sum hg).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨(key f _ fun i hi => (h i hi).1).trans hp, ∑ i ∈ s, f' i,
    Finset.sum_induction f' P hP hP0 fun i hi => (hf' i hi).1, (key f' _ fun i hi => (hf' i hi).2.1).trans hp, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (key (fun i => f i - f' i) _ fun i hi => (hf' i hi).2.2).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hδ

lemma Ap.bil {B : E → F → G} (hx : Ap W δ ν P N x) (hy : Ap W δ μ Q N' y) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hsub : ∀ a a' b b', B a b - B a' b' = B (a - a') b + B a' (b - b')) (hν : ∀ a b, ρ (B a b) ≤ ν a * μ b)
    (hP : ∀ a b, P a → Q b → R (B a b)) (hM : N + N' + 1 ≤ M) : Ap W δ ρ R M (B x y) := by
  obtain ⟨h1, x', h2, h3, h4⟩ := hx
  obtain ⟨g1, y', g2, g3, g4⟩ := hy
  have hW0 : ∀ n : ℕ, 0 ≤ W ^ n := fun n => pow_nonneg (by linarith) _
  have hp := two_pow_le hW hM
  rw [pow_add] at hp
  have hmul : ∀ a b, ν a ≤ W ^ N → μ b ≤ W ^ N' → ρ (B a b) ≤ W ^ M := fun a b ha hb => by
    refine (hν _ _).trans ((mul_le_mul ha hb (apply_nonneg _ _) (hW0 _)).trans ?_)
    have := mul_nonneg (hW0 N) (hW0 N')
    linarith
  refine ⟨hmul _ _ h1 g1, B x' y', hP _ _ h2 g2, hmul _ _ h3 g3, ?_⟩
  rw [hsub]
  refine (map_add_le_add ρ _ _).trans ?_
  have e1 := (hν (x - x') y).trans (mul_le_mul h4 g1 (apply_nonneg _ _) (mul_nonneg (hW0 _) hδ))
  have e2 := (hν x' (y - y')).trans (mul_le_mul h3 g4 (apply_nonneg _ _) (hW0 _))
  have := mul_le_mul_of_nonneg_right hp hδ
  linear_combination e1 + e2 + this

lemma Ap.tri {T : E → F → G → H} (hx : Ap W δ ν P N x) (hy : Ap W δ μ Q N' y) (hz : Ap W δ ρ R N'' z) {S : H → Prop}
    (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hsub : ∀ a a' b b' c c', T a b c - T a' b' c' = T (a - a') b c + T a' (b - b') c + T a' b' (c - c'))
    (hν : ∀ a b c, κ (T a b c) ≤ ν a * μ b * ρ c) (hP : ∀ a b c, P a → Q b → R c → S (T a b c))
    (hM : N + N' + N'' + 2 ≤ M) : Ap W δ κ S M (T x y z) := by
  obtain ⟨h1, x', h2, h3, h4⟩ := hx
  obtain ⟨g1, y', g2, g3, g4⟩ := hy
  obtain ⟨f1, z', f2, f3, f4⟩ := hz
  have hW0 : ∀ n : ℕ, 0 ≤ W ^ n := fun n => pow_nonneg (by linarith) _
  have hp : 4 * (W ^ N * W ^ N' * W ^ N'') ≤ W ^ M := by
    have h22 : (4 : ℝ) ≤ W ^ 2 := by nlinarith
    have h0 : 0 ≤ W ^ N * W ^ N' * W ^ N'' := mul_nonneg (mul_nonneg (hW0 _) (hW0 _)) (hW0 _)
    refine (mul_le_mul_of_nonneg_right h22 h0).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ W ^ N * W ^ N' * W ^ N'' := mul_nonneg (mul_nonneg (hW0 _) (hW0 _)) (hW0 _)
  have hmul : ∀ a b c (u v w : ℝ), ν a ≤ u → μ b ≤ v → ρ c ≤ w → κ (T a b c) ≤ u * v * w := fun a b c u v w ha hb hc =>
    (hν _ _ _).trans (mul_le_mul (mul_le_mul ha hb (apply_nonneg _ _) ((apply_nonneg _ _).trans ha)) hc (apply_nonneg _ _)
      (mul_nonneg ((apply_nonneg _ _).trans ha) ((apply_nonneg _ _).trans hb)))
  refine ⟨(hmul _ _ _ _ _ _ h1 g1 f1).trans (by linarith), T x' y' z', hP _ _ _ h2 g2 f2,
    (hmul _ _ _ _ _ _ h3 g3 f3).trans (by linarith), ?_⟩
  rw [hsub]
  refine (map_add_le_add κ _ _).trans ((add_le_add_left (map_add_le_add κ _ _) _).trans ?_)
  have e1 := hmul _ _ _ _ _ _ h4 g1 f1
  have e2 := hmul _ _ _ _ _ _ h3 g4 f1
  have e3 := hmul _ _ _ _ _ _ h3 g3 f4
  have h4' : 3 * (W ^ N * W ^ N' * W ^ N'') ≤ W ^ M := by linarith
  have := mul_le_mul_of_nonneg_right h4' hδ
  linear_combination e1 + e2 + e3 + this

end Rules

/-! ### Seminorms -/

section Norms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The operator norm. -/
noncomputable def opn [DecidableEq n] : AddGroupSeminorm (Matrix n n ℂ) := normAddGroupSeminorm _

lemma opn_apply [DecidableEq n] (A : Matrix n n ℂ) : opn A = ‖A‖ := rfl

lemma hsNorm_eq_norm (A : Matrix m n ℂ) :
    hsNorm A = ‖(WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))‖ := by
  rw [hsNorm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]

/-- The Hilbert–Schmidt norm. -/
noncomputable def hsS : AddGroupSeminorm (Matrix m n ℂ) where
  toFun := hsNorm
  map_zero' := by simp [hsNorm]
  add_le' A B := by
    rw [hsNorm_eq_norm, hsNorm_eq_norm, hsNorm_eq_norm]
    exact norm_add_le (WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))
      (WithLp.toLp 2 fun p : m × n => B p.1 p.2)
  neg' A := by simp [hsNorm]

/-- The Euclidean norm of a vector. -/
noncomputable def l2S : AddGroupSeminorm (n → ℂ) where
  toFun f := ‖(WithLp.toLp 2 f : EuclideanSpace ℂ n)‖
  map_zero' := by simp
  add_le' f g := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ n) (WithLp.toLp 2 g)
  neg' f := by simp

lemma l2S_eq (f : n → ℂ) : l2S f = √(∑ i, ‖f i‖ ^ 2) := EuclideanSpace.norm_eq _

lemma l2S_sq (f : n → ℂ) : l2S f ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [l2S_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma hsS_apply (A : Matrix m n ℂ) : hsS A = hsNorm A := rfl

lemma hsNorm_nonneg' (A : Matrix m n ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hsNorm_sq_eq_sum (A : Matrix m n ℂ) : hsNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma hsNorm_le_of_sq {A : Matrix m n ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ b ^ 2) : hsNorm A ≤ b := by
  rw [hsNorm]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hb)

lemma opn_le_hs [DecidableEq n] (A : Matrix n n ℂ) : opn A ≤ hsS A := by
  change ‖A‖ ≤ hsNorm A
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [hsNorm_sq_eq_sum]
  exact QD.Lib.MatrixNorms.norm_sq_le_sum A

lemma hs_mul_le_left [DecidableEq n] (A B : Matrix n n ℂ) : hsNorm (A * B) ≤ ‖A‖ * hsNorm B := by
  refine hsNorm_le_of_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, hsNorm_sq_eq_sum, Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A fun k => B k j

lemma hs_mul_le_right [DecidableEq n] (A B : Matrix n n ℂ) : hsNorm (A * B) ≤ hsNorm A * ‖B‖ := by
  refine hsNorm_le_of_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, hsNorm_sq_eq_sum, mul_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le Bᵀ fun k => A i k
  have e : ∀ j, (Bᵀ *ᵥ fun k => A i k) j = (A * B) i j := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  simp only [e] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.MatrixBasics.norm_transpose_le_self B) 2

lemma norm_one_le [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one]
  exact QD.Lib.norm_diagonal_le zero_le_one fun _ => norm_one.le

lemma sum_norm_sq_row_le [DecidableEq n] (A : Matrix n n ℂ) (p : n) : ∑ q, ‖A p q‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := QD.Lib.NormSq.sum_norm_sq_col_le Aᴴ p
  simpa only [Matrix.conjTranspose_apply, norm_star, Matrix.l2_opNorm_conjTranspose] using h

end Norms

/-! ### Supports and ranges -/

section Supports

variable {Λ : Finset (Fin 3 → ℤ)} {n : Type*}

/-- The blocks of `A` vanish at site distances greater than `w`. -/
def Rng (pos : n → Λ) (w : ℝ) (A : Matrix n n ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → (supDist (pos i).1 (pos j).1 : ℝ) ≤ w

/-- The site `x` is within distance `D` of `x0`. -/
def Near (x0 : Λ) (D : ℝ) (x : Λ) : Prop := (supDist x.1 x0.1 : ℝ) ≤ D

/-- The nonzero entries of `Z` have both sites within distance `D` of `x0`. -/
def Supp (pos : n → Λ) (x0 : Λ) (D : ℝ) (Z : Matrix n n ℂ) : Prop :=
  ∀ i j, Z i j ≠ 0 → Near x0 D (pos i) ∧ Near x0 D (pos j)

/-- The nonzero entries of `f` are within distance `D` of `x0`. -/
def VSupp (x0 : Λ) (D : ℝ) (f : Λ → ℂ) : Prop := ∀ x, f x ≠ 0 → Near x0 D x

variable {pos : n → Λ} {x0 x y : Λ} {D E w w' v : ℝ} {A B Z Z' : Matrix n n ℂ} {f g : Λ → ℂ}

lemma Near.mono (h : Near x0 D x) (hD : D ≤ E) : Near x0 E x := le_trans h hD

lemma Near.step (h : Near x0 D x) (hxy : (supDist y.1 x.1 : ℝ) ≤ w) (hE : D + w ≤ E) : Near x0 E y := by
  have h1 : (supDist y.1 x0.1 : ℝ) ≤ supDist y.1 x.1 + supDist x.1 x0.1 := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
  unfold Near at h ⊢
  linarith

lemma Near.step' (h : Near x0 D x) (hxy : (supDist x.1 y.1 : ℝ) ≤ w) (hE : D + w ≤ E) : Near x0 E y :=
  h.step (by rwa [QD.Lib.SupDist.supDist_comm]) hE

lemma Supp.mono (h : Supp pos x0 D Z) (hD : D ≤ E) : Supp pos x0 E Z :=
  fun i j hij => ⟨(h i j hij).1.mono hD, (h i j hij).2.mono hD⟩

lemma VSupp.mono (h : VSupp x0 D f) (hD : D ≤ E) : VSupp x0 E f := fun i hi => (h i hi).mono hD

lemma Rng.mono (h : Rng pos w A) (hw : w ≤ v) : Rng pos v A := fun i j hij => le_trans (h i j hij) hw

lemma Supp.zero : Supp pos x0 D (0 : Matrix n n ℂ) := fun _ _ h => (h rfl).elim

lemma Supp.add (h : Supp pos x0 D Z) (h' : Supp pos x0 D Z') : Supp pos x0 D (Z + Z') := fun i j hij => by
  by_cases hz : Z i j = 0
  · exact h' i j (by simpa [hz] using hij)
  · exact h i j hz

lemma Supp.neg (h : Supp pos x0 D Z) : Supp pos x0 D (-Z) := fun i j hij => h i j (neg_ne_zero.1 hij)

lemma Supp.smul {R : Type*} [SMulZeroClass R ℂ] (c : R) (h : Supp pos x0 D Z) : Supp pos x0 D (c • Z) :=
  fun i j hij => h i j fun h0 => hij (by rw [Matrix.smul_apply, h0, smul_zero])

lemma Supp.transpose (h : Supp pos x0 D Z) : Supp pos x0 D Zᵀ := fun i j hij => (h j i hij).symm

lemma VSupp.add (h : VSupp x0 D f) (h' : VSupp x0 D g) : VSupp x0 D (f + g) := fun i hi => by
  by_cases hz : f i = 0
  · exact h' i (by simpa [hz] using hi)
  · exact h i hz

lemma VSupp.neg (h : VSupp x0 D f) : VSupp x0 D (-f) := fun i hi => h i (neg_ne_zero.1 hi)

lemma VSupp.smul {R : Type*} [SMulZeroClass R ℂ] (c : R) (h : VSupp x0 D f) : VSupp x0 D (c • f) :=
  fun i hi => h i fun h0 => hi (by rw [Pi.smul_apply, h0, smul_zero])

lemma Rng.one [DecidableEq n] (hw : 0 ≤ w) : Rng pos w (1 : Matrix n n ℂ) := fun i j hij => by
  obtain rfl : i = j := by_contra fun h => hij (Matrix.one_apply_ne h)
  rwa [QD.Lib.Walk.supDist_self, Nat.cast_zero]

lemma Rng.add (h : Rng pos w A) (h' : Rng pos w B) : Rng pos w (A + B) := fun i j hij => by
  by_cases hz : A i j = 0
  · exact h' i j (by simpa [hz] using hij)
  · exact h i j hz

lemma Rng.neg (h : Rng pos w A) : Rng pos w (-A) := fun i j hij => h i j (neg_ne_zero.1 hij)

lemma Rng.smul {R : Type*} [SMulZeroClass R ℂ] (c : R) (h : Rng pos w A) : Rng pos w (c • A) :=
  fun i j hij => h i j fun h0 => hij (by rw [Matrix.smul_apply, h0, smul_zero])

lemma Rng.transpose (h : Rng pos w A) : Rng pos w Aᵀ := fun i j hij => by
  rw [QD.Lib.SupDist.supDist_comm]
  exact h j i hij

lemma Rng.conjTranspose (h : Rng pos w A) : Rng pos w Aᴴ := fun i j hij => by
  rw [QD.Lib.SupDist.supDist_comm]
  exact h j i (star_ne_zero.1 hij)

lemma exists_of_mul_ne_zero {m k l : Type*} [Fintype k] {A : Matrix m k ℂ} {B : Matrix k l ℂ} {i : m} {j : l}
    (h : (A * B) i j ≠ 0) : ∃ a, A i a ≠ 0 ∧ B a j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

lemma Rng.mul [Fintype n] (h : Rng pos w A) (h' : Rng pos w' B) (hv : w + w' ≤ v) : Rng pos v (A * B) := fun i j hij => by
  obtain ⟨a, h1, h2⟩ := exists_of_mul_ne_zero hij
  have ht : (supDist (pos i).1 (pos j).1 : ℝ) ≤ supDist (pos i).1 (pos a).1 + supDist (pos a).1 (pos j).1 := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
  exact ht.trans ((add_le_add (h i a h1) (h' a j h2)).trans hv)

/-- Band, localized, band. -/
lemma Supp.sand [Fintype n] (hZ : Supp pos x0 D Z) (hA : Rng pos w A) (hB : Rng pos w' B) (h : D + w ≤ E) (h' : D + w' ≤ E) :
    Supp pos x0 E (A * Z * B) := fun i j hij => by
  obtain ⟨a, h1, h2⟩ := exists_of_mul_ne_zero hij
  obtain ⟨b, h3, h4⟩ := exists_of_mul_ne_zero h1
  exact ⟨(hZ b a h4).1.step (hA i b h3) h, (hZ b a h4).2.step' (hB a j h2) h'⟩

/-- Localized, anything, localized. -/
lemma Supp.mid [Fintype n] (h : Supp pos x0 D Z) (h' : Supp pos x0 D Z') (A : Matrix n n ℂ) : Supp pos x0 D (Z * A * Z') :=
  fun i j hij => by
    obtain ⟨a, h1, h2⟩ := exists_of_mul_ne_zero hij
    obtain ⟨b, h3, -⟩ := exists_of_mul_ne_zero h1
    exact ⟨(h i b h3).1, (h' a j h2).2⟩

lemma VSupp.mulVec {A : Matrix Λ Λ ℂ} (hf : VSupp x0 D f) (hA : Rng id w A) (h : D + w ≤ E) : VSupp x0 E (A *ᵥ f) :=
  fun i hi => by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact (hf a (right_ne_zero_of_mul ha)).step (hA i a (left_ne_zero_of_mul ha)) h

end Supports

/-! ### Products of matrices -/

section Products

variable {Λ : Finset (Fin 3 → ℤ)} {n : Type*} [Fintype n] [DecidableEq n] {pos : n → Λ} {x0 : Λ} {D E w w' v : ℝ}
  {A B Z Z' : Matrix n n ℂ} {W δ : ℝ} {Na Nb Nz Nz' M : ℕ}

lemma mul_tel (a a' b b' : Matrix n n ℂ) : a * b - a' * b' = (a - a') * b + a' * (b - b') := by
  noncomm_ring

lemma mul_tel₃ (a a' b b' c c' : Matrix n n ℂ) :
    a * b * c - a' * b' * c' = (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by
  noncomm_ring

lemma ap_band_mul (hA : Ap W δ opn (Rng pos w) Na A) (hB : Ap W δ opn (Rng pos w') Nb B) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hv : w + w' ≤ v) (hM : Na + Nb + 1 ≤ M) : Ap W δ opn (Rng pos v) M (A * B) :=
  hA.bil (B := fun a b => a * b) hB hW hδ mul_tel (fun a b => by simp only [opn_apply]; exact norm_mul_le a b) (fun _ _ h h' => h.mul h' hv) hM

lemma ap_sand (hA : Ap W δ opn (Rng pos w) Na A) (hZ : Ap W δ opn (Supp pos x0 D) Nz Z) (hB : Ap W δ opn (Rng pos w') Nb B)
    (hW : 2 ≤ W) (hδ : 0 ≤ δ) (h : D + w ≤ E) (h' : D + w' ≤ E) (hM : Na + Nz + Nb + 2 ≤ M) :
    Ap W δ opn (Supp pos x0 E) M (A * Z * B) :=
  hA.tri (T := fun a b c => a * b * c) hZ hB hW hδ mul_tel₃ (fun a b c => by simp only [opn_apply]; exact norm_mul₃_le)
    (fun _ _ _ ha hz hb => hz.sand ha hb h h') hM

lemma hs_mul₃_le (a b c : Matrix n n ℂ) : hsNorm (a * b * c) ≤ ‖a‖ * hsNorm b * ‖c‖ :=
  (hs_mul_le_right _ _).trans (mul_le_mul_of_nonneg_right (hs_mul_le_left _ _) (norm_nonneg _))

lemma ap_sand_hs (hA : Ap W δ opn (Rng pos w) Na A) (hZ : Ap W δ hsS (Supp pos x0 D) Nz Z)
    (hB : Ap W δ opn (Rng pos w') Nb B) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (h : D + w ≤ E) (h' : D + w' ≤ E)
    (hM : Na + Nz + Nb + 2 ≤ M) : Ap W δ hsS (Supp pos x0 E) M (A * Z * B) :=
  hA.tri (T := fun a b c => a * b * c) hZ hB hW hδ mul_tel₃ (fun a b c => by simp only [hsS_apply, opn_apply]; exact hs_mul₃_le a b c)
    (fun _ _ _ ha hz hb => hz.sand ha hb h h') hM

lemma ap_bdd (hW : 2 ≤ W) (hδ : 0 ≤ δ) (h : ‖A‖ ≤ W ^ Na) : Ap W δ opn (fun _ => True) Na A :=
  Ap.exact hW hδ trivial h

lemma ap_mid (hZ : Ap W δ opn (Supp pos x0 D) Nz Z) (hA : ‖A‖ ≤ W ^ Na) (hZ' : Ap W δ opn (Supp pos x0 D) Nz' Z')
    (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hM : Nz + Na + Nz' + 2 ≤ M) : Ap W δ opn (Supp pos x0 D) M (Z * A * Z') :=
  hZ.tri (T := fun a b c => a * b * c) (ap_bdd hW hδ hA) hZ' hW hδ mul_tel₃ (fun a b c => by simp only [opn_apply]; exact norm_mul₃_le)
    (fun _ b _ h _ h' => h.mid h' b) hM

lemma ap_mid_hs (hZ : Ap W δ hsS (Supp pos x0 D) Nz Z) (hA : ‖A‖ ≤ W ^ Na) (hZ' : Ap W δ hsS (Supp pos x0 D) Nz' Z')
    (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hM : Nz + Na + Nz' + 2 ≤ M) : Ap W δ hsS (Supp pos x0 D) M (Z * A * Z') :=
  hZ.tri (T := fun a b c => a * b * c) (ap_bdd hW hδ hA) hZ' hW hδ mul_tel₃
    (fun a b c => by
      simp only [hsS_apply, opn_apply]
      refine (hs_mul_le_right _ _).trans (mul_le_mul (hs_mul_le_right _ _) (opn_le_hs c) (norm_nonneg _) ?_)
      exact mul_nonneg (hsNorm_nonneg' _) (norm_nonneg _))
    (fun _ b _ h _ h' => h.mid h' b) hM

lemma Ap.hs_opn {P : Matrix n n ℂ → Prop} (h : Ap W δ hsS P Na A) : Ap W δ opn P Na A := by
  obtain ⟨h1, x', h2, h3, h4⟩ := h
  exact ⟨(opn_le_hs _).trans h1, x', h2, (opn_le_hs _).trans h3, (opn_le_hs _).trans h4⟩

lemma ap_one (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hw : 0 ≤ w) : Ap W δ opn (Rng pos w) 0 (1 : Matrix n n ℂ) :=
  Ap.exact hW hδ (Rng.one hw) (by rw [pow_zero]; exact norm_one_le)

lemma ap_csmul {m : Type*} [Fintype m] {ν : AddGroupSeminorm (Matrix m m ℂ)} {P : Matrix m m ℂ → Prop} {X : Matrix m m ℂ}
    (h : Ap W δ ν P Na X) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hν : ∀ (c : ℂ) a, ν (c • a) ≤ ‖c‖ * ν a) {c : ℂ} {k : ℕ}
    (hc : ‖c‖ ≤ W ^ k) (hP : ∀ a, P a → P (c • a)) (hM : Na + k ≤ M) : Ap W δ ν P M (c • X) :=
  h.map (L := fun a => c • a) hW (fun a b => smul_sub c a b)
    (fun a => (hν c a).trans (mul_le_mul_of_nonneg_right hc (apply_nonneg _ _))) hP hM hδ

lemma opn_smul (c : ℂ) (a : Matrix n n ℂ) : opn (c • a) ≤ ‖c‖ * opn a := (norm_smul c a).le

omit [DecidableEq n] in
lemma hsS_smul (c : ℂ) (a : Matrix n n ℂ) : hsS (c • a) ≤ ‖c‖ * hsS a := by
  change hsNorm (c • a) ≤ ‖c‖ * hsNorm a
  refine hsNorm_le_of_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (le_of_eq ?_)
  rw [mul_pow, hsNorm_sq_eq_sum, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

end Products

section Traces

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Norm bounds -/

lemma l2S_siteTraces_le (E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : l2S (siteTraces E) ≤ (√(M : ℝ))⁻¹ * hsNorm E := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hsNorm_nonneg' _))
  rw [l2S_sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsNorm_sq_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖∑ a : Fin M, E (x, a) (x, a)‖ ^ 2 ≤ (M : ℝ) * ∑ a : Fin M, ‖E (x, a) (x, a)‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) (fun _ => (1 : ℝ)) fun a => ‖E (x, a) (x, a)‖
    simpa using h
  have h2 : ∑ a : Fin M, ‖E (x, a) (x, a)‖ ^ 2 ≤ ∑ a : Fin M, ∑ q, ‖E (x, a) q‖ ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun q => ‖E (x, a) q‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  rw [siteTraces, siteTrace, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (sq_nonneg _)).trans_eq ?_
  rcases eq_or_ne (M : ℝ) 0 with h | h
  · simp [h]
  · field_simp

lemma hsNorm_orbDiag (f : Λ → ℂ) : hsNorm (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = √(M : ℝ) * l2S f := by
  have h : ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, ‖(orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 =
      (M : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have h1 : ∀ p : Λ × Fin M, ∑ q : Λ × Fin M, ‖(orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 = ‖f p.1‖ ^ 2 := by
      intro p
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [orbDiag, Matrix.diagonal_apply_ne _ hq.symm]) (by simp)]
      simp [orbDiag]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type, Finset.mul_sum]
    simp
  rw [hsNorm, h, Real.sqrt_mul (Nat.cast_nonneg _), l2S_eq]

lemma norm_diagonal_le_l2S {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℂ) : ‖Matrix.diagonal f‖ ≤ l2S f := by
  refine QD.Lib.norm_diagonal_le (apply_nonneg _ _) fun k => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 f : EuclideanSpace ℂ n) k

lemma hsNorm_orbDiag_mul_le (f : Λ → ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    hsNorm ((orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * Z) ≤ √(M : ℝ) * ‖Z‖ * l2S f := by
  refine hsNorm_le_of_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (apply_nonneg _ _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2S_sq]
  have h1 : ∀ p : Λ × Fin M, ∑ q, ‖((orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * Z) p q‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖f p.1‖ ^ 2 := by
    intro p
    have e : ∀ q, ‖((orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * Z) p q‖ ^ 2 = ‖f p.1‖ ^ 2 * ‖Z p q‖ ^ 2 := fun q => by
      rw [orbDiag, Matrix.diagonal_mul, norm_mul, mul_pow]
    rw [Finset.sum_congr rfl fun q _ => e q, ← Finset.mul_sum, mul_comm (‖Z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (sum_norm_sq_row_le Z p) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => h1 p).trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ _y : Fin M, ‖Z‖ ^ 2 * ‖f x‖ ^ 2 = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `‖𝒳(Z, Z')‖ ≤ ‖Z‖ ‖Z'‖` in the operator norm ((7.42), proof of Lemma 7.10). -/
lemma norm_twoRes_le_mul (hM : 1 ≤ M) (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖twoRes Z Z'‖ ≤ ‖Z‖ * ‖Z'‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  have hv : twoRes Z Z' *ᵥ v.ofLp = siteTraces (Z * orbDiag v.ofLp * Z') := by
    funext x
    exact (QD.Lib.siteTrace_mul_orbDiag_mul Z Z' v.ofLp x).symm
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (twoRes Z Z') v‖ = l2S (siteTraces (Z * orbDiag v.ofLp * Z')) := by
    rw [← hv]
    rfl
  have hM0 : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  have h2 : hsNorm (Z * orbDiag v.ofLp * Z') ≤ ‖Z‖ * (√(M : ℝ) * ‖Z'‖ * l2S v.ofLp) := by
    rw [Matrix.mul_assoc]
    exact (hs_mul_le_left _ _).trans (mul_le_mul_of_nonneg_left (hsNorm_orbDiag_mul_le _ _) (norm_nonneg _))
  rw [h1]
  refine (l2S_siteTraces_le _).trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hM0.le)).trans_eq ?_)
  have h3 : l2S v.ofLp = ‖v‖ := rfl
  rw [h3]
  field_simp

/-! ### Linearity -/

lemma twoRes_sub_tel (a a' b b' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes a b - twoRes a' b' = twoRes (a - a') b + twoRes a' (b - b') := by
  ext x y
  simp only [twoRes, Matrix.sub_apply, Matrix.add_apply, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma siteTraces_sub' (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : siteTraces (Z - Z') = siteTraces Z - siteTraces Z' := by
  funext x
  simp only [siteTraces, siteTrace, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma orbDiag_sub' (f g : Λ → ℂ) :
    (orbDiag (f - g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbDiag f - orbDiag g := by
  simp only [orbDiag, Matrix.diagonal_sub, Pi.sub_apply]

/-! ### Supports -/

variable {x0 : Λ} {D w : ℝ} {Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ}

lemma exists_of_twoRes_ne_zero {x y : Λ} (h : twoRes Z Z' x y ≠ 0) : ∃ a b, Z (x, a) (y, b) ≠ 0 ∧ Z' (y, b) (x, a) ≠ 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨a, b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩

lemma supp_twoRes_left (h : Supp Prod.fst x0 D Z) : Supp id x0 D (twoRes Z Z') := fun x y hxy => by
  obtain ⟨a, b, h1, -⟩ := exists_of_twoRes_ne_zero hxy
  exact h (x, a) (y, b) h1

lemma supp_twoRes_right (h : Supp Prod.fst x0 D Z') : Supp id x0 D (twoRes Z Z') := fun x y hxy => by
  obtain ⟨a, b, -, h2⟩ := exists_of_twoRes_ne_zero hxy
  exact (h (y, b) (x, a) h2).symm

lemma rng_twoRes (h : Rng Prod.fst w Z) : Rng id w (twoRes Z Z') := fun x y hxy => by
  obtain ⟨a, b, h1, -⟩ := exists_of_twoRes_ne_zero hxy
  exact h (x, a) (y, b) h1

lemma supp_siteTraces (h : Supp Prod.fst x0 D Z) : VSupp x0 D (siteTraces Z) := fun x hx => by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
  exact (h (x, a) (x, a) ha).1

lemma vsupp_orbDiag (h : VSupp x0 D f) : Supp Prod.fst x0 D (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
  fun p q hpq => by
    obtain rfl : p = q := by_contra fun hne => hpq (Matrix.diagonal_apply_ne _ hne)
    have hp : f p.1 ≠ 0 := by simpa [QD.orbDiag] using hpq
    exact ⟨h _ hp, h _ hp⟩

lemma vsupp_diagonal (h : VSupp x0 D f) : Supp id x0 D (Matrix.diagonal f) := fun x y hxy => by
  obtain rfl : x = y := by_contra fun hne => hxy (Matrix.diagonal_apply_ne _ hne)
  have hx : f x ≠ 0 := by simpa using hxy
  exact ⟨h _ hx, h _ hx⟩

/-! ### Approximants -/

variable {W δ : ℝ} {N N' K : ℕ}

lemma ap_twoRes_band (hM1 : 1 ≤ M) {Na Nb : ℕ} (hA : Ap W δ opn (Rng Prod.fst w) Na Z)
    (hB : Ap W δ opn (fun _ => True) Nb Z') (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hK : Na + Nb + 1 ≤ K) :
    Ap W δ opn (Rng id w) K (twoRes Z Z') :=
  hA.bil (B := fun a b => twoRes a b) hB hW hδ twoRes_sub_tel
    (fun a b => norm_twoRes_le_mul hM1 a b) (fun _ _ h _ => rng_twoRes h) hK

lemma ap_twoRes_left (hM1 : 1 ≤ M) {Na Nb : ℕ} (hA : Ap W δ opn (Supp Prod.fst x0 D) Na Z)
    (hB : ‖Z'‖ ≤ W ^ Nb) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hK : Na + Nb + 1 ≤ K) :
    Ap W δ opn (Supp id x0 D) K (twoRes Z Z') :=
  hA.bil (B := fun a b => twoRes a b) (ap_bdd hW hδ hB) hW hδ twoRes_sub_tel
    (fun a b => norm_twoRes_le_mul hM1 a b) (fun _ _ h _ => supp_twoRes_left h) hK

lemma ap_twoRes_right (hM1 : 1 ≤ M) {Na Nb : ℕ} (hA : ‖Z‖ ≤ W ^ Na) (hB : Ap W δ opn (Supp Prod.fst x0 D) Nb Z')
    (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hK : Na + Nb + 1 ≤ K) : Ap W δ opn (Supp id x0 D) K (twoRes Z Z') :=
  (ap_bdd hW hδ hA).bil (B := fun a b => twoRes a b) hB hW hδ twoRes_sub_tel
    (fun a b => norm_twoRes_le_mul hM1 a b) (fun _ _ _ h => supp_twoRes_right h) hK

lemma ap_siteTraces (hM1 : 1 ≤ M) (h : Ap W δ hsS (Supp Prod.fst x0 D) N Z) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hK : N ≤ K) :
    Ap W δ l2S (VSupp x0 D) K (siteTraces Z) := by
  refine h.map (L := fun a => siteTraces a) (m := 0) hW siteTraces_sub' (fun a => ?_) (fun _ h => supp_siteTraces h) (by omega) hδ
  have h1 : (1 : ℝ) ≤ √(M : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hM1)
  rw [pow_zero, one_mul]
  exact (l2S_siteTraces_le a).trans (mul_le_of_le_one_left (hsNorm_nonneg' _) (inv_le_one_of_one_le₀ h1))

lemma ap_orbDiag {m : ℕ} (h : Ap W δ l2S (VSupp x0 D) N f) (hM : √(M : ℝ) ≤ W ^ m) (hW : 2 ≤ W) (hδ : 0 ≤ δ)
    (hK : N + m ≤ K) : Ap W δ hsS (Supp Prod.fst x0 D) K (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  refine h.map (L := fun a => orbDiag a) (m := m) hW orbDiag_sub' (fun a => ?_) (fun _ h => vsupp_orbDiag h) hK hδ
  rw [hsS_apply, hsNorm_orbDiag]
  exact mul_le_mul_of_nonneg_right hM (apply_nonneg _ _)

lemma ap_diagonal (h : Ap W δ l2S (VSupp x0 D) N f) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hK : N ≤ K) :
    Ap W δ opn (Supp id x0 D) K (Matrix.diagonal f) := by
  refine h.map (L := fun a => Matrix.diagonal a) (m := 0) hW (fun a b => (Matrix.diagonal_sub a b).symm)
    (fun a => ?_) (fun _ h => vsupp_diagonal h) (by omega) hδ
  rw [pow_zero, one_mul]
  exact norm_diagonal_le_l2S a

lemma ap_mulVec {Na Nf : ℕ} {E : ℝ} {A : Matrix Λ Λ ℂ} (hA : Ap W δ opn (Rng id w) Na A)
    (hf : Ap W δ l2S (VSupp x0 D) Nf f) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (h : D + w ≤ E) (hK : Na + Nf + 1 ≤ K) :
    Ap W δ l2S (VSupp x0 E) K (A *ᵥ f) := by
  refine hA.bil (B := fun a b => a *ᵥ b) hf hW hδ (fun a a' b b' => ?_) (fun a b => ?_) (fun _ _ ha hb => hb.mulVec ha h) hK
  · rw [Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  · exact Matrix.l2_opNorm_mulVec a (WithLp.toLp 2 b)

end Traces

section Coefficients

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The directions of a root -/

lemma supDist_upper_le_one (b : BondIndex Λ) : supDist b.upper.1 b.1.1.1 ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  change ((b.1.1.1 + coordVec b.1.2) i - b.1.1.1 i).natAbs ≤ 1
  rw [Pi.add_apply, QD.Lib.WalkOps.coordVec_apply]
  split_ifs <;> omega

lemma supp_direction (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) (r : Root Λ) (h : ι.root = r) {D : ℝ} (hD : 1 ≤ D) :
    Supp Prod.fst r.site D (direction S ι) := by
  intro p q hpq
  have h1 := QD.Lib.MatrixNorms.direction_support S ι p q hpq
  rw [h] at h1
  have h0 : ∀ x : Λ, x = r.site → Near r.site D x := fun x hx => by
    unfold Near
    rw [hx, QD.Lib.Walk.supDist_self, Nat.cast_zero]
    linarith
  rcases r with x | b
  · exact ⟨h0 _ h1.1, h0 _ h1.2⟩
  · have hu : Near (Root.site (.inr b)) D b.upper := le_trans (by exact_mod_cast supDist_upper_le_one b) hD
    rcases h1 with h1 | h1
    · exact ⟨h0 _ h1.1, h1.2 ▸ hu⟩
    · exact ⟨h1.1 ▸ hu, h0 _ h1.2⟩

lemma card_directionSet_le (r : Root Λ) : (M7.directionSet r : Finset (CubeDirection Λ M)).card ≤ 5 * M ^ 2 := by
  let f : CubeDirection Λ M → Fin M ⊕ (Fin M × Fin M × Bool) ⊕ (Fin M × Fin M × Bool) := fun ι =>
    match ι with
    | .inl (_, a) => .inl a
    | .inr (.inl (p, b)) => .inr (.inl (p.1.2.1, p.1.2.2, b))
    | .inr (.inr (_, a, a', b)) => .inr (.inr (a, a', b))
  have hf : Set.InjOn f (M7.directionSet r : Finset (CubeDirection Λ M)) := by
    intro ι hι κ hκ h
    have hr : ι.root = κ.root := by
      simp only [M7.directionSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hι hκ
      rw [hι, hκ]
    rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, a'⟩, hp⟩, b⟩ | ⟨β, a, a', b⟩ <;>
      rcases κ with ⟨y, c⟩ | ⟨⟨⟨y, c, c'⟩, hq⟩, d⟩ | ⟨γ, c, c', d⟩ <;>
      simp only [f, CubeDirection.root, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h hr
    · rw [h, hr]
    · obtain ⟨h1, h2, h3⟩ := h
      subst hr h1 h2 h3
      rfl
    · obtain ⟨h1, h2, h3⟩ := h
      subst hr h1 h2 h3
      rfl
  refine (Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hf).trans ?_
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  · nlinarith

lemma card_directionSet_le_pow (r : Root Λ) {W : ℝ} {u : ℕ} (hW : 2 ≤ W) (hu : 3 ≤ u) (hM : (M : ℝ) ≤ W ^ u) :
    ((M7.directionSet r : Finset (CubeDirection Λ M)).card : ℝ) ≤ W ^ (3 * u) := by
  have h1 : ((M7.directionSet r : Finset (CubeDirection Λ M)).card : ℝ) ≤ 5 * (M : ℝ) ^ 2 := by
    exact_mod_cast card_directionSet_le r
  have h5 : (5 : ℝ) ≤ W ^ u := by
    have : (8 : ℝ) ≤ W ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hW 3)
    exact le_trans (by linarith) (pow_le_pow_right₀ (by linarith) hu)
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2
  refine h1.trans ((mul_le_mul h5 h2 (sq_nonneg _) (pow_nonneg (by linarith) _)).trans_eq ?_)
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-! ### The coefficients of one resolvent -/

/-- The data of the localization at one root: the size `W`, the accuracy `δ`, the exponent unit `u` and the width unit `U`. -/
structure Scales (M : ℕ) (W δ U : ℝ) (u : ℕ) : Prop where
  hW : 2 ≤ W
  hδ : 0 ≤ δ
  hU : 1 ≤ U
  hu : 3 ≤ u
  hM1 : 1 ≤ M
  hM : (M : ℝ) ≤ W ^ u

variable {W δ U : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ} {s s' : ℝ} {G G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The walk matrix: entries in `[0, 1]`, operator norm at most one, range one. -/
structure WalkOK (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  le_one : ∀ x y, S x y ≤ 1
  norm : ‖cplx S‖ ≤ 1
  range : Rng id 1 (cplx S)

lemma WalkOK.ap (hS : WalkOK S) (h : Scales M W δ U u) : Ap W δ opn (Rng id U) 0 (cplx S) :=
  Ap.exact h.hW h.hδ (hS.range.mono h.hU) (by rw [pow_zero]; exact hS.norm)

lemma norm_coe_le_pow {t W : ℝ} {k : ℕ} (hW : 2 ≤ W) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖(t : ℂ)‖ ≤ W ^ k := by
  rw [Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1.trans (one_le_pow₀ (by linarith))

/-- The resolvent has a band approximation and `𝓘` has one of twice the width. -/
structure ResOK (W δ U : ℝ) (u : ℕ) (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  band : Ap W δ opn (Rng Prod.fst U) u G
  solve : Ap W δ opn (Rng id (2 * U)) (7 * u) (traceSolve S s G)

/-- The coefficients of one resolvent in the direction `ι` of the root `r`. -/
lemma ap_direction_coeffs (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hG : ResOK W δ U u S s G) (r : Root Λ) (ι : CubeDirection Λ M) (hι : ι.root = r) :
    Ap W δ hsS (Supp Prod.fst r.site (2 * U)) (3 * u) (G * direction S ι * G) ∧
    Ap W δ l2S (VSupp r.site (4 * U)) (11 * u) (traceCoeff S s G (direction S ι)) ∧
    Ap W δ hsS (Supp Prod.fst r.site (5 * U)) (14 * u) (modDirection S s G (direction S ι)) ∧
    Ap W δ hsS (Supp Prod.fst r.site (6 * U)) (17 * u) (G * modDirection S s G (direction S ι) * G) ∧
    Ap W δ hsS (Supp Prod.fst r.site (6 * U)) (17 * u) (resolventNoise S s G ι) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have hV : ∀ D, U ≤ D → Ap W δ hsS (Supp Prod.fst r.site D) 0 (direction S ι : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    intro D hD
    refine Ap.exact hW hδ (supp_direction S ι r hι (le_trans hU hD)) ?_
    have h2 := QD.Lib.Direction.hsNorm_direction_sq S hS.nonneg hS.le_one ι
    have h3 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.hM1)
    rw [pow_zero, hsS_apply]
    nlinarith [hsNorm_nonneg' (direction S ι : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)]
  have h1 : Ap W δ hsS (Supp Prod.fst r.site (2 * U)) (3 * u) (G * direction S ι * G) :=
    ap_sand_hs hG.band (hV U le_rfl) hG.band hW hδ (by linarith) (by linarith) (by omega)
  have hf : Ap W δ l2S (VSupp r.site (4 * U)) (11 * u) (traceCoeff S s G (direction S ι)) := by
    have h2 := ap_siteTraces h.hM1 h1 hW hδ le_rfl
    exact (ap_mulVec (E := 4 * U) (K := 11 * u) hG.solve h2 hW hδ (by linarith) (by omega)).neg fun _ => VSupp.neg
  have hSf : Ap W δ l2S (VSupp r.site (5 * U)) (12 * u) (cplx S *ᵥ traceCoeff S s G (direction S ι)) :=
    ap_mulVec (hS.ap h) hf hW hδ (by linarith) (by omega)
  have hsM : √(M : ℝ) ≤ W ^ u := by
    refine le_trans ?_ h.hM
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast h.hM1
    calc √(M : ℝ) ≤ √((M : ℝ) * M) := Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) h1)
      _ = M := Real.sqrt_mul_self (by linarith)
  have hD : Ap W δ hsS (Supp Prod.fst r.site (5 * U)) (13 * u)
      (orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    ap_orbDiag hSf hsM hW hδ (by omega)
  have hV' : Ap W δ hsS (Supp Prod.fst r.site (5 * U)) (14 * u) (modDirection S s G (direction S ι)) := by
    have h2 := ap_csmul (M := 13 * u) hD hW hδ hsS_smul (c := ((1 - s : ℝ) : ℂ)) (k := 0)
      (norm_coe_le_pow hW hs0 hs1) (fun _ => Supp.smul _) (by omega)
    exact (hV _ (by linarith)).sub h2 hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  have h3 : Ap W δ hsS (Supp Prod.fst r.site (6 * U)) (17 * u) (G * modDirection S s G (direction S ι) * G) :=
    ap_sand_hs hG.band hV' hG.band hW hδ (by linarith) (by linarith) (by omega)
  exact ⟨h1, hf, hV', h3, h3.neg fun _ => Supp.neg⟩

/-- The drifts of one resolvent at the root `r`. -/
lemma ap_drift_coeffs (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hG : ResOK W δ U u S s G) (r : Root Λ) :
    Ap W δ l2S (VSupp r.site (8 * U)) (45 * u) (rootTraceDrift S s G r) ∧
    Ap W δ hsS (Supp Prod.fst r.site (10 * U)) (51 * u) (rootDrift S s G r) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have hGn : ‖G‖ ≤ W ^ u := hG.band.le
  have hterm : ∀ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = r),
      Ap W δ hsS (Supp Prod.fst r.site (5 * U)) (31 * u)
        (modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) -
          direction S ι * G * direction S ι) := by
    intro ι hι
    have hι' : ι.root = r := (Finset.mem_filter.1 hι).2
    have hV' := (ap_direction_coeffs h hS hs0 hs1 hG r ι hι').2.2.1
    have hV : Ap W δ hsS (Supp Prod.fst r.site (5 * U)) 0 (direction S ι : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      refine Ap.exact hW hδ (supp_direction S ι r hι' (by linarith)) ?_
      have h2 := QD.Lib.Direction.hsNorm_direction_sq S hS.nonneg hS.le_one ι
      have h3 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.hM1)
      rw [pow_zero, hsS_apply]
      nlinarith [hsNorm_nonneg' (direction S ι : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)]
    have h1 := ap_mid_hs (M := 30 * u) hV' hGn hV' hW hδ (by omega)
    have h2 := ap_mid_hs (M := 30 * u) hV hGn hV hW hδ (by omega)
    exact h1.sub h2 hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  have h0 : Ap W δ hsS (Supp Prod.fst r.site (5 * U)) (34 * u) (upsilonZero S s G r) :=
    Ap.sum (m := 3 * u) hterm hW hδ Supp.zero (fun _ _ => Supp.add) (card_directionSet_le_pow r hW hu h.hM) (by omega)
  have h1 : Ap W δ hsS (Supp Prod.fst r.site (6 * U)) (37 * u) (G * upsilonZero S s G r * G) :=
    ap_sand_hs hG.band h0 hG.band hW hδ (by linarith) (by linarith) (by omega)
  have hf : Ap W δ l2S (VSupp r.site (8 * U)) (45 * u) (rootTraceDrift S s G r) :=
    ap_mulVec hG.solve (ap_siteTraces h.hM1 h1 hW hδ le_rfl) hW hδ (by linarith) (by omega)
  have hSf : Ap W δ l2S (VSupp r.site (9 * U)) (46 * u) (cplx S *ᵥ rootTraceDrift S s G r) :=
    ap_mulVec (hS.ap h) hf hW hδ (by linarith) (by omega)
  have hsM : √(M : ℝ) ≤ W ^ u := by
    refine le_trans ?_ h.hM
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast h.hM1
    calc √(M : ℝ) ≤ √((M : ℝ) * M) := Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) h1)
      _ = M := Real.sqrt_mul_self (by linarith)
  have hD : Ap W δ hsS (Supp Prod.fst r.site (9 * U)) (47 * u)
      (orbDiag (cplx S *ᵥ rootTraceDrift S s G r) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    ap_orbDiag hSf hsM hW hδ (by omega)
  have hY : Ap W δ hsS (Supp Prod.fst r.site (9 * U)) (48 * u) (upsilon S s G r) := by
    have h2 := ap_csmul (M := 47 * u) hD hW hδ hsS_smul (c := ((1 - s : ℝ) : ℂ)) (k := 0)
      (norm_coe_le_pow hW hs0 hs1) (fun _ => Supp.smul _) (by omega)
    exact (h0.imp fun _ hz => hz.mono (by linarith)).add h2 hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  exact ⟨hf, ap_sand_hs hG.band hY hG.band hW hδ (by linarith) (by linarith) (by omega)⟩

/-! ### The coefficients of `X`, `𝒴` and `v` -/

/-- `𝓡`, `𝓡'` and `X` have band approximations. -/
structure PairOK (W δ U : ℝ) (u : ℕ) (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  left : ResOK W δ U u S s G₁
  right : ResOK W δ U u S s G₂
  contL : Ap W δ opn (Rng id (2 * U)) (7 * u) (contFactorLeft S (s' - s) (twoRes G₁ G₂))
  contR : Ap W δ opn (Rng id (2 * U)) (7 * u) (contFactorRight S (s' - s) (twoRes G₁ G₂))

lemma ap_pairNoise (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hG : PairOK W δ U u S s s' G₁ G₂) (r : Root Λ) (ι : CubeDirection Λ M) (hι : ι.root = r) :
    Ap W δ opn (Supp id r.site (6 * U)) (20 * u) (pairNoise S s G₁ G₂ ι) ∧
    Ap W δ opn (Supp id r.site (8 * U)) (36 * u) (M7.contNoise S s s' G₁ G₂ ι) ∧
    Ap W δ l2S (VSupp r.site (4 * U)) (12 * u) (M7.traceGapNoise S s G₁ G₂ ι) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have c1 := ap_direction_coeffs h hS hs0 hs1 hG.left r ι hι
  have c2 := ap_direction_coeffs h hS hs0 hs1 hG.right r ι hι
  have h1 := ap_twoRes_left (K := 19 * u) h.hM1 c1.2.2.2.2.hs_opn hG.right.band.le hW hδ (by omega)
  have h2 := ap_twoRes_right (K := 19 * u) h.hM1 hG.left.band.le c2.2.2.2.2.hs_opn hW hδ (by omega)
  have hN : Ap W δ opn (Supp id r.site (6 * U)) (20 * u) (pairNoise S s G₁ G₂ ι) :=
    h1.add h2 hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  refine ⟨hN, ap_sand hG.contL hN hG.contR hW hδ (by linarith) (by linarith) (by omega), ?_⟩
  have e : M7.traceGapNoise S s G₁ G₂ ι =
      (2 * Complex.I)⁻¹ • (traceCoeff S s G₁ (direction S ι) - traceCoeff S s G₂ (direction S ι)) := by
    funext x
    simp only [M7.traceGapNoise, traceGap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  rw [e]
  have h3 := c1.2.1.sub c2.2.1 (M := 12 * u) hW hδ (fun _ _ => VSupp.add) (fun _ => VSupp.neg) (by omega) (by omega)
  refine h3.map (L := fun f => (2 * Complex.I)⁻¹ • f) (m := 0) hW (fun a b => smul_sub _ a b) (fun a => ?_)
    (fun _ => VSupp.smul _) (by omega) hδ
  rw [pow_zero, one_mul]
  change ‖(2 * Complex.I)⁻¹ • (WithLp.toLp 2 a : EuclideanSpace ℂ Λ)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ Λ)‖
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  norm_num

lemma ap_pairDrift (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hss : 0 ≤ s' - s) (hss1 : s' - s ≤ 1) (hG : PairOK W δ U u S s s' G₁ G₂) (r : Root Λ) :
    Ap W δ opn (Supp id r.site (10 * U)) (55 * u) (pairRootDrift S s G₁ G₂ r) ∧
    Ap W δ opn (Supp id r.site (12 * U)) (71 * u) (M7.contRootDrift S s s' G₁ G₂ r) ∧
    Ap W δ l2S (VSupp r.site (8 * U)) (46 * u) (M7.traceGapRootDrift S s G₁ G₂ r) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have d1 := ap_drift_coeffs h hS hs0 hs1 hG.left r
  have d2 := ap_drift_coeffs h hS hs0 hs1 hG.right r
  have h1 := ap_twoRes_left (K := 53 * u) h.hM1 d1.2.hs_opn hG.right.band.le hW hδ (by omega)
  have h2 := ap_twoRes_right (K := 53 * u) h.hM1 hG.left.band.le d2.2.hs_opn hW hδ (by omega)
  have h12 := h1.add h2 (M := 54 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have hterm : ∀ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = r),
      Ap W δ opn (Supp id r.site (10 * U)) (36 * u)
        (twoRes (G₁ * modDirection S s G₁ (direction S ι) * G₁) (G₂ * modDirection S s G₂ (direction S ι) * G₂) -
          twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂)) := by
    intro ι hι
    have hι' : ι.root = r := (Finset.mem_filter.1 hι).2
    have c1 := ap_direction_coeffs h hS hs0 hs1 hG.left r ι hι'
    have c2 := ap_direction_coeffs h hS hs0 hs1 hG.right r ι hι'
    have e1 := ap_twoRes_left (K := 35 * u) h.hM1 c1.2.2.2.1.hs_opn c2.2.2.2.1.hs_opn.le hW hδ (by omega)
    have e2 := ap_twoRes_left (K := 35 * u) h.hM1 c1.1.hs_opn c2.1.hs_opn.le hW hδ (by omega)
    exact (e1.imp fun _ hz => hz.mono (by linarith)).sub (e2.imp fun _ hz => hz.mono (by linarith)) hW hδ
      (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  have h3 := Ap.sum (M := 39 * u) (m := 3 * u) hterm hW hδ Supp.zero (fun _ _ => Supp.add)
    (card_directionSet_le_pow r hW hu h.hM) (by omega)
  have hΨ : Ap W δ opn (Supp id r.site (10 * U)) (55 * u) (pairRootDrift S s G₁ G₂ r) :=
    h12.add h3 hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have hRS : ‖cplx S * contFactorLeft S (s' - s) (twoRes G₁ G₂)‖ ≤ W ^ (7 * u) :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS.norm).trans hG.contL.le)
  have hquad : ∀ ι ∈ M7.directionSet r, Ap W δ opn (Supp id r.site (6 * U)) (49 * u)
      (pairNoise S s G₁ G₂ ι * cplx S * contFactorLeft S (s' - s) (twoRes G₁ G₂) * pairNoise S s G₁ G₂ ι) := by
    intro ι hι
    have hι' : ι.root = r := (Finset.mem_filter.1 hι).2
    have hN := (ap_pairNoise h hS hs0 hs1 hG r ι hι').1
    rw [Matrix.mul_assoc (pairNoise S s G₁ G₂ ι)]
    exact ap_mid hN hRS hN hW hδ (by omega)
  have h4 := Ap.sum (M := 52 * u) (m := 3 * u) hquad hW hδ Supp.zero (fun _ _ => Supp.add)
    (card_directionSet_le_pow r hW hu h.hM) (by omega)
  have h5 := ap_csmul (M := 52 * u) h4 hW hδ opn_smul (c := ((s' - s : ℝ) : ℂ)) (k := 0)
    (norm_coe_le_pow hW hss hss1) (fun _ => Supp.smul _) (by omega)
  have h6 := hΨ.add (h5.imp fun _ hz => hz.mono (show 6 * U ≤ 10 * U by linarith)) (M := 56 * u) hW hδ
    (fun _ _ => Supp.add) (by omega) (by omega)
  refine ⟨hΨ, ap_sand hG.contL h6 hG.contR hW hδ (by linarith) (by linarith) (by omega), ?_⟩
  have e : M7.traceGapRootDrift S s G₁ G₂ r =
      (2 * Complex.I)⁻¹ • (rootTraceDrift S s G₁ r - rootTraceDrift S s G₂ r) := by
    funext x
    simp only [M7.traceGapRootDrift, traceGap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  rw [e]
  have h7 := d1.1.sub d2.1 (M := 46 * u) hW hδ (fun _ _ => VSupp.add) (fun _ => VSupp.neg) (by omega) (by omega)
  refine h7.map (L := fun f => (2 * Complex.I)⁻¹ • f) (m := 0) hW (fun a b => smul_sub _ a b) (fun a => ?_)
    (fun _ => VSupp.smul _) (by omega) hδ
  rw [pow_zero, one_mul]
  change ‖(2 * Complex.I)⁻¹ • (WithLp.toLp 2 a : EuclideanSpace ℂ Λ)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ Λ)‖
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  norm_num

end Coefficients

end QD.Lib.Approx
