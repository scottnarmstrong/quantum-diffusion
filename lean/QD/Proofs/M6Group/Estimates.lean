module

public import QD.Proofs.M6Group.Blocks
public import Mathlib.Analysis.MeanInequalities

/-!
# Lemma 10.5: the estimates, for an abstract profile and a resolvent with block bounds
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Group

open QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The properties of the profile `p` used by the estimates; `t = √h`, `τ = 1 - s`. -/
structure Env (p : Λ → Λ → ℝ) (x0 : Λ) (K t τ : ℝ) : Prop where
  hK : 1 ≤ K
  ht : 0 < t
  hτ : 0 ≤ τ
  hτt : τ * t ^ 4 ≤ 1
  pos : ∀ u v, 0 < p u v
  symm : ∀ u v, p u v = p v u
  near : ∀ w : Λ, supDist w.1 x0.1 ≤ 1 → ∀ v, p w v ≤ K * p x0 v
  ff_h2 : ∀ x y, ∑ u, p x u ^ 2 * p u y ^ 2 ≤ K * t ^ 4 * p x y ^ 2
  ff_h : ∀ x y, ∑ u, p x u ^ 2 * p u y ^ 2 ≤ K * t ^ 2
  f2f : ∀ x y, ∑ u, (p x u ^ 2) ^ 2 * p u y ^ 2 ≤ K * t ^ 2 * p x y ^ 2
  f32 : ∀ x y, ∑ u, p x u ^ 3 * p u y ≤ K * t ^ 3 * p x y
  row : ∀ x, ∑ y, p x y ≤ K * t ^ 5
  far : ∀ x y, p x x0 ≤ K * p x y ∨ p y x0 ≤ K * p x y

/-- The three-site sum `𝒮(x,y)` of (10.18). -/
@[expose] noncomputable def three (p : Λ → Λ → ℝ) (x0 x y : Λ) : ℝ := ∑ u, p x0 u ^ 2 * p x u * p u y

section

variable {p : Λ → Λ → ℝ} {x0 : Λ} {K t τ : ℝ} (E : Env p x0 K t τ)
include E

lemma Env.K0 : 0 ≤ K := zero_le_one.trans E.hK

lemma Env.p0 (u v : Λ) : 0 ≤ p u v := (E.pos u v).le

lemma Env.pow_le {a b : ℕ} (h : a ≤ b) : K ^ a ≤ K ^ b := pow_le_pow_right₀ E.hK h

lemma three_nonneg (x y : Λ) : 0 ≤ three p x0 x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (E.p0 _ _)) (E.p0 _ _)

lemma three_symm (x y : Λ) : three p x0 x y = three p x0 y x := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [E.symm x u, E.symm u y]
  ring

lemma three_sq_le (x y : Λ) :
    three p x0 x y ^ 2 ≤ (∑ u, p x0 u ^ 2 * p u x ^ 2) * ∑ u, p x0 u ^ 2 * p u y ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun u _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun u _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun u _ => le_of_eq ?_
  rw [E.symm x u]
  ring

lemma three_le_h2 (x y : Λ) : three p x0 x y ≤ K * t ^ 4 * p x x0 * p y x0 := by
  have h0 : 0 ≤ K * t ^ 4 * p x x0 * p y x0 := by
    have := E.K0; have := E.ht; have := E.p0 x x0; have := E.p0 y x0; positivity
  refine (abs_le_of_sq_le_sq' ((three_sq_le E x y).trans ?_) h0).2
  refine (mul_le_mul (E.ff_h2 x0 x) (E.ff_h2 x0 y) (Finset.sum_nonneg fun u _ => by positivity)
    (by have := E.K0; have := E.ht; positivity)).trans_eq ?_
  rw [E.symm x0 x, E.symm x0 y]
  ring

lemma three_le_h32 (x y : Λ) : three p x0 x y ≤ K ^ 2 * t ^ 3 * p x y := by
  have hK := E.K0
  have ht := E.ht
  have key : ∀ a b : Λ, p a x0 ≤ K * p a b → three p x0 a b ≤ K ^ 2 * t ^ 3 * p a b := by
    intro a b hab
    have ha := E.p0 a x0
    have h1 : three p x0 a b ≤ K * t ^ 3 * p a x0 := by
      refine (abs_le_of_sq_le_sq' ((three_sq_le E a b).trans ?_) (by positivity)).2
      refine (mul_le_mul (E.ff_h2 x0 a) (E.ff_h x0 b) (Finset.sum_nonneg fun u _ => by positivity)
        (by positivity)).trans_eq ?_
      rw [E.symm x0 a]
      ring
    refine h1.trans ((mul_le_mul_of_nonneg_left hab (by positivity)).trans_eq ?_)
    ring
  rcases E.far x y with h | h
  · exact key x y h
  · rw [three_symm E, E.symm x y]
    exact key y x (by rwa [E.symm y x])

/-- The bilinear form of the profile matrix between two square-summable vectors. -/
lemma bilinear_le (α β : Λ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hα : ∑ u, α u ^ 2 ≤ a ^ 2)
    (hβ : ∑ u, β u ^ 2 ≤ b ^ 2) : ∑ u, ∑ v, α u * p u v * β v ≤ K * t ^ 5 * a * b := by
  have hR : 0 ≤ K * t ^ 5 := by have := E.K0; have := E.ht; positivity
  have h1 : ∀ u v, α u * p u v * β v ≤
      b / (2 * a) * (α u ^ 2 * p u v) + a / (2 * b) * (β v ^ 2 * p u v) := by
    intro u v
    have h2 : α u * β v ≤ b / (2 * a) * α u ^ 2 + a / (2 * b) * β v ^ 2 := by
      have e : b / (2 * a) * α u ^ 2 + a / (2 * b) * β v ^ 2 - α u * β v =
          (b * α u - a * β v) ^ 2 / (2 * a * b) := by
        field_simp
        ring
      have : 0 ≤ (b * α u - a * β v) ^ 2 / (2 * a * b) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h2 (E.p0 u v)
    nlinarith
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ u, α u ^ 2 * ∑ v, p u v ≤ a ^ 2 * (K * t ^ 5) := by
    refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (E.row u) (sq_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hα hR
  have h4 : ∑ u, ∑ v, β v ^ 2 * p u v ≤ b ^ 2 * (K * t ^ 5) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ v, ∑ u, p u v ≤ K * t ^ 5 := fun v => by
      simp only [E.symm _ v]
      exact E.row v
    refine (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (this v) (sq_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hβ hR
  refine (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
    (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_eq ?_
  field_simp
  ring

end

/-! ### The group and a resolvent -/

variable (S : Matrix Λ Λ ℝ) (b : Root Λ) (s : ℝ)

/-- The properties of the walk and of the group used by the estimates. -/
structure Walk : Prop where
  nn : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  tot : ∑ w, ∑ w', rootMatrix S b w w' ≤ 2
  nonneg : ∀ w w', 0 ≤ rootMatrix S b w w'
  supp : ∀ w w', rootMatrix S b w w' ≠ 0 → supDist w.1 b.site.1 ≤ 1 ∧ supDist w'.1 b.site.1 ≤ 1

/-- A resolvent with the block bound and the bounds on the kernels `𝓘` and `S𝓘`. -/
structure Res (p : Λ → Λ → ℝ) (K : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  blk : ∀ u v, ‖block G u v‖ ≤ K * p u v
  ker : ∀ u, ∑ v, ‖traceSolve S s G u v‖ * p v b.site ^ 2 ≤ K * p u b.site ^ 2
  jker : ∀ u, ∑ v, ‖(cplx S * traceSolve S s G) u v‖ * p v b.site ^ 2 ≤ K * p u b.site ^ 2

/-- The diagonal coefficient `S ξ_ι` over the group. -/
@[expose] noncomputable def sxi (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Dir M b) : Λ → ℂ :=
  cplx S *ᵥ traceCoeff S s G (direction S ι.1)

/-- The contracted middle block `∑_v (S𝓘)_{uv} G_{wv} G_{vw'}`. -/
@[expose] noncomputable def mid (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u w w' : Λ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ v, (cplx S * traceSolve S s G) u v • (block G w v * block G v w')

lemma sxi_eq (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Dir M b) (u : Λ) :
    sxi S b s G ι u =
      -((cplx S * traceSolve S s G) *ᵥ siteTraces (G * direction S ι.1 * G)) u := by
  rw [sxi, traceCoeff, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Pi.neg_apply]

lemma sum_sxi_smul (W : Walk S b) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u w w' : Λ) :
    ∑ ι : Dir M b, sxi S b s G ι u • block (direction S ι.1) w w' =
      -(((rootMatrix S b w w' : ℂ) / M * (M : ℂ)⁻¹) • mid S s G u w w') := by
  simp only [sxi_eq]
  exact contraction S b W.nn W.symm _ G u w w'

/-- The Euclidean norm over the group of a coefficient. -/
@[expose] noncomputable def vn (f : Dir M b → ℂ) : ℝ := ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Dir M b))‖

variable {b}

lemma vn_nonneg (f : Dir M b → ℂ) : 0 ≤ vn b f := norm_nonneg _

lemma vn_sum_le {α : Type*} (A : Finset α) (c : α → ℂ) (F : α → Dir M b → ℂ) :
    vn b (fun ι => ∑ a ∈ A, c a * F a ι) ≤ ∑ a ∈ A, ‖c a‖ * vn b (F a) := by
  have e : (WithLp.toLp 2 (fun ι => ∑ a ∈ A, c a * F a ι) : EuclideanSpace ℂ (Dir M b)) =
      ∑ a ∈ A, c a • WithLp.toLp 2 (F a) := by
    refine PiLp.ext fun ι => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  unfold vn
  rw [e]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_smul _ _)

lemma vn_add_le (f g : Dir M b → ℂ) : vn b (fun ι => f ι + g ι) ≤ vn b f + vn b g :=
  norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Dir M b)) (WithLp.toLp 2 g)

lemma vn_neg (f : Dir M b → ℂ) : vn b (fun ι => -f ι) = vn b f :=
  norm_neg (WithLp.toLp 2 f : EuclideanSpace ℂ (Dir M b))

lemma vn_mul (c : ℂ) (f : Dir M b → ℂ) : vn b (fun ι => c * f ι) = ‖c‖ * vn b f :=
  norm_smul c (WithLp.toLp 2 f : EuclideanSpace ℂ (Dir M b))

lemma norm_sum_mul_le (f g : Dir M b → ℂ) : ‖∑ ι, f ι * g ι‖ ≤ vn b f * vn b g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, vn, EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable {S s} {p : Λ → Λ → ℝ} {K t τ : ℝ} {G G1 G2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
variable (E : Env p b.site K t τ) (W : Walk S b) (hM : 0 < M)
include E W hM

lemma vn_trace_le (R : Res S b s p K G) (v : Λ) :
    vn b (fun ι => siteTraces (G * direction S ι.1 * G) v) ≤ 2 * K ^ 4 * (M : ℝ)⁻¹ * p v b.site ^ 2 := by
  have hK := E.K0
  have e : (fun ι : Dir M b => siteTraces (G * direction S ι.1 * G) v) = fun ι => ∑ w, ∑ w',
      (block (direction S ι.1) w w' * ((M : ℂ)⁻¹ • (block G w' v * block G v w))).trace := by
    funext ι
    rw [siteTraces_eq_nt, block_mul_mul, nt_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nt_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, nt_def, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  rw [e]
  have h0 : 0 ≤ (M : ℝ)⁻¹ * K ^ 4 * p v b.site ^ 2 := by positivity
  refine (norm_toLp_trace_le S b W.nn W.symm W.tot hM _ _ h0 fun w w' h => ?_).trans_eq (by ring)
  obtain ⟨hw, hw'⟩ := W.supp w w' h
  have h1 : ‖block G w' v‖ ≤ K * (K * p v b.site) := (R.blk _ _).trans
    (mul_le_mul_of_nonneg_left ((E.near w' hw' v).trans_eq (by rw [E.symm])) hK)
  have h2 : ‖block G v w‖ ≤ K * (K * p v b.site) := (R.blk _ _).trans
    (mul_le_mul_of_nonneg_left (by rw [E.symm v w]; exact (E.near w hw v).trans_eq (by rw [E.symm])) hK)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg hK (mul_nonneg hK (E.p0 _ _))))) (by positivity)).trans_eq ?_
  ring

lemma vn_coeff_le (R : Res S b s p K G) (J : Matrix Λ Λ ℂ) (u : Λ)
    (hJ : ∑ v, ‖J u v‖ * p v b.site ^ 2 ≤ K * p u b.site ^ 2) :
    vn b (fun ι => (J *ᵥ siteTraces (G * direction S ι.1 * G)) u) ≤ 2 * K ^ 5 * (M : ℝ)⁻¹ * p u b.site ^ 2 := by
  have hK := E.K0
  refine (vn_sum_le Finset.univ (fun v => J u v) fun v ι => siteTraces (G * direction S ι.1 * G) v).trans ?_
  refine (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (vn_trace_le E W hM R v) (norm_nonneg _)).trans ?_
  have e : ∑ v, ‖J u v‖ * (2 * K ^ 4 * (M : ℝ)⁻¹ * p v b.site ^ 2) =
      2 * K ^ 4 * (M : ℝ)⁻¹ * ∑ v, ‖J u v‖ * p v b.site ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq (by ring)

lemma vn_xi_le (R : Res S b s p K G) (x : Λ) :
    vn b (fun ι => traceCoeff S s G (direction S ι.1) x) ≤ 2 * K ^ 5 * (M : ℝ)⁻¹ * p x b.site ^ 2 := by
  have e : (fun ι : Dir M b => traceCoeff S s G (direction S ι.1) x) =
      fun ι => -(traceSolve S s G *ᵥ siteTraces (G * direction S ι.1 * G)) x := rfl
  rw [e, vn_neg]
  exact vn_coeff_le E W hM R _ x (R.ker x)

lemma vn_sxi_le (R : Res S b s p K G) (u : Λ) :
    vn b (fun ι => sxi S b s G ι u) ≤ 2 * K ^ 5 * (M : ℝ)⁻¹ * p u b.site ^ 2 := by
  simp only [sxi_eq]
  rw [vn_neg]
  exact vn_coeff_le E W hM R _ u (R.jker u)

omit hM in
lemma norm_mid_le (R : Res S b s p K G) (u w w' : Λ) (h : rootMatrix S b w w' ≠ 0) :
    ‖mid S s G u w w'‖ ≤ K ^ 5 * p u b.site ^ 2 := by
  have hK := E.K0
  obtain ⟨hw, hw'⟩ := W.supp w w' h
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ v, ‖(cplx S * traceSolve S s G) u v • (block G w v * block G v w')‖ ≤
      K ^ 4 * (‖(cplx S * traceSolve S s G) u v‖ * p v b.site ^ 2) := by
    intro v
    have h1 : ‖block G w v‖ ≤ K * (K * p v b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left ((E.near w hw v).trans_eq (by rw [E.symm])) hK)
    have h2 : ‖block G v w'‖ ≤ K * (K * p v b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [E.symm v w']; exact (E.near w' hw' v).trans_eq (by rw [E.symm])) hK)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg hK (mul_nonneg hK (E.p0 _ _))))) (norm_nonneg _)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (R.jker u) (by positivity)).trans_eq (by ring)

/-! ### Step 2: the noise of the two-resolvent matrix -/

lemma noise_half (R : Res S b s p K G1) (hτs : 1 - s = τ)
    (x y : Λ) (B : Matrix (Fin M) (Fin M) ℂ) (hB : ‖B‖ ≤ K * p x y) :
    vn b (fun ι => nt (block (G1 * modDirection S s G1 (direction S ι.1) * G1) x y * B)) ≤
      4 * K ^ 9 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y := by
  have hK := E.K0
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  have hxy := E.p0 x y
  have hτ := E.hτ
  have ht := E.ht
  have hsplit : (fun ι : Dir M b => nt (block (G1 * modDirection S s G1 (direction S ι.1) * G1) x y * B)) =
      fun ι => nt (block (G1 * direction S ι.1 * G1) x y * B) +
        -((τ : ℂ) * ∑ u, nt (block G1 x u * block G1 u y * B) * sxi S b s G1 ι u) := by
    funext ι
    have e : G1 * modDirection S s G1 (direction S ι.1) * G1 =
        G1 * direction S ι.1 * G1 - (τ : ℂ) • (G1 * orbDiag (sxi S b s G1 ι) * G1) := by
      rw [modDirection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hτs]
      rfl
    rw [e, block_sub, block_smul, block_mul_orbDiag_mul, Matrix.sub_mul, nt_sub, Matrix.smul_mul, nt_smul,
      Finset.sum_mul, nt_sum, sub_eq_add_neg]
    congr 3
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_mul, nt_smul, mul_comm]
  rw [hsplit]
  refine (vn_add_le _ _).trans ?_
  rw [vn_neg, vn_mul, Complex.norm_real, Real.norm_of_nonneg E.hτ]
  have hV : vn b (fun ι => nt (block (G1 * direction S ι.1 * G1) x y * B)) ≤
      2 * K ^ 5 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y := by
    have e : (fun ι : Dir M b => nt (block (G1 * direction S ι.1 * G1) x y * B)) = fun ι => ∑ w, ∑ w',
        (block (direction S ι.1) w w' * ((M : ℂ)⁻¹ • (block G1 w' y * B * block G1 x w))).trace := by
      funext ι
      rw [block_mul_mul, Finset.sum_mul, nt_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, nt_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, nt_def]
      congr 1
      rw [Matrix.mul_assoc (block G1 x w * block (direction S ι.1) w w'), Matrix.mul_assoc (block G1 x w),
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    have h0 : 0 ≤ (M : ℝ)⁻¹ * K ^ 5 * p x b.site * p y b.site * p x y := by positivity
    refine (norm_toLp_trace_le S b W.nn W.symm W.tot hM _ _ h0 fun w w' h => ?_).trans_eq (by ring)
    obtain ⟨hw, hw'⟩ := W.supp w w' h
    have h1 : ‖block G1 w' y‖ ≤ K * (K * p y b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left ((E.near w' hw' y).trans_eq (by rw [E.symm])) hK)
    have h2 : ‖block G1 x w‖ ≤ K * (K * p x b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [E.symm x w]; exact (E.near w hw x).trans_eq (by rw [E.symm])) hK)
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul h1 hB (norm_nonneg _) (by positivity))) h2 (norm_nonneg _) (by positivity)))
      (by positivity)).trans_eq ?_
    ring
  have hD : vn b (fun ι => ∑ u, nt (block G1 x u * block G1 u y * B) * sxi S b s G1 ι u) ≤
      2 * K ^ 8 * (M : ℝ)⁻¹ * p x y * three p b.site x y := by
    refine (vn_sum_le _ _ _).trans ?_
    rw [three, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 : ‖nt (block G1 x u * block G1 u y * B)‖ ≤ K * p x u * (K * p u y) * (K * p x y) := by
      refine (norm_nt_le _).trans ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (R.blk _ _) (R.blk _ _) (norm_nonneg _) (mul_nonneg hK (E.p0 _ _)))) hB (norm_nonneg _) ?_))
      have := E.p0 x u; have := E.p0 u y; positivity
    have h2 := vn_sxi_le E W hM R u
    rw [E.symm u b.site] at h2
    have := E.p0 x u; have := E.p0 u y
    refine (mul_le_mul h1 h2 (vn_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hD' : τ * vn b (fun ι => ∑ u, nt (block G1 x u * block G1 u y * B) * sxi S b s G1 ι u) ≤
      2 * K ^ 9 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y := by
    refine (mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left (three_le_h2 E x y)
      (by positivity))) E.hτ).trans ?_
    have e : τ * (2 * K ^ 8 * (M : ℝ)⁻¹ * p x y * (K * t ^ 4 * p x b.site * p y b.site)) =
        (τ * t ^ 4) * (2 * K ^ 9 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) E.hτt
  have h59 : 2 * K ^ 5 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y ≤
      2 * K ^ 9 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y := by
    have := E.pow_le (show 5 ≤ 9 by norm_num)
    gcongr
  refine (add_le_add (hV.trans h59) hD').trans_eq ?_
  ring

lemma noise_le (R : Res S b s p K G1) (R2 : Res S b s p K G2) (hτs : 1 - s = τ) (x y : Λ) :
    vn b (fun ι => pairNoise S s G1 G2 ι.1 x y) ≤ 8 * K ^ 9 * (M : ℝ)⁻¹ * p x b.site * p y b.site * p x y := by
  have e : (fun ι : Dir M b => pairNoise S s G1 G2 ι.1 x y) = fun ι =>
      -nt (block (G1 * modDirection S s G1 (direction S ι.1) * G1) x y * block G2 y x) +
      -nt (block (G2 * modDirection S s G2 (direction S ι.1) * G2) y x * block G1 x y) := by
    funext ι
    rw [pairNoise, Matrix.add_apply, twoRes_eq_nt, twoRes_eq_nt, resolventNoise, resolventNoise, block_neg,
      block_neg, Matrix.neg_mul, Matrix.mul_neg, nt_neg, nt_neg, nt_mul_comm (block G1 x y)]
  rw [e]
  refine (vn_add_le _ _).trans ?_
  rw [vn_neg, vn_neg]
  have h1 := noise_half E W hM R hτs x y (block G2 y x) (by rw [E.symm x y]; exact R2.blk _ _)
  have h2 := noise_half E W hM R2 hτs y x (block G1 x y) (by rw [E.symm y x]; exact R.blk _ _)
  rw [E.symm y x] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

end QD.M6Group
