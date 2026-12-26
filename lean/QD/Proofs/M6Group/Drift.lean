module

public import QD.Proofs.M6Group.Estimates

/-!
# Lemma 10.5, Steps 3 and 4: the drifts
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Group

open QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {b : Root Λ} {S : Matrix Λ Λ ℝ} {s : ℝ} {p : Λ → Λ → ℝ} {K t τ : ℝ}
  {G G1 G2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

variable (E : Env p b.site K t τ) (W : Walk S b) (hM : 0 < M)
include E W hM

omit E in
/-- A block sum over the group in which the contraction has been performed. -/
lemma norm_contracted_le {α : Type*} [Fintype α] (L R : α → Λ → Λ → Matrix (Fin M) (Fin M) ℂ) (u : α → Λ)
    (F : α → ℝ) (hF : ∀ a, 0 ≤ F a)
    (h : ∀ a w w', rootMatrix S b w w' ≠ 0 → ‖L a w w'‖ * ‖mid S s G (u a) w w'‖ * ‖R a w w'‖ ≤ F a) :
    ‖∑ a, ∑ w, ∑ w', L a w w' * (∑ ι : Dir M b, sxi S b s G ι (u a) • block (direction S ι.1) w w') * R a w w'‖ ≤
      2 * (M : ℝ)⁻¹ ^ 2 * ∑ a, F a := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 : ∀ w w', ‖L a w w' * (∑ ι : Dir M b, sxi S b s G ι (u a) • block (direction S ι.1) w w') * R a w w'‖ ≤
      rootMatrix S b w w' * ((M : ℝ)⁻¹ ^ 2 * F a) := by
    intro w w'
    rw [sum_sxi_smul S b s W, Matrix.mul_neg, Matrix.neg_mul, norm_neg, Matrix.mul_smul, Matrix.smul_mul,
      norm_smul, norm_mul, norm_div, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (W.nonneg _ _)]
    by_cases h0 : rootMatrix S b w w' = 0
    · simp [h0]
    have h2 : ‖L a w w' * mid S s G (u a) w w' * R a w w'‖ ≤ F a :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (h a w w' h0)
    refine (mul_le_mul_of_nonneg_left h2 ?_).trans_eq (by ring)
    exact mul_nonneg (div_nonneg (W.nonneg _ _) (Nat.cast_nonneg M)) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => h1 w w')).trans ?_
  simp only [← Finset.sum_mul]
  have := hF a
  exact (mul_le_mul_of_nonneg_right W.tot (by positivity)).trans_eq (by ring)

/-- The term with the unmodified direction on the left. -/
lemma norm_T1_le (R : Res S b s p K G) (x y : Λ) :
    ‖∑ ι : Dir M b, block (G * direction S ι.1 * G * orbDiag (sxi S b s G ι) * G) x y‖ ≤
      2 * K ^ 11 * t ^ 3 * (M : ℝ)⁻¹ ^ 2 * p x b.site * p y b.site := by
  have hK := E.K0
  have ht := E.ht
  have e : ∑ ι : Dir M b, block (G * direction S ι.1 * G * orbDiag (sxi S b s G ι) * G) x y =
      ∑ u, ∑ w, ∑ w', block G x w * (∑ ι : Dir M b, sxi S b s G ι u • block (direction S ι.1) w w') *
        (block G w' u * block G u y) := by
    simp only [block_mul_orbDiag_mul (G * _ * G), block_mul_mul, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e]
  refine (norm_contracted_le W hM _ _ (fun u => u)
    (fun u => K ^ 10 * p x b.site * (p b.site u ^ 3 * p u y)) (fun u => ?_) fun u w w' h => ?_).trans ?_
  · have := E.p0 x b.site; have := E.p0 b.site u; have := E.p0 u y; positivity
  · obtain ⟨hw, hw'⟩ := W.supp w w' h
    have h1 : ‖block G x w‖ ≤ K * (K * p x b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [E.symm x w]; exact (E.near w hw x).trans_eq (by rw [E.symm])) hK)
    have h2 : ‖block G w' u * block G u y‖ ≤ K * (K * p b.site u) * (K * p u y) :=
      (norm_mul_le _ _).trans (mul_le_mul ((R.blk _ _).trans
        (mul_le_mul_of_nonneg_left (E.near w' hw' u) hK)) (R.blk _ _) (norm_nonneg _)
        (mul_nonneg hK (mul_nonneg hK (E.p0 _ _))))
    have h3 := norm_mid_le E W R u w w' h
    rw [E.symm u b.site] at h3
    have := E.p0 x b.site; have := E.p0 b.site u; have := E.p0 u y
    refine (mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · rw [← Finset.mul_sum]
    have h1 := E.f32 b.site y
    rw [E.symm b.site y] at h1
    have := E.p0 x b.site
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)).trans_eq ?_
    ring

/-- The term with the unmodified direction on the right. -/
lemma norm_T2_le (R : Res S b s p K G) (x y : Λ) :
    ‖∑ ι : Dir M b, block (G * orbDiag (sxi S b s G ι) * (G * direction S ι.1 * G)) x y‖ ≤
      2 * K ^ 11 * t ^ 3 * (M : ℝ)⁻¹ ^ 2 * p x b.site * p y b.site := by
  have hK := E.K0
  have ht := E.ht
  have e : ∑ ι : Dir M b, block (G * orbDiag (sxi S b s G ι) * (G * direction S ι.1 * G)) x y =
      ∑ u, ∑ w, ∑ w', (block G x u * block G u w) *
        (∑ ι : Dir M b, sxi S b s G ι u • block (direction S ι.1) w w') * block G w' y := by
    simp only [block_mul_orbDiag_mul]
    simp only [block_mul_mul, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e]
  refine (norm_contracted_le W hM _ _ (fun u => u)
    (fun u => K ^ 10 * p y b.site * (p b.site u ^ 3 * p u x)) (fun u => ?_) fun u w w' h => ?_).trans ?_
  · have := E.p0 y b.site; have := E.p0 b.site u; have := E.p0 u x; positivity
  · obtain ⟨hw, hw'⟩ := W.supp w w' h
    have h1 : ‖block G w' y‖ ≤ K * (K * p y b.site) := (R.blk _ _).trans
      (mul_le_mul_of_nonneg_left ((E.near w' hw' y).trans_eq (by rw [E.symm])) hK)
    have h2 : ‖block G x u * block G u w‖ ≤ (K * p u x) * (K * (K * p b.site u)) :=
      (norm_mul_le _ _).trans (mul_le_mul ((R.blk _ _).trans_eq (by rw [E.symm]))
        ((R.blk _ _).trans (mul_le_mul_of_nonneg_left (by rw [E.symm u w]; exact E.near w hw u) hK))
        (norm_nonneg _) (mul_nonneg hK (E.p0 _ _)))
    have h3 := norm_mid_le E W R u w w' h
    rw [E.symm u b.site] at h3
    have := E.p0 y b.site; have := E.p0 b.site u; have := E.p0 u x
    refine (mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) h1 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · rw [← Finset.mul_sum]
    have h1 := E.f32 b.site x
    rw [E.symm b.site x] at h1
    have := E.p0 y b.site
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)).trans_eq ?_
    ring

/-- The term with two diagonal factors. -/
lemma norm_T3_le (R : Res S b s p K G) (x y : Λ) :
    ‖∑ ι : Dir M b, block (G * orbDiag (sxi S b s G ι) * G * orbDiag (sxi S b s G ι) * G) x y‖ ≤
      4 * K ^ 16 * t ^ 7 * (M : ℝ)⁻¹ ^ 2 * p x b.site * p y b.site := by
  have hK := E.K0
  have ht := E.ht
  have e : ∑ ι : Dir M b, block (G * orbDiag (sxi S b s G ι) * G * orbDiag (sxi S b s G ι) * G) x y =
      ∑ v, ∑ u, (∑ ι : Dir M b, sxi S b s G ι u * sxi S b s G ι v) •
        (block G x u * block G u v * block G v y) := by
    have e1 : ∀ ι : Dir M b, block (G * orbDiag (sxi S b s G ι) * G * orbDiag (sxi S b s G ι) * G) x y =
        ∑ v, ∑ u, (sxi S b s G ι u * sxi S b s G ι v) • (block G x u * block G u v * block G v y) := by
      intro ι
      rw [block_mul_orbDiag_mul (G * orbDiag (sxi S b s G ι) * G)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [block_mul_orbDiag_mul, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul, smul_smul, mul_comm]
    simp only [e1, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  set c : ℝ := 4 * K ^ 13 * (M : ℝ)⁻¹ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set α : Λ → ℝ := fun u => p b.site u ^ 2 * p x u with hα
  set β : Λ → ℝ := fun v => p b.site v ^ 2 * p v y with hβ
  have h1 : ∀ v u, ‖(∑ ι : Dir M b, sxi S b s G ι u * sxi S b s G ι v) •
      (block G x u * block G u v * block G v y)‖ ≤ c * (α u * p u v * β v) := by
    intro v u
    have h1 : ‖∑ ι : Dir M b, sxi S b s G ι u * sxi S b s G ι v‖ ≤
        (2 * K ^ 5 * (M : ℝ)⁻¹ * p b.site u ^ 2) * (2 * K ^ 5 * (M : ℝ)⁻¹ * p b.site v ^ 2) := by
      refine (norm_sum_mul_le _ _).trans (mul_le_mul ?_ ?_ (vn_nonneg _) (by positivity))
      · exact (vn_sxi_le E W hM R u).trans_eq (by rw [E.symm])
      · exact (vn_sxi_le E W hM R v).trans_eq (by rw [E.symm])
    have h2 : ‖block G x u * block G u v * block G v y‖ ≤ K * p x u * (K * p u v) * (K * p v y) := by
      have := E.p0 x u; have := E.p0 u v
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (R.blk _ _) (R.blk _ _)
        (norm_nonneg _) (by positivity))) (R.blk _ _) (norm_nonneg _) (by positivity))
    rw [norm_smul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [hc, hα, hβ]
    ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => h1 v u)).trans ?_
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsq : ∀ z : Λ, ∑ u, (p b.site u ^ 2 * p z u) ^ 2 ≤ (K * t * p z b.site) ^ 2 := by
    intro z
    have h := E.f2f b.site z
    rw [E.symm b.site z] at h
    have e1 : ∑ u, (p b.site u ^ 2 * p z u) ^ 2 = ∑ u, (p b.site u ^ 2) ^ 2 * p u z ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [E.symm z u]; ring
    rw [e1]
    refine h.trans ?_
    have h2 : K ≤ K ^ 2 := by simpa using E.pow_le (show 1 ≤ 2 by norm_num)
    have := E.p0 z b.site
    rw [mul_pow, mul_pow]
    gcongr
  have hpos : ∀ z : Λ, 0 < K * t * p z b.site := fun z =>
    mul_pos (mul_pos (zero_lt_one.trans_le E.hK) ht) (E.pos _ _)
  have h2 := bilinear_le E α β (K * t * p x b.site) (K * t * p y b.site) (hpos x) (hpos y) (hsq x)
    (by simpa only [hβ, E.symm _ y] using hsq y)
  refine (mul_le_mul_of_nonneg_left h2 hc0).trans_eq ?_
  simp only [hc]
  ring

/-- `𝒲⁰`, the part of the drift with at least one trace coefficient. -/
lemma norm_W0_le (R : Res S b s p K G) (hτs : 1 - s = τ) (x y : Λ) :
    ‖block (G * upsilonZero S s G b * G) x y‖ ≤
      8 * K ^ 16 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site := by
  have hK := E.K0
  have ht := E.ht
  have hτ := E.hτ
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  have e : G * upsilonZero S s G b * G = ∑ ι : Dir M b,
      (-(τ : ℂ) • (G * direction S ι.1 * G * orbDiag (sxi S b s G ι) * G) +
        -(τ : ℂ) • (G * orbDiag (sxi S b s G ι) * (G * direction S ι.1 * G)) +
        (τ : ℂ) ^ 2 • (G * orbDiag (sxi S b s G ι) * G * orbDiag (sxi S b s G ι) * G)) := by
    have h0 : upsilonZero S s G b = ∑ ι : Dir M b,
        (modDirection S s G (direction S ι.1) * G * modDirection S s G (direction S ι.1) -
          direction S ι.1 * G * direction S ι.1) :=
      Finset.sum_subtype _ (fun ι => by simp) fun ι =>
        modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) -
          direction S ι * G * direction S ι
    rw [h0, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ => ?_
    have h1 : modDirection S s G (direction S ι.1) = direction S ι.1 - (τ : ℂ) • orbDiag (sxi S b s G ι) := by
      rw [modDirection, hτs]
      rfl
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub,
      smul_smul, neg_smul, sq]
    abel
  rw [e, block_sum]
  simp only [block_add, block_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have n1 : ‖-(τ : ℂ)‖ = τ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ]
  have n2 : ‖(τ : ℂ) ^ 2‖ = τ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, n1, n2]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (norm_T1_le E W hM R x y) hτ)
    (mul_le_mul_of_nonneg_left (norm_T2_le E W hM R x y) hτ))
    (mul_le_mul_of_nonneg_left (norm_T3_le E W hM R x y) (sq_nonneg τ))).trans ?_
  set c : ℝ := (M : ℝ)⁻¹ ^ 2 * p x b.site * p y b.site with hc
  have hc0 : 0 ≤ c := by positivity
  have h3 : τ * t ^ 3 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]
    exact le_of_eq_of_le (by ring) E.hτt
  have h7 : τ ^ 2 * t ^ 7 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]
    refine le_of_eq_of_le (show τ ^ 2 * t ^ 7 * t = (τ * t ^ 4) ^ 2 by ring) ?_
    exact pow_le_one₀ (by positivity) E.hτt
  have hK16 := E.pow_le (show 11 ≤ 16 by norm_num)
  have a : 4 * K ^ 11 * (τ * t ^ 3) * c ≤ 4 * K ^ 16 * t⁻¹ * c := by gcongr
  have d : 4 * K ^ 16 * (τ ^ 2 * t ^ 7) * c ≤ 4 * K ^ 16 * t⁻¹ * c := by gcongr
  calc _ = 4 * K ^ 11 * (τ * t ^ 3) * c + 4 * K ^ 16 * (τ ^ 2 * t ^ 7) * c := by rw [hc]; ring
    _ ≤ 4 * K ^ 16 * t⁻¹ * c + 4 * K ^ 16 * t⁻¹ * c := add_le_add a d
    _ = _ := by rw [hc]; ring

/-- The drift of the trace field. -/
lemma norm_btr_le (R : Res S b s p K G) (hτs : 1 - s = τ) (J : Matrix Λ Λ ℂ) (u : Λ)
    (hJ : ∑ v, ‖J u v‖ * p v b.site ^ 2 ≤ K * p u b.site ^ 2) :
    ‖(J *ᵥ siteTraces (G * upsilonZero S s G b * G)) u‖ ≤
      8 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p u b.site ^ 2 := by
  have hK := E.K0
  have ht := E.ht
  set c : ℝ := 8 * K ^ 16 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ v, ‖J u v * siteTraces (G * upsilonZero S s G b * G) v‖ ≤ c * (‖J u v‖ * p v b.site ^ 2) := by
    intro v
    rw [norm_mul, siteTraces_eq_nt]
    refine (mul_le_mul_of_nonneg_left ((norm_nt_le _).trans (norm_W0_le E W hM R hτs v v))
      (norm_nonneg _)).trans_eq ?_
    rw [hc]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ => h1 v).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hJ hc0).trans_eq ?_
  rw [hc]
  ring

lemma norm_rootTraceDrift_le (R : Res S b s p K G) (hτs : 1 - s = τ) (x : Λ) :
    ‖rootTraceDrift S s G b x‖ ≤ 8 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site ^ 2 :=
  norm_btr_le E W hM R hτs _ x (R.ker x)

/-- The drift of the resolvent from one group. -/
lemma norm_rootDrift_le (R : Res S b s p K G) (hτs : 1 - s = τ) (x y : Λ) :
    ‖block (rootDrift S s G b) x y‖ ≤ 16 * K ^ 20 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site := by
  have hK := E.K0
  have ht := E.ht
  have hτ := E.hτ
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  set d : Λ → ℂ := cplx S *ᵥ rootTraceDrift S s G b with hd
  set c : ℝ := 8 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hdb : ∀ u, ‖d u‖ ≤ c * p b.site u ^ 2 := by
    intro u
    have e : d u = ((cplx S * traceSolve S s G) *ᵥ siteTraces (G * upsilonZero S s G b * G)) u := by
      rw [hd, rootTraceDrift, Matrix.mulVec_mulVec]
    rw [e, E.symm b.site]
    exact norm_btr_le E W hM R hτs _ u (R.jker u)
  have e : rootDrift S s G b = G * upsilonZero S s G b * G + (τ : ℂ) • (G * orbDiag d * G) := by
    rw [rootDrift, upsilon, hτs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, block_add, block_smul, block_mul_orbDiag_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  have h1 : ‖∑ u, d u • (block G x u * block G u y)‖ ≤ c * K ^ 2 * three p b.site x y := by
    rw [three, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    have := E.p0 x u; have := E.p0 b.site u
    rw [norm_smul]
    refine (mul_le_mul (hdb u) ((norm_mul_le _ _).trans (mul_le_mul (R.blk x u) (R.blk u y) (norm_nonneg _)
      (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h2 : τ * (c * K ^ 2 * three p b.site x y) ≤ c * K ^ 3 * p x b.site * p y b.site := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (three_le_h2 E x y) (by positivity)) hτ).trans ?_
    have e1 : τ * (c * K ^ 2 * (K * t ^ 4 * p x b.site * p y b.site)) =
        (τ * t ^ 4) * (c * K ^ 3 * p x b.site * p y b.site) := by ring
    rw [e1]
    exact mul_le_of_le_one_left (by positivity) E.hτt
  refine (add_le_add (norm_W0_le E W hM R hτs x y)
    ((mul_le_mul_of_nonneg_left h1 hτ).trans h2)).trans ?_
  have e2 : c * K ^ 3 * p x b.site * p y b.site =
      8 * K ^ 20 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site := by rw [hc]; ring
  have h16 : 8 * K ^ 16 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site ≤
      8 * K ^ 20 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site := by
    have := E.pow_le (show 16 ≤ 20 by norm_num)
    gcongr
  rw [e2]
  exact (add_le_add h16 le_rfl).trans_eq (by ring)

/-! ### Step 4: the drift of the two-resolvent matrix -/

/-- The quadratic variation with one diagonal factor. -/
lemma norm_one_le (R : Res S b s p K G1) (R2 : Res S b s p K G2) (x y : Λ) :
    τ * ‖∑ ι : Dir M b, nt (block (G1 * direction S ι.1 * G1) x y *
        block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x)‖ ≤
      2 * K ^ 13 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site * p x y := by
  have hK := E.K0
  have ht := E.ht
  have hτ := E.hτ
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  have hxy := E.p0 x y
  set Km : Λ → Λ → Λ → Matrix (Fin M) (Fin M) ℂ := fun u w w' =>
    block G1 w' y * block G2 y u * block G2 u x * block G1 x w with hKm
  have e : ∑ ι : Dir M b, nt (block (G1 * direction S ι.1 * G1) x y *
        block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) =
      ∑ u, ∑ w, ∑ w', nt ((∑ ι : Dir M b, sxi S b s G2 ι u • block (direction S ι.1) w w') * Km u w w') := by
    have e1 : ∀ ι : Dir M b, nt (block (G1 * direction S ι.1 * G1) x y *
          block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) =
        ∑ u, ∑ w, ∑ w', nt ((sxi S b s G2 ι u • block (direction S ι.1) w w') * Km u w w') := by
      intro ι
      rw [block_mul_orbDiag_mul, block_mul_mul, Finset.mul_sum, nt_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, nt_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, nt_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, nt_smul, nt_smul]
      congr 1
      rw [Matrix.mul_assoc (block G1 x w * block (direction S ι.1) w w'), Matrix.mul_assoc (block G1 x w),
        nt_mul_comm]
      simp only [hKm, Matrix.mul_assoc]
    simp only [e1, Finset.sum_mul, nt_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  set c : ℝ := (M : ℝ)⁻¹ ^ 2 * K ^ 11 * p x b.site * p y b.site with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ u w w', ‖nt ((∑ ι : Dir M b, sxi S b s G2 ι u • block (direction S ι.1) w w') * Km u w w')‖ ≤
      rootMatrix S b w w' * (c * (p b.site u ^ 2 * p x u * p u y)) := by
    intro u w w'
    rw [sum_sxi_smul S b s W, Matrix.neg_mul, nt_neg, norm_neg, Matrix.smul_mul, nt_smul, norm_mul, norm_mul,
      norm_div, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (W.nonneg _ _)]
    by_cases h0 : rootMatrix S b w w' = 0
    · simp [h0]
    obtain ⟨hw, hw'⟩ := W.supp w w' h0
    have h2 : ‖Km u w w'‖ ≤ K * (K * p y b.site) * (K * p u y) * (K * p x u) * (K * (K * p x b.site)) := by
      have k1 : ‖block G1 w' y‖ ≤ K * (K * p y b.site) := (R.blk _ _).trans
        (mul_le_mul_of_nonneg_left ((E.near w' hw' y).trans_eq (by rw [E.symm])) hK)
      have k2 : ‖block G2 y u‖ ≤ K * p u y := (R2.blk _ _).trans_eq (by rw [E.symm])
      have k3 : ‖block G2 u x‖ ≤ K * p x u := (R2.blk _ _).trans_eq (by rw [E.symm])
      have k4 : ‖block G1 x w‖ ≤ K * (K * p x b.site) := (R.blk _ _).trans
        (mul_le_mul_of_nonneg_left (by rw [E.symm x w]; exact (E.near w hw x).trans_eq (by rw [E.symm])) hK)
      have := E.p0 u y; have := E.p0 x u
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul k1 k2 (norm_nonneg _) (by positivity))) k3 (norm_nonneg _) (by positivity))) k4
        (norm_nonneg _) (by positivity))
    have h3 := norm_mid_le E W R2 u w w' h0
    rw [E.symm u b.site] at h3
    have h4 : ‖nt (mid S s G2 u w w' * Km u w w')‖ ≤ (K ^ 5 * p b.site u ^ 2) *
        (K * (K * p y b.site) * (K * p u y) * (K * p x u) * (K * (K * p x b.site))) :=
      (norm_nt_le _).trans ((norm_mul_le _ _).trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity)))
    refine (mul_le_mul_of_nonneg_left h4 ?_).trans_eq ?_
    · exact mul_nonneg (div_nonneg (W.nonneg _ _) (Nat.cast_nonneg M)) (by positivity)
    · rw [hc]
      ring
  have h2 : ‖∑ u, ∑ w, ∑ w', nt ((∑ ι : Dir M b, sxi S b s G2 ι u • block (direction S ι.1) w w') *
      Km u w w')‖ ≤ 2 * c * three p b.site x y := by
    rw [three, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun w' _ => h1 u w w')).trans ?_)
    simp only [← Finset.sum_mul]
    have := E.p0 x u; have := E.p0 u y
    exact (mul_le_mul_of_nonneg_right W.tot (by positivity)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (three_le_h32 E x y)
    (by positivity))) hτ).trans ?_
  have h3 : τ * t ^ 3 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]
    exact le_of_eq_of_le (by ring) E.hτt
  have e3 : τ * (2 * c * (K ^ 2 * t ^ 3 * p x y)) =
      2 * K ^ 13 * (M : ℝ)⁻¹ ^ 2 * (τ * t ^ 3) * p x b.site * p y b.site * p x y := by rw [hc]; ring
  rw [e3]
  gcongr

/-- The quadratic variation with two diagonal factors. -/
lemma norm_two_le (R : Res S b s p K G1) (R2 : Res S b s p K G2) (x y : Λ) :
    τ ^ 2 * ‖∑ ι : Dir M b, nt (block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y *
        block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x)‖ ≤
      4 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site * p x y := by
  have hK := E.K0
  have ht := E.ht
  have hτ := E.hτ
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  have hxy := E.p0 x y
  set T : Λ → Λ → Matrix (Fin M) (Fin M) ℂ := fun u v =>
    (block G1 x u * block G1 u y) * (block G2 y v * block G2 v x) with hT
  have e : ∑ ι : Dir M b, nt (block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y *
        block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) =
      ∑ v, ∑ u, (∑ ι : Dir M b, sxi S b s G1 ι u * sxi S b s G2 ι v) * nt (T u v) := by
    have e1 : ∀ ι : Dir M b, nt (block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y *
          block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) =
        ∑ v, ∑ u, (sxi S b s G1 ι u * sxi S b s G2 ι v) * nt (T u v) := by
      intro ι
      rw [block_mul_orbDiag_mul, block_mul_orbDiag_mul, Finset.mul_sum, nt_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul, nt_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, nt_smul, nt_smul, ← mul_assoc]
    simp only [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  set c : ℝ := 4 * K ^ 14 * (M : ℝ)⁻¹ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ v u, ‖(∑ ι : Dir M b, sxi S b s G1 ι u * sxi S b s G2 ι v) * nt (T u v)‖ ≤
      c * ((p b.site u ^ 2 * p x u * p u y) * (p b.site v ^ 2 * p y v * p v x)) := by
    intro v u
    have h1 : ‖∑ ι : Dir M b, sxi S b s G1 ι u * sxi S b s G2 ι v‖ ≤
        (2 * K ^ 5 * (M : ℝ)⁻¹ * p b.site u ^ 2) * (2 * K ^ 5 * (M : ℝ)⁻¹ * p b.site v ^ 2) := by
      refine (norm_sum_mul_le _ _).trans (mul_le_mul ?_ ?_ (vn_nonneg _) (by positivity))
      · exact (vn_sxi_le E W hM R u).trans_eq (by rw [E.symm])
      · exact (vn_sxi_le E W hM R2 v).trans_eq (by rw [E.symm])
    have h2 : ‖nt (T u v)‖ ≤ (K * p x u * (K * p u y)) * (K * p y v * (K * p v x)) := by
      have := E.p0 x u; have := E.p0 u y; have := E.p0 y v; have := E.p0 v x
      exact (norm_nt_le _).trans ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (R.blk _ _) (R.blk _ _) (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul (R2.blk _ _) (R2.blk _ _) (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity)))
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hc]
    ring
  have h2 : ‖∑ v, ∑ u, (∑ ι : Dir M b, sxi S b s G1 ι u * sxi S b s G2 ι v) * nt (T u v)‖ ≤
      c * (three p b.site x y * three p b.site y x) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun u _ => h1 v u)).trans_eq ?_)
    rw [three, three, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [three_symm E y x] at h2
  have h3 : three p b.site x y * three p b.site x y ≤
      (K * t ^ 4 * p x b.site * p y b.site) * (K ^ 2 * t ^ 3 * p x y) :=
    mul_le_mul (three_le_h2 E x y) (three_le_h32 E x y) (three_nonneg E x y) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hc0)) (sq_nonneg τ)).trans ?_
  have h7 : τ ^ 2 * t ^ 7 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]
    refine le_of_eq_of_le (show τ ^ 2 * t ^ 7 * t = (τ * t ^ 4) ^ 2 by ring) ?_
    exact pow_le_one₀ (by positivity) E.hτt
  have e3 : τ ^ 2 * (c * ((K * t ^ 4 * p x b.site * p y b.site) * (K ^ 2 * t ^ 3 * p x y))) =
      4 * K ^ 17 * (M : ℝ)⁻¹ ^ 2 * (τ ^ 2 * t ^ 7) * p x b.site * p y b.site * p x y := by rw [hc]; ring
  rw [e3]
  gcongr

lemma norm_pairRootDrift_le (R : Res S b s p K G1) (R2 : Res S b s p K G2) (hτs : 1 - s = τ) (x y : Λ) :
    ‖pairRootDrift S s G1 G2 b x y‖ ≤ 40 * K ^ 21 * (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site * p x y := by
  have hK := E.K0
  have ht := E.ht
  have hτ := E.hτ
  have hx := E.p0 x b.site
  have hy := E.p0 y b.site
  have hxy := E.p0 x y
  set Z : ℝ := (M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site * p x y with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set X1 := ∑ ι : Dir M b, nt (block (G1 * direction S ι.1 * G1) x y *
    block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) with hX1
  set X2 := ∑ ι : Dir M b, nt (block (G2 * direction S ι.1 * G2) y x *
    block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y) with hX2
  set X3 := ∑ ι : Dir M b, nt (block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y *
    block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) with hX3
  have hmod : ∀ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Dir M b),
      G * modDirection S s G (direction S ι.1) * G =
        G * direction S ι.1 * G - (τ : ℂ) • (G * orbDiag (sxi S b s G ι) * G) := by
    intro G ι
    rw [modDirection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hτs]
    rfl
  have e : pairRootDrift S s G1 G2 b x y =
      nt (block (rootDrift S s G1 b) x y * block G2 y x) + nt (block (rootDrift S s G2 b) y x * block G1 x y) +
        (-(τ : ℂ) * X1 + -(τ : ℂ) * X2 + (τ : ℂ) ^ 2 * X3) := by
    have h0 : (∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
          (twoRes (G1 * modDirection S s G1 (direction S ι) * G1) (G2 * modDirection S s G2 (direction S ι) * G2) -
            twoRes (G1 * direction S ι * G1) (G2 * direction S ι * G2))) =
        ∑ ι : Dir M b,
          (twoRes (G1 * modDirection S s G1 (direction S ι.1) * G1)
              (G2 * modDirection S s G2 (direction S ι.1) * G2) -
            twoRes (G1 * direction S ι.1 * G1) (G2 * direction S ι.1 * G2)) :=
      Finset.sum_subtype _ (fun ι => by simp) _
    have h1 : ∀ ι : Dir M b,
        (twoRes (G1 * modDirection S s G1 (direction S ι.1) * G1)
              (G2 * modDirection S s G2 (direction S ι.1) * G2) -
            twoRes (G1 * direction S ι.1 * G1) (G2 * direction S ι.1 * G2)) x y =
          -(τ : ℂ) * nt (block (G1 * direction S ι.1 * G1) x y * block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) +
          -(τ : ℂ) * nt (block (G2 * direction S ι.1 * G2) y x * block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y) +
          (τ : ℂ) ^ 2 * nt (block (G1 * orbDiag (sxi S b s G1 ι) * G1) x y *
            block (G2 * orbDiag (sxi S b s G2 ι) * G2) y x) := by
      intro ι
      rw [Matrix.sub_apply, twoRes_eq_nt, twoRes_eq_nt, hmod G1, hmod G2,
        nt_mul_comm (block (G2 * direction S ι.1 * G2) y x)]
      simp only [block_sub, block_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        nt_sub, nt_smul]
      ring
    rw [pairRootDrift, h0, Matrix.add_apply, Matrix.add_apply, twoRes_eq_nt, twoRes_eq_nt,
      nt_mul_comm (block G1 x y), Matrix.sum_apply]
    congr 1
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hX1, hX2, hX3]
  have hW : ∀ (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Res S b s p K G → Res S b s p K G' → ∀ x y : Λ,
      ‖nt (block (rootDrift S s G b) x y * block G' y x)‖ ≤
        16 * K ^ 21 * ((M : ℝ)⁻¹ ^ 2 * t⁻¹ * p x b.site * p y b.site * p x y) := by
    intro G G' R R' x y
    have h2 : ‖block G' y x‖ ≤ K * p x y := (R'.blk _ _).trans_eq (by rw [E.symm])
    have := E.p0 x b.site; have := E.p0 y b.site
    refine (norm_nt_le _).trans ((norm_mul_le _ _).trans ((mul_le_mul (norm_rootDrift_le E W hM R hτs x y) h2
      (norm_nonneg _) (by positivity)).trans_eq ?_))
    ring
  have n1 : ‖-(τ : ℂ)‖ = τ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ]
  have n2 : ‖(τ : ℂ) ^ 2‖ = τ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ]
  have a1 : ‖nt (block (rootDrift S s G1 b) x y * block G2 y x)‖ ≤ 16 * K ^ 21 * Z := hW G1 G2 R R2 x y
  have a2 : ‖nt (block (rootDrift S s G2 b) y x * block G1 x y)‖ ≤ 16 * K ^ 21 * Z := by
    refine (hW G2 G1 R2 R y x).trans_eq ?_
    rw [hZ, E.symm y x]
    ring
  have h13 := E.pow_le (show 13 ≤ 21 by norm_num)
  have h17 := E.pow_le (show 17 ≤ 21 by norm_num)
  have a3 : τ * ‖X1‖ ≤ 2 * K ^ 21 * Z := by
    refine (norm_one_le E W hM R R2 x y).trans (le_of_eq_of_le
      (show _ = 2 * K ^ 13 * Z by rw [hZ]; ring) ?_)
    gcongr
  have a4 : τ * ‖X2‖ ≤ 2 * K ^ 21 * Z := by
    refine (norm_one_le E W hM R2 R y x).trans (le_of_eq_of_le
      (show _ = 2 * K ^ 13 * Z by rw [hZ, E.symm y x]; ring) ?_)
    gcongr
  have a5 : τ ^ 2 * ‖X3‖ ≤ 4 * K ^ 21 * Z := by
    refine (norm_two_le E W hM R R2 x y).trans (le_of_eq_of_le
      (show _ = 4 * K ^ 17 * Z by rw [hZ]; ring) ?_)
    gcongr
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, n1, n2]
  refine (add_le_add (add_le_add a1 a2) (add_le_add (add_le_add a3 a4) a5)).trans_eq ?_
  rw [hZ]
  ring

end QD.M6Group
