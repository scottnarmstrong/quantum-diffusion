module

public import QD.Proofs.M3Drift.Norms
public import QD.Proofs.M3Drift.Disp
public import QD.Defs.M3.Drift
public import QD.Lib.Direction
public import QD.Lib.Cplx

/-!
# The drift over a set of roots: the mixed products, the term with two diagonal factors, the trace and the product rule
(proof of Lemma 7.5)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M3Drift

open QD.Lib.NormSq

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The walk -/

/-- Sites joined by a nonzero entry of the walk matrix differ by at most one in each coordinate. -/
lemma walk_near (c : Cond) (x z : Λ) (h : walkMatrix c Λ x z ≠ 0) (i : Fin 3) : |x.1 i - z.1 i| ≤ 1 := by
  rcases eq_or_ne x z with rfl | hne
  · simp
  unfold walkMatrix at h
  rw [ite_eq_right hne] at h
  unfold Cond.bond at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hv : ∀ v : Fin 3 → ℤ, (v = coordVec j) → |v i| ≤ 1 := by
    intro v hv
    rw [hv, coordVec, Pi.single_apply]
    split_ifs <;> simp
  by_cases h1 : z.1 = x.1 + coordVec j
  · rw [abs_sub_comm]
    have := hv (z.1 - x.1) (by rw [h1]; abel)
    simpa using this
  by_cases h2 : x.1 = z.1 + coordVec j
  · have := hv (x.1 - z.1) (by rw [h2]; abel)
    simpa using this
  exact absurd (by rw [ite_eq_right h1, ite_eq_right h2, add_zero]) hj

lemma abs_displacement_le (j : Fin 3 → ℕ) (d : Fin 3 → ℤ) (h : ∀ i, |d i| ≤ 1) :
    ‖(displacementMonomial j d : ℂ)‖ ≤ 1 := by
  have h1 : |displacementMonomial j d| ≤ 1 := by
    rw [displacementMonomial, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (h i)
  rw [Complex.norm_intCast]
  exact_mod_cast h1

/-- The part of the walk on the roots of `𝒮`. -/
noncomputable def rootWeight (S : Matrix Λ Λ ℝ) (𝒮 : Finset (Root Λ)) (x z : Λ) : ℝ :=
  ∑ b ∈ 𝒮, rootMatrix S b x z

/-- The directions of the roots of `𝒮`. -/
@[expose] noncomputable def rootDirs (M : ℕ) (𝒮 : Finset (Root Λ)) : Finset (CubeDirection Λ M) := by
  classical exact Finset.univ.filter fun ι => ι.root ∈ 𝒮

lemma sum_rootDirs {E : Type*} [AddCommMonoid E] (𝒮 : Finset (Root Λ)) (f : CubeDirection Λ M → E) :
    ∑ b ∈ 𝒮, ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b), f ι = ∑ ι ∈ rootDirs M 𝒮, f ι := by
  classical
  unfold rootDirs
  convert Finset.sum_fiberwise_eq_sum_filter Finset.univ 𝒮 CubeDirection.root f

/-- The properties of the walk used below. -/
structure IsWalk (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  near : ∀ x y, S x y ≠ 0 → ∀ i, |x.1 i - y.1 i| ≤ 1
  off : ∀ x y : Λ, x ≠ y → ∃ c : Cond, ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1

variable {S : Matrix Λ Λ ℝ} {𝒮 : Finset (Root Λ)}

lemma rootMatrix_nonneg (hS : IsWalk S) (b : Root Λ) (x z : Λ) : 0 ≤ rootMatrix S b x z := by
  cases b <;> · simp only [rootMatrix]
                split_ifs
                exacts [hS.nonneg _ _, le_rfl]

lemma rootWeight_nonneg (hS : IsWalk S) (x z : Λ) : 0 ≤ rootWeight S 𝒮 x z :=
  Finset.sum_nonneg fun _ _ => rootMatrix_nonneg hS _ _ _

lemma rootWeight_le (hS : IsWalk S) (x z : Λ) : rootWeight S 𝒮 x z ≤ S x z := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => rootMatrix_nonneg hS _ _ _).trans_eq ?_
  rcases eq_or_ne x z with h | h
  · by_cases hsub : ∃ u v : Λ, u ≠ v
    · obtain ⟨u, v, huv⟩ := hsub
      obtain ⟨c, hc⟩ := hS.off u v huv
      rw [← Matrix.sum_apply, QD.Lib.Direction.sum_rootMatrix c S hc]
    · push Not at hsub
      have : IsEmpty (BondIndex Λ) := ⟨fun β => by
        have h1 := congrArg Subtype.val (hsub β.upper β.1.1)
        have h2 := congrFun h1 β.1.2
        simp [BondIndex.upper, coordVec] at h2⟩
      rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := BondIndex Λ), Finset.sum_empty, add_zero,
        Finset.sum_eq_single x]
      · simp [rootMatrix, h]
      · intro y _ hy
        simp [rootMatrix, Ne.symm hy]
      · simp
  · obtain ⟨c, hc⟩ := hS.off x z h
    rw [← Matrix.sum_apply, QD.Lib.Direction.sum_rootMatrix c S hc]

lemma rootWeight_row (hS : IsWalk S) (x : Λ) : ∑ z, rootWeight S 𝒮 x z ≤ 1 :=
  (Finset.sum_le_sum fun z _ => rootWeight_le hS x z).trans_eq (hS.row x)

lemma rootWeight_col (hS : IsWalk S) (z : Λ) : ∑ x, rootWeight S 𝒮 x z ≤ 1 := by
  refine (Finset.sum_le_sum fun x _ => (rootWeight_le hS x z).trans_eq (hS.symm x z)).trans_eq (hS.row z)

/-- The covariance at the roots of `𝒮`. -/
lemma sum_rootDirs_direction (hS : IsWalk S) (r t u v : Λ × Fin M) :
    ∑ ι ∈ rootDirs M 𝒮, direction S ι r t * direction S ι u v =
      if u = t ∧ v = r then (rootWeight S 𝒮 r.1 t.1 : ℂ) / M else 0 := by
  rw [← sum_rootDirs]
  simp only [QD.Lib.Direction.sum_direction_mul S hS.nonneg hS.symm]
  split_ifs
  · rw [rootWeight, Complex.ofReal_sum, Finset.sum_div]
  · exact Finset.sum_const_zero

/-! ### The mixed products -/

/-- `∑_ι V_ι A diag(d_ι)` over the directions of `𝒮`. -/
@[expose] noncomputable def mixedSum (S : Matrix Λ Λ ℝ) (𝒮 : Finset (Root Λ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (d : CubeDirection Λ M → Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι ∈ rootDirs M 𝒮, direction S ι * A * orbDiag (d ι)

/-- `Ψ_{xy}` of (7.18). -/
noncomputable def psi (T : Matrix Λ Λ ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y z : Λ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ y', T y y' • (block A x y' * block A y' z)

/-- The blocks of the mixed sum ((7.18)). -/
lemma mixedSum_apply (hS : IsWalk S) (T : Matrix Λ Λ ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (d : CubeDirection Λ M → Λ → ℂ)
    (hd : ∀ ι y, d ι y = -∑ y', T y y' * siteTrace (A * direction S ι * A) y') (x y : Λ) (a b : Fin M) :
    mixedSum S 𝒮 A d (x, a) (y, b) =
      ∑ z, (rootWeight S 𝒮 x z : ℂ) * ((-((M : ℂ)⁻¹ ^ 2) • psi T A x y z) * block A z y) a b := by
  set V := fun ι : CubeDirection Λ M => direction S ι with hV
  have h1 : mixedSum S 𝒮 A d (x, a) (y, b) =
      ∑ z, ∑ c : Fin M, A (z, c) (y, b) * ∑ ι ∈ rootDirs M 𝒮, V ι (x, a) (z, c) * d ι y := by
    rw [mixedSum, Matrix.sum_apply]
    have e : ∀ ι : CubeDirection Λ M, (direction S ι * A * orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x, a) (y, b) =
        ∑ z, ∑ c : Fin M, A (z, c) (y, b) * (V ι (x, a) (z, c) * d ι y) := by
      intro ι
      rw [orbDiag, Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by simp only [hV]; ring
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
  have h2 : ∀ z c, ∑ ι ∈ rootDirs M 𝒮, V ι (x, a) (z, c) * d ι y =
      -((M : ℂ)⁻¹ ^ 2) * (rootWeight S 𝒮 x z : ℂ) *
        ∑ y', T y y' * ∑ e : Fin M, A (y', e) (z, c) * A (x, a) (y', e) := by
    intro z c
    have h3 : ∀ y', ∑ ι ∈ rootDirs M 𝒮, V ι (x, a) (z, c) * siteTrace (A * V ι * A) y' =
        (M : ℂ)⁻¹ ^ 2 * (rootWeight S 𝒮 x z : ℂ) * ∑ e : Fin M, A (y', e) (z, c) * A (x, a) (y', e) := by
      intro y'
      have h4 : ∀ e : Fin M, ∑ ι ∈ rootDirs M 𝒮, V ι (x, a) (z, c) * (A * V ι * A) (y', e) (y', e) =
          (rootWeight S 𝒮 x z : ℂ) / M * (A (y', e) (z, c) * A (x, a) (y', e)) := by
        intro e
        have h5 : ∀ ι : CubeDirection Λ M, V ι (x, a) (z, c) * (A * V ι * A) (y', e) (y', e) =
            ∑ t, ∑ r, A (y', e) r * A t (y', e) * (V ι (x, a) (z, c) * V ι r t) := by
          intro ι
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        simp only [h5]
        rw [Finset.sum_comm]
        have h6 : ∀ t, ∑ ι ∈ rootDirs M 𝒮, ∑ r, A (y', e) r * A t (y', e) * (V ι (x, a) (z, c) * V ι r t) =
            ∑ r, A (y', e) r * A t (y', e) *
              if r = (z, c) ∧ t = (x, a) then (rootWeight S 𝒮 x z : ℂ) / M else 0 := by
          intro t
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, sum_rootDirs_direction hS]
        simp only [h6]
        rw [Finset.sum_eq_single (x, a), Finset.sum_eq_single (z, c)]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          ring
        · intro r _ hr
          rw [ite_eq_right (fun h => hr h.1), mul_zero]
        · simp
        · intro t _ ht
          exact Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (fun h => ht h.2), mul_zero]
        · simp
      simp only [siteTrace, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h7 : ∀ ι : CubeDirection Λ M, V ι (x, a) (z, c) * ((M : ℂ)⁻¹ * (A * V ι * A) (y', e) (y', e)) =
          (M : ℂ)⁻¹ * (V ι (x, a) (z, c) * (A * V ι * A) (y', e) (y', e)) := fun ι => by ring
      simp only [h7]
      rw [← Finset.mul_sum, h4]
      ring
    have h8 : ∀ ι ∈ rootDirs M 𝒮, V ι (x, a) (z, c) * d ι y =
        -∑ y', T y y' * (V ι (x, a) (z, c) * siteTrace (A * V ι * A) y') := by
      intro ι _
      rw [hd, mul_neg, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun y' _ => by simp only [hV]; ring)
    rw [Finset.sum_congr rfl h8, Finset.sum_neg_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h3]
    rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y' _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h9 : (psi T A x y z * block A z y) a b =
      ∑ c : Fin M, A (z, c) (y, b) * ∑ y', T y y' * ∑ e : Fin M, A (y', e) (z, c) * A (x, a) (y', e) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    refine congrArg (A (z, c) (y, b) * ·) ?_
    rw [psi, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact congrArg (T y y' * ·) (Finset.sum_congr rfl fun e _ => mul_comm _ _)
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, h9, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h2]
  ring

/-- The first square sum ((7.19)). -/
lemma sum_norm_psi_sq_le (T : Matrix Λ Λ ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (N : ℝ) (hN : 0 ≤ N)
    (hT : ∀ f : Λ → ℂ, ∑ y, ‖(T *ᵥ f) y‖ ^ 2 ≤ 4 * ∑ y, ‖f y‖ ^ 2)
    (hrow : ∀ x, √(∑ y, ‖block A x y‖ ^ 4) ≤ N) (hcol : ∀ y, √(∑ x, ‖block A x y‖ ^ 4) ≤ N) (x z : Λ) :
    ∑ y, ‖psi T A x y z‖ ^ 2 ≤ 4 * M * N ^ 2 := by
  set E : Λ → Matrix (Fin M) (Fin M) ℂ := fun y' => block A x y' * block A y' z with hE
  have h1 : ∑ y, ‖psi T A x y z‖ ^ 2 ≤ ∑ a, ∑ b, ∑ y, ‖(T *ᵥ fun y' => E y' a b) y‖ ^ 2 := by
    refine (Finset.sum_le_sum fun y _ => QD.Lib.MatrixNorms.norm_sq_le_sum (psi T A x y z)).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
    simp [psi, Matrix.sum_apply, Matrix.mulVec, dotProduct, hE]
  have h2 : ∑ a, ∑ b, ∑ y, ‖(T *ᵥ fun y' => E y' a b) y‖ ^ 2 ≤ 4 * ∑ y', ∑ a, ∑ b, ‖E y' a b‖ ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hT _).trans_eq ?_
    simp only [← Finset.mul_sum]
    refine congrArg (4 * ·) ?_
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : ∑ y', ∑ a, ∑ b, ‖E y' a b‖ ^ 2 ≤ M * ∑ y', ‖block A x y'‖ ^ 2 * ‖block A y' z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' _ => (sum_sum_norm_sq_le _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mul _ _) 2
  have h4 : ∑ y', ‖block A x y'‖ ^ 2 * ‖block A y' z‖ ^ 2 ≤ N ^ 2 := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [← pow_mul]
    rw [sq N]
    exact mul_le_mul (hrow x) (hcol z) (Real.sqrt_nonneg _) hN
  refine h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (h3.trans
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) (by norm_num)).trans_eq ?_))
  ring

/-- The displaced mixed product (Step 2 of the proof). -/
lemma norm_displace_mixedSum_le (hS : IsWalk S) (hM : 0 < M) (T : Matrix Λ Λ ℂ)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : CubeDirection Λ M → Λ → ℂ)
    (hd : ∀ ι y, d ι y = -∑ y', T y y' * siteTrace (A * direction S ι * A) y')
    (hT : ∀ f : Λ → ℂ, ∑ y, ‖(T *ᵥ f) y‖ ^ 2 ≤ 4 * ∑ y, ‖f y‖ ^ 2) (υ h : ℝ) (hυ : 0 ≤ υ) (hh : 1 ≤ h)
    (hrow : ∀ x, √(∑ y, ‖block A x y‖ ^ 4) ≤ M * υ * h) (hcol : ∀ y, √(∑ x, ‖block A x y‖ ^ 4) ≤ M * υ * h)
    (γ : ℕ → ℝ) (Cq B : ℝ) (qmax : ℕ) (hCq : 0 ≤ Cq) (hB : 0 ≤ B) (hγ : IsDenominatorSeq γ)
    (hγ1 : 1 ≤ qmax → h ≤ γ 1) (hs : QD.M3.SplitSumBound γ Cq qmax)
    (hA : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ qmax → ∀ y, ‖orbDisplaceNorm γ j A * siteProj M y‖ ≤ B)
    (k : Fin 3 → ℕ) (hk : multiIndexAbs k ≤ qmax) :
    ‖orbDisplaceNorm γ k (mixedSum S 𝒮 A d)‖ ≤ 2 * Real.exp Cq * Cq * B * υ * h := by
  set K := Real.exp Cq with hK
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set μ : (Fin 3 → ℕ) → Λ → Λ → ℂ := fun j x z =>
    ((γ (multiIndexAbs j))⁻¹ : ℂ) * (displacementMonomial j (x.1 - z.1) : ℂ) with hμ
  set P : (Fin 3 → ℕ) → Λ → Λ → Λ → Matrix (Fin M) (Fin M) ℂ := fun j x y z =>
    μ j x z • (-((M : ℂ)⁻¹ ^ 2) • psi T A x y z) with hP
  set Z : (Fin 3 → ℕ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun j => Matrix.of fun p q =>
    ∑ z, (rootWeight S 𝒮 p.1 z : ℂ) *
      (P j p.1 q.1 z * block (orbDisplaceNorm γ (k - j) A) z q.1) p.2 q.2 with hZ
  have split : orbDisplaceNorm γ k (mixedSum S 𝒮 A d) =
      ∑ j ∈ Finset.Iic k, (splitCoeff γ j (k - j) 0 : ℂ) • Z j := by
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [Lib.orbDisplaceNorm_apply, mixedSum_apply hS T A d hd]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hZ, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have he : x.1 - y.1 = (x.1 - z.1) + (z.1 - y.1) := by abel
    rw [he, Lib.displacementMonomial_add]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk := Finset.mem_Iic.1 hj
    have hc : splitCoeff γ j (k - j) 0 = (Lib.multiChoose k j : ℝ) *
        (γ (multiIndexAbs j) * γ (multiIndexAbs (k - j)) / γ (multiIndexAbs k)) := by
      have h0 : (0 : Fin 3 → ℕ) = k - j - (k - j) := (tsub_self _).symm
      have h1 : Lib.multiChoose (k - j) (k - j) = 1 := by simp [Lib.multiChoose]
      have h2 : γ (multiIndexAbs (0 : Fin 3 → ℕ)) = 1 := by
        rw [show multiIndexAbs (0 : Fin 3 → ℕ) = 0 by simp [multiIndexAbs], hγ.2]
      rw [h0, Lib.splitCoeff_eq hjk le_rfl, ← h0, h1, h2]
      push_cast
      ring
    have hγ' : ∀ n, (γ n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hγ.1 n).ne'
    have e2 : ∀ (a₀ : ℂ) (W : Matrix (Fin M) (Fin M) ℂ) (j' : Fin 3 → ℕ), (W * block (orbDisplaceNorm γ j' A) z y) a b =
        ((γ (multiIndexAbs j'))⁻¹ : ℂ) * (displacementMonomial j' (z.1 - y.1) : ℂ) * (W * block A z y) a b := by
      intro _ W j'
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [block, Lib.orbDisplaceNorm_apply]
      ring
    rw [e2 0, hc]
    simp only [hP, hμ, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    have := hγ' (multiIndexAbs j)
    have := hγ' (multiIndexAbs (k - j))
    have := hγ' (multiIndexAbs k)
    field_simp
  have hZb : ∀ j ∈ Finset.Iic k, ‖Z j‖ ≤ 2 * K * B * υ * h := by
    intro j hj
    have hjk := Finset.mem_Iic.1 hj
    have hα0 : 0 ≤ (K * ((M : ℝ)⁻¹ ^ 2)) ^ 2 * (4 * M * (M * υ * h) ^ 2) := by positivity
    have hβ0 : 0 ≤ (M : ℝ) * B ^ 2 := by positivity
    refine (norm_le_schur (Z j) (rootWeight S 𝒮) (rootWeight_nonneg hS) (rootWeight_row hS) (rootWeight_col hS)
      (P j) (fun z y => block (orbDisplaceNorm γ (k - j) A) z y) (fun x y a b => rfl) _ _ hα0 hβ0 ?_ ?_).trans_eq ?_
    · intro x z hw
      have hSxz : S x z ≠ 0 := fun h0 =>
        hw (le_antisymm ((rootWeight_le hS x z).trans_eq h0) (rootWeight_nonneg hS x z))
      have hμb : ‖μ j x z‖ ≤ K := by
        have h1 : (γ (multiIndexAbs j))⁻¹ ≤ K :=
          inv_denom_le hγ hCq hh hγ1 hs ((multiIndexAbs_mono hjk).trans hk)
        have h2 := abs_displacement_le j (x.1 - z.1) (fun i => hS.near x z hSxz i)
        simp only [hμ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hγ.1 _).le]
        exact (mul_le_mul h1 h2 (norm_nonneg _) hK0).trans_eq (mul_one _)
      have hPb : ∀ y, ‖P j x y z‖ ^ 2 ≤ (K * ((M : ℝ)⁻¹ ^ 2)) ^ 2 * ‖psi T A x y z‖ ^ 2 := by
        intro y
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [hP, norm_smul, norm_neg, norm_pow, norm_inv, Complex.norm_natCast]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hμb (by positivity)
      refine (Finset.sum_le_sum fun y _ => hPb y).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_norm_psi_sq_le T A _ (by positivity) hT hrow hcol x z) (sq_nonneg _)
    · intro y
      refine (sum_block_sq_le _ y).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hA _ ((multiIndexAbs_mono tsub_le_self).trans hk) y) 2
    · rw [← Real.sqrt_mul hα0]
      have e : (K * ((M : ℝ)⁻¹ ^ 2)) ^ 2 * (4 * M * (M * υ * h) ^ 2) * (M * B ^ 2) = (2 * K * B * υ * h) ^ 2 := by
        field_simp
        ring
      rw [e, Real.sqrt_sq (by positivity)]
  rw [split]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j ∈ Finset.Iic k, ‖(splitCoeff γ j (k - j) 0 : ℂ) • Z j‖ ≤
      splitCoeff γ j (k - j) 0 * (2 * K * B * υ * h) := by
    intro j hj
    have h0 := Lib.splitCoeff_nonneg hγ.1 j (k - j) 0
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hZb j hj) h0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (sum_splitCoeff_two_le hγ hs hk) (by positivity)).trans_eq ?_
  ring

end QD.M3Drift
