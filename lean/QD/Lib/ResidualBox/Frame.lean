module

public import QD.Lib.ResidualBox.Rows

/-!
# Library: The cross term with one direction: duality at the roots and Schur's test (proof of Lemma 7.8, Step 2)

For a site vector `φ` and coefficients `c_ι`, `‖∑_ι c_ι V_ι φ‖² ≤ 7 M⁻¹ ∑_𝗋 (∑_{ι ∈ 𝗋} |c_ι|²) ‖φ‖²_𝗋`, where `‖φ‖_𝗋` is the
norm on the sites of the root `𝗋`. Hence `‖∑_ι V_ι Φ diag(d_ι)‖²_HS ≤ 32 M B² ‖u‖²` when the blocks of `Φ` satisfy
`‖Φ_{xy}‖²_HS ≤ M² uₓ u_y` and both square sums of `d` are at most `B²`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma le_one_of_row (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (x y : Λ) :
    S x y ≤ 1 :=
  (Finset.single_le_sum (fun y _ => hS x y) (Finset.mem_univ y)).trans_eq (hrow x)

/-- A weighted double sum over the sites of a root. -/
lemma sum_rootMatrix_mul_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (r : Root Λ) (F G : Λ × Fin M → ℝ) (hF : ∀ p, 0 ≤ F p) (hG : ∀ t, 0 ≤ G t) :
    ∑ p, ∑ t, rootMatrix S r p.1 t.1 * (F p * G t) ≤
      (∑ x ∈ rootSites r, ∑ a, F (x, a)) * ∑ y ∈ rootSites r, ∑ b, G (y, b) := by
  have e : ∀ (H : Λ × Fin M → ℝ), ∑ x ∈ rootSites r, ∑ a, H (x, a) =
      ∑ p, if p.1 ∈ rootSites r then H p else 0 := by
    intro H
    rw [Fintype.sum_prod_type]
    have hT : rootSites r = Finset.univ.filter (· ∈ rootSites r) := by
      ext x
      simp
    conv_lhs => rw [hT]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [e F, e G, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ => ?_
  by_cases h : p.1 ∈ rootSites r ∧ t.1 ∈ rootSites r
  · rw [ite_eq_left h.1, ite_eq_left h.2]
    calc rootMatrix S r p.1 t.1 * (F p * G t) ≤ 1 * (F p * G t) :=
          mul_le_mul_of_nonneg_right ((rootMatrix_le S hS r _ _).trans (le_one_of_row S hS hrow _ _))
            (mul_nonneg (hF p) (hG t))
      _ = F p * G t := one_mul _
  · rw [rootMatrix_eq_zero_of S r _ _ h, zero_mul]
    split_ifs <;> simp [mul_nonneg (hF p) (hG t)]

/-- From `N ≤ √A √(K N)` to `N ≤ K A`. -/
lemma le_of_le_sqrt_mul {N A K : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (hK : 0 ≤ K) (h : N ≤ √A * √(K * N)) :
    N ≤ K * A := by
  have h2 : N ^ 2 ≤ A * (K * N) := by
    calc N ^ 2 ≤ (√A * √(K * N)) ^ 2 := pow_le_pow_left₀ hN h 2
      _ = A * (K * N) := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (mul_nonneg hK hN)]
  rcases eq_or_lt_of_le hN with h0 | h0
  · rw [← h0]
    exact mul_nonneg hK hA
  · nlinarith

/-- The frame bound of the directions at the roots of `𝒮`. -/
lemma frame_vec (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (c : CubeDirection Λ M → ℂ) (φ : Λ × Fin M → ℂ)
    (v : Λ × Fin M → ℂ) (hv : ∀ p, v p = ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, c ι * ∑ t, direction S ι p t * φ t) :
    ∑ p, ‖v p‖ ^ 2 ≤
      7 * ((M : ℝ)⁻¹ * ∑ r ∈ 𝒮, (∑ ι ∈ rootDirs r, ‖c ι‖ ^ 2) * ∑ y ∈ rootSites r, ∑ b, ‖φ (y, b)‖ ^ 2) := by
  set N := ∑ p, ‖v p‖ ^ 2 with hNdef
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMi : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg M)
  set w : CubeDirection Λ M → ℂ := fun ι => ∑ p, ∑ t, conj (v p) * direction S ι p t * φ t with hw
  set C : Root Λ → ℝ := fun r => ∑ ι ∈ rootDirs r, ‖c ι‖ ^ 2 with hC
  set V : Root Λ → ℝ := fun r => ∑ x ∈ rootSites r, ∑ a, ‖v (x, a)‖ ^ 2 with hV
  set Φ : Root Λ → ℝ := fun r => ∑ y ∈ rootSites r, ∑ b, ‖φ (y, b)‖ ^ 2 with hΦ
  have hC0 : ∀ r, 0 ≤ C r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : ∀ r, 0 ≤ V r := fun r => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΦ0 : ∀ r, 0 ≤ Φ r := fun r => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `N = ∑_ι c_ι w_ι`
  have hNc : (N : ℂ) = ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, c ι * w ι := by
    have e1 : (N : ℂ) = ∑ p, conj (v p) * v p := by
      simp only [hNdef, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun p _ => (Complex.conj_mul' (v p)).symm
    rw [e1]
    simp only [hv, hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  -- the covariance at one root
  have hwr : ∀ r, ∑ ι ∈ rootDirs r, ‖w ι‖ ^ 2 ≤ (M : ℝ)⁻¹ * (V r * Φ r) := by
    intro r
    have h := cov_identity (M := M) S hS hsymm r (fun p => conj (v p)) φ
    simp only [RCLike.norm_conj] at h
    simp only [hw, rootDirs]
    rw [h]
    exact mul_le_mul_of_nonneg_left (sum_rootMatrix_mul_le S hS hrow r _ _ (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _)) hMi
  have hsumV : ∑ r ∈ 𝒮, V r ≤ 7 * N := by
    have h := sum_roots_sites_le 𝒮 (fun x => ∑ a, ‖v (x, a)‖ ^ 2)
      (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hNdef, Fintype.sum_prod_type]
    exact h
  have h1 : N ≤ ∑ r ∈ 𝒮, √((M : ℝ)⁻¹ * (C r * Φ r)) * √(V r) := by
    have hN' : N = ‖(N : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    rw [hN', hNc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    calc √(∑ ι ∈ rootDirs r, ‖c ι‖ ^ 2) * √(∑ ι ∈ rootDirs r, ‖w ι‖ ^ 2)
        ≤ √(C r) * √((M : ℝ)⁻¹ * (V r * Φ r)) := by
          gcongr
          exact hwr r
      _ = √((M : ℝ)⁻¹ * (C r * Φ r)) * √(V r) := by
          rw [← Real.sqrt_mul (hC0 r), ← Real.sqrt_mul (mul_nonneg hMi (mul_nonneg (hC0 r) (hΦ0 r)))]
          congr 1
          ring
  have h2 : N ≤ √((M : ℝ)⁻¹ * ∑ r ∈ 𝒮, C r * Φ r) * √(7 * N) := by
    refine h1.trans ((Real.sum_sqrt_mul_sqrt_le _ (fun r => mul_nonneg hMi (mul_nonneg (hC0 r) (hΦ0 r)))
      hV0).trans ?_)
    rw [← Finset.mul_sum]
    gcongr
  exact le_of_le_sqrt_mul hN0 (mul_nonneg hMi (Finset.sum_nonneg fun r _ => mul_nonneg (hC0 r) (hΦ0 r)))
    (by norm_num) h2

/-- `∑_{y ∈ 𝗋} u_y u_z ≤ ½ ∑_{y ∈ 𝗋} u_y² + u_z²` (a root has at most two sites). -/
lemma sum_sites_mul_le (r : Root Λ) (u : Λ → ℝ) (z : Λ) :
    ∑ y ∈ rootSites r, u y * u z ≤ (∑ y ∈ rootSites r, u y ^ 2) / 2 + u z ^ 2 := by
  have h1 : ∀ y, u y * u z ≤ u y ^ 2 / 2 + u z ^ 2 / 2 := fun y => by nlinarith [sq_nonneg (u y - u z)]
  have hc : ((rootSites r).card : ℝ) ≤ 2 := by exact_mod_cast card_rootSites_le r
  calc ∑ y ∈ rootSites r, u y * u z ≤ ∑ y ∈ rootSites r, (u y ^ 2 / 2 + u z ^ 2 / 2) := Finset.sum_le_sum fun y _ => h1 y
    _ = (∑ y ∈ rootSites r, u y ^ 2) / 2 + (rootSites r).card * (u z ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ y ∈ rootSites r, u y ^ 2) / 2 + 2 * (u z ^ 2 / 2) := by
        gcongr
    _ = _ := by ring

/-- The Hilbert–Schmidt bound of `∑_ι V_ι Φ diag(d_ι)` (proof of Lemma 7.8). -/
lemma frame_hs (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (hM : 0 < M)
    (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u : Λ → ℝ)
    (hΦ : ∀ y z, ∑ b, ∑ c, ‖Φ (y, b) (z, c)‖ ^ 2 ≤ (M : ℝ) ^ 2 * (u y * u z))
    (d : CubeDirection Λ M → Λ → ℂ) {B : ℝ}
    (hrowd : ∀ z, ∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, ‖d ι z‖ ^ 2 ≤ B ^ 2)
    (hcold : ∀ r ∈ 𝒮, ∑ z, ∑ ι ∈ rootDirs r, ‖d ι z‖ ^ 2 ≤ B ^ 2) :
    ∑ p, ∑ q, ‖(∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, direction S ι * Φ * orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 ≤
      32 * M * B ^ 2 * ∑ z, u z ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  set K : Root Λ → Λ → ℝ := fun r z => ∑ ι ∈ rootDirs r, ‖d ι z‖ ^ 2 with hK
  have hK0 : ∀ r z, 0 ≤ K r z := fun r z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ ∑ z, u z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- one column
  have hcol : ∀ q : Λ × Fin M,
      ∑ p, ‖(∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, direction S ι * Φ * orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 ≤
        7 * ((M : ℝ)⁻¹ * ∑ r ∈ 𝒮, K r q.1 * ∑ y ∈ rootSites r, ∑ b, ‖Φ (y, b) q‖ ^ 2) := by
    intro q
    refine frame_vec S hS hsymm hrow 𝒮 (fun ι => d ι q.1) (fun t => Φ t q) _ fun p => ?_
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ι _ => ?_
    simp only [orbDiag, Matrix.mul_diagonal]
    rw [Matrix.mul_apply, mul_comm]
  have hpt : ∀ r z, K r z * ∑ y ∈ rootSites r, (M : ℝ) ^ 2 * (u y * u z) ≤
      (M : ℝ) ^ 2 / 2 * (K r z * ∑ y ∈ rootSites r, u y ^ 2) + (M : ℝ) ^ 2 * (K r z * u z ^ 2) := by
    intro r z
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_sites_mul_le r u z) (mul_nonneg (hK0 r z) (sq_nonneg (M : ℝ)))
    nlinarith
  have hfirst : ∑ z, ∑ r ∈ 𝒮, K r z * ∑ y ∈ rootSites r, u y ^ 2 ≤ 7 * B ^ 2 * ∑ z, u z ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ r ∈ 𝒮, ∑ z, K r z * ∑ y ∈ rootSites r, u y ^ 2
        = ∑ r ∈ 𝒮, (∑ z, K r z) * ∑ y ∈ rootSites r, u y ^ 2 := by simp only [Finset.sum_mul]
      _ ≤ ∑ r ∈ 𝒮, B ^ 2 * ∑ y ∈ rootSites r, u y ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact mul_le_mul_of_nonneg_right (hcold r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = B ^ 2 * ∑ r ∈ 𝒮, ∑ y ∈ rootSites r, u y ^ 2 := by rw [Finset.mul_sum]
      _ ≤ B ^ 2 * (7 * ∑ z, u z ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_roots_sites_le 𝒮 _ fun _ => sq_nonneg _) hB2
      _ = 7 * B ^ 2 * ∑ z, u z ^ 2 := by ring
  have hsecond : ∑ z, ∑ r ∈ 𝒮, K r z * u z ^ 2 ≤ B ^ 2 * ∑ z, u z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrowd z) (sq_nonneg _)
  calc ∑ p, ∑ q, ‖(∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, direction S ι * Φ * orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2
      = ∑ q, ∑ p, ‖(∑ r ∈ 𝒮, ∑ ι ∈ rootDirs r, direction S ι * Φ * orbDiag (d ι) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ q : Λ × Fin M, 7 * ((M : ℝ)⁻¹ * ∑ r ∈ 𝒮, K r q.1 * ∑ y ∈ rootSites r, ∑ b, ‖Φ (y, b) q‖ ^ 2) :=
        Finset.sum_le_sum fun q _ => hcol q
    _ = 7 * ((M : ℝ)⁻¹ * ∑ z, ∑ r ∈ 𝒮, K r z * ∑ y ∈ rootSites r, ∑ b, ∑ c, ‖Φ (y, b) (z, c)‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
        congr 2
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ 7 * ((M : ℝ)⁻¹ * ∑ z, ∑ r ∈ 𝒮, K r z * ∑ y ∈ rootSites r, (M : ℝ) ^ 2 * (u y * u z)) := by
        gcongr with z _ r _ y _
        exact hΦ y z
    _ ≤ 7 * ((M : ℝ)⁻¹ * ∑ z, ∑ r ∈ 𝒮, ((M : ℝ) ^ 2 / 2 * (K r z * ∑ y ∈ rootSites r, u y ^ 2) +
          (M : ℝ) ^ 2 * (K r z * u z ^ 2))) := by
        gcongr with z _ r _
        exact hpt r z
    _ = 7 * ((M : ℝ)⁻¹ * ((M : ℝ) ^ 2 / 2 * ∑ z, ∑ r ∈ 𝒮, K r z * ∑ y ∈ rootSites r, u y ^ 2 +
          (M : ℝ) ^ 2 * ∑ z, ∑ r ∈ 𝒮, K r z * u z ^ 2)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 7 * ((M : ℝ)⁻¹ * ((M : ℝ) ^ 2 / 2 * (7 * B ^ 2 * ∑ z, u z ^ 2) +
          (M : ℝ) ^ 2 * (B ^ 2 * ∑ z, u z ^ 2))) := by
        gcongr
    _ = 63 / 2 * M * B ^ 2 * ∑ z, u z ^ 2 := by
        field_simp
        ring
    _ ≤ 32 * M * B ^ 2 * ∑ z, u z ^ 2 := by
        gcongr
        norm_num

end QD.Lib.ResidualBox
