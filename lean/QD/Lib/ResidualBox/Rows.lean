module

public import QD.Lib.ResidualBox.Decomp

/-!
# Library: Row sums of `𝒳`-sums, and the covariance and diagonal estimates of a row (proof of Lemma 7.8)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

/-- Cauchy–Schwarz over three indices. -/
lemma cs3 {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (f g : α → β → γ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c * g a b c ≤
      √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c ^ 2) * √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, g a b c ^ 2) := by
  calc _ ≤ ∑ a ∈ s₁, ∑ b ∈ s₂, √(∑ c ∈ s₃, f a b c ^ 2) * √(∑ c ∈ s₃, g a b c ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ∑ a ∈ s₁, √(∑ b ∈ s₂, ∑ c ∈ s₃, f a b c ^ 2) * √(∑ b ∈ s₂, ∑ c ∈ s₃, g a b c ^ 2) :=
        Finset.sum_le_sum fun a _ => Real.sum_sqrt_mul_sqrt_le _
          (fun b => Finset.sum_nonneg fun c _ => sq_nonneg _) (fun b => Finset.sum_nonneg fun c _ => sq_nonneg _)
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
          (fun a => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
          (fun a => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)

/-- `M⁻¹ √X √Y ≤ u v` from `X ≤ M u²`, `Y ≤ M v²`. -/
lemma inv_sqrt_mul_sqrt_le {M X Y u v : ℝ} (hM : 0 < M) (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : X ≤ M * u ^ 2)
    (hY : Y ≤ M * v ^ 2) : M⁻¹ * (√X * √Y) ≤ u * v := by
  have h1 : √X ≤ √M * u := by
    calc √X ≤ √(M * u ^ 2) := Real.sqrt_le_sqrt hX
      _ = √M * u := by rw [Real.sqrt_mul hM.le, Real.sqrt_sq hu]
  have h2 : √Y ≤ √M * v := by
    calc √Y ≤ √(M * v ^ 2) := Real.sqrt_le_sqrt hY
      _ = √M * v := by rw [Real.sqrt_mul hM.le, Real.sqrt_sq hv]
  calc M⁻¹ * (√X * √Y) ≤ M⁻¹ * ((√M * u) * (√M * v)) := by
        gcongr
    _ = M⁻¹ * (√M * √M) * (u * v) := by ring
    _ = u * v := by rw [Real.mul_self_sqrt hM.le, inv_mul_cancel₀ hM.ne', one_mul]

lemma perm3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

section Rows

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] [DecidableEq σ] in
lemma norm_twoRes_le_sum (P Q : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖twoRes P Q x y‖ ≤ (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖P (x, a) (y, b)‖ * ‖Q (y, b) (x, a)‖ := by
  rw [twoRes, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg M))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)

lemma perm4 {κ Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B] (I : Finset κ) (f : Y → κ → A → B → ℝ) :
    ∑ y, ∑ k ∈ I, ∑ a, ∑ b, f y k a b = ∑ a, ∑ y, ∑ b, ∑ k ∈ I, f y k a b := by
  calc _ = ∑ y, ∑ a, ∑ b, ∑ k ∈ I, f y k a b := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq σ] in
/-- The row sums of `∑_k 𝒳(A_k, B_k)` by Cauchy–Schwarz over the directions and the other site. -/
lemma rowsum_twoRes_le {κ : Type*} (I : Finset κ) (A B : κ → Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ∑ y, ‖(∑ k ∈ I, twoRes (A k) (B k)) x y‖ ≤
      (M : ℝ)⁻¹ * (√(∑ a : Fin M, ∑ q, ∑ k ∈ I, ‖A k (x, a) q‖ ^ 2) *
        √(∑ a : Fin M, ∑ q, ∑ k ∈ I, ‖B k q (x, a)‖ ^ 2)) := by
  calc ∑ y, ‖(∑ k ∈ I, twoRes (A k) (B k)) x y‖
      ≤ ∑ y, ∑ k ∈ I, (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖A k (x, a) (y, b)‖ * ‖B k (y, b) (x, a)‖ := by
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [Matrix.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_twoRes_le_sum _ _ x y)
    _ = (M : ℝ)⁻¹ * ∑ a, ∑ q, ∑ k ∈ I, ‖A k (x, a) q‖ * ‖B k q (x, a)‖ := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [perm4 I (fun y k a b => ‖A k (x, a) (y, b)‖ * ‖B k (y, b) (x, a)‖)]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (Fintype.sum_prod_type (fun q : σ × Fin M => ∑ k ∈ I, ‖A k (x, a) q‖ * ‖B k q (x, a)‖)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (cs3 _ _ _ _ _) (inv_nonneg.2 (Nat.cast_nonneg M))

omit [DecidableEq σ] in
/-- The row sums of one `𝒳(A, B)`. -/
lemma rowsum_twoRes_single (A B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ∑ y, ‖twoRes A B x y‖ ≤
      (M : ℝ)⁻¹ * (√(∑ a : Fin M, ∑ q, ‖A (x, a) q‖ ^ 2) * √(∑ a : Fin M, ∑ q, ‖B q (x, a)‖ ^ 2)) := by
  simpa using rowsum_twoRes_le ({()} : Finset Unit) (fun _ => A) (fun _ => B) x

end Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The covariance estimate of a row: `∑_ι ‖Pₓ G V_ι G‖²_HS ≤ M a⁴` (proof of Lemma 7.8). -/
lemma cov_row_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (hsum : ∀ x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y)
    (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a : ℝ} (hG : ∀ y, ‖siteProj M y * G‖ ≤ a) (x : Λ) :
    ∑ a' : Fin M, ∑ q, ∑ k ∈ 𝒮.sigma rootDirs, ‖(G * direction (M := M) S k.2 * G) (x, a') q‖ ^ 2 ≤
      M * (a ^ 2) ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hSt : ∀ p : Λ × Fin M, ∑ t : Λ × Fin M, S p.1 t.1 = M := by
    intro p
    rw [sum_orbital_row, hrow, mul_one]
  calc _ ≤ ∑ a' : Fin M, ∑ q, (M : ℝ)⁻¹ * ∑ p, ∑ t, S p.1 t.1 * (‖G (x, a') p‖ ^ 2 * ‖G t q‖ ^ 2) :=
        Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun q _ => cov_entry_le S hS hsymm 𝒮 hsum G G _ q
    _ = (M : ℝ)⁻¹ * ∑ a' : Fin M, ∑ p, ‖G (x, a') p‖ ^ 2 * ∑ t, S p.1 t.1 * ∑ q, ‖G t q‖ ^ 2 := by
        simp only [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ (M : ℝ)⁻¹ * ∑ a' : Fin M, ∑ p, ‖G (x, a') p‖ ^ 2 * ∑ t : Λ × Fin M, S p.1 t.1 * a ^ 2 := by
        gcongr
        · exact hS _ _
        · exact (row_sq_le_site G _).trans (pow_le_pow_left₀ (norm_nonneg _) (hG _) 2)
    _ = a ^ 2 * ∑ a' : Fin M, ∑ p, ‖G (x, a') p‖ ^ 2 := by
        simp only [← Finset.sum_mul, hSt]
        field_simp
    _ ≤ a ^ 2 * (M * a ^ 2) := by
        gcongr
        exact (sum_site_row_sq_le G x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (Nat.cast_nonneg M))
    _ = M * (a ^ 2) ^ 2 := by ring

/-- The covariance estimate of a column: `∑_ι ‖G V_ι G Pₓ‖²_HS ≤ M a⁴`. -/
lemma cov_col_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset (Root Λ)) (hsum : ∀ x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y)
    (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a : ℝ} (hG : ∀ y, ‖G * siteProj M y‖ ≤ a) (x : Λ) :
    ∑ a' : Fin M, ∑ q, ∑ k ∈ 𝒮.sigma rootDirs, ‖(G * direction (M := M) S k.2 * G) q (x, a')‖ ^ 2 ≤
      M * (a ^ 2) ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hSp : ∀ t : Λ × Fin M, ∑ p : Λ × Fin M, S p.1 t.1 = M := by
    intro t
    simp only [hsymm _ t.1]
    rw [sum_orbital_row, hrow, mul_one]
  calc _ ≤ ∑ a' : Fin M, ∑ q, (M : ℝ)⁻¹ * ∑ p, ∑ t, S p.1 t.1 * (‖G q p‖ ^ 2 * ‖G t (x, a')‖ ^ 2) :=
        Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun q _ => cov_entry_le S hS hsymm 𝒮 hsum G G q _
    _ = (M : ℝ)⁻¹ * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 * ∑ p, S p.1 t.1 * ∑ q, ‖G q p‖ ^ 2 := by
        simp only [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [perm3]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ (M : ℝ)⁻¹ * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 * ∑ p : Λ × Fin M, S p.1 t.1 * a ^ 2 := by
        gcongr
        · exact hS _ _
        · exact (col_sq_le_site G _).trans (pow_le_pow_left₀ (norm_nonneg _) (hG _) 2)
    _ = a ^ 2 * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 := by
        simp only [← Finset.sum_mul, hSp]
        field_simp
    _ ≤ a ^ 2 * (M * a ^ 2) := by
        gcongr
        exact (sum_site_col_sq_le G x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (Nat.cast_nonneg M))
    _ = M * (a ^ 2) ^ 2 := by ring

/-- The diagonal estimate of a row: `∑_k ‖Pₓ G diag(d_k) G'‖²_HS ≤ M (‖G'‖ B a)²`. -/
lemma diag_row_le {κ : Type*} (I : Finset κ) (d : κ → Λ → ℂ) {B : ℝ} (hd : ∀ y, ∑ k ∈ I, ‖d k y‖ ^ 2 ≤ B ^ 2)
    (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a : ℝ} (hG : ∀ y, ‖siteProj M y * G‖ ≤ a) (x : Λ) :
    ∑ a' : Fin M, ∑ q, ∑ k ∈ I, ‖(G * orbDiag (M := M) (d k) * G') (x, a') q‖ ^ 2 ≤ M * (‖G'‖ * B * a) ^ 2 := by
  have e : ∀ k i t, ‖(G * orbDiag (M := M) (d k)) i t‖ ^ 2 = ‖G i t‖ ^ 2 * ‖d k t.1‖ ^ 2 := by
    intro k i t
    simp [orbDiag, Matrix.mul_diagonal, mul_pow]
  calc _ = ∑ a' : Fin M, ∑ k ∈ I, ∑ q, ‖(G * orbDiag (M := M) (d k) * G') (x, a') q‖ ^ 2 :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ ≤ ∑ a' : Fin M, ∑ k ∈ I, ‖G'‖ ^ 2 * ∑ t, ‖(G * orbDiag (M := M) (d k)) (x, a') t‖ ^ 2 :=
        Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun k _ => sum_mul_row_sq_le _ _ _
    _ = ‖G'‖ ^ 2 * ∑ a' : Fin M, ∑ t, ‖G (x, a') t‖ ^ 2 * ∑ k ∈ I, ‖d k t.1‖ ^ 2 := by
        simp only [e, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ‖G'‖ ^ 2 * ∑ a' : Fin M, ∑ t, ‖G (x, a') t‖ ^ 2 * B ^ 2 := by
        gcongr with a' _ t _
        exact hd _
    _ = ‖G'‖ ^ 2 * B ^ 2 * ∑ a' : Fin M, ∑ t, ‖G (x, a') t‖ ^ 2 := by
        simp only [← Finset.sum_mul]
        ring
    _ ≤ ‖G'‖ ^ 2 * B ^ 2 * (M * a ^ 2) := by
        gcongr
        exact (sum_site_row_sq_le G x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (Nat.cast_nonneg M))
    _ = M * (‖G'‖ * B * a) ^ 2 := by ring

/-- The diagonal estimate of a column: `∑_k ‖G' diag(d_k) G Pₓ‖²_HS ≤ M (‖G'‖ B a)²`. -/
lemma diag_col_le {κ : Type*} (I : Finset κ) (d : κ → Λ → ℂ) {B : ℝ} (hd : ∀ y, ∑ k ∈ I, ‖d k y‖ ^ 2 ≤ B ^ 2)
    (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a : ℝ} (hG : ∀ y, ‖G * siteProj M y‖ ≤ a) (x : Λ) :
    ∑ a' : Fin M, ∑ q, ∑ k ∈ I, ‖(G' * orbDiag (M := M) (d k) * G) q (x, a')‖ ^ 2 ≤ M * (‖G'‖ * B * a) ^ 2 := by
  have e : ∀ k i t, ‖(orbDiag (M := M) (d k) * G) t i‖ ^ 2 = ‖G t i‖ ^ 2 * ‖d k t.1‖ ^ 2 := by
    intro k i t
    simp [orbDiag, Matrix.diagonal_mul, mul_pow, mul_comm]
  calc _ = ∑ a' : Fin M, ∑ k ∈ I, ∑ q, ‖(G' * (orbDiag (M := M) (d k) * G)) q (x, a')‖ ^ 2 := by
        simp only [Matrix.mul_assoc]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ ≤ ∑ a' : Fin M, ∑ k ∈ I, ‖G'‖ ^ 2 * ∑ t, ‖(orbDiag (M := M) (d k) * G) t (x, a')‖ ^ 2 :=
        Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun k _ => sum_mul_col_sq_le _ _ _
    _ = ‖G'‖ ^ 2 * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 * ∑ k ∈ I, ‖d k t.1‖ ^ 2 := by
        simp only [e, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ‖G'‖ ^ 2 * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 * B ^ 2 := by
        gcongr with a' _ t _
        exact hd _
    _ = ‖G'‖ ^ 2 * B ^ 2 * ∑ a' : Fin M, ∑ t, ‖G t (x, a')‖ ^ 2 := by
        simp only [← Finset.sum_mul]
        ring
    _ ≤ ‖G'‖ ^ 2 * B ^ 2 * (M * a ^ 2) := by
        gcongr
        exact (sum_site_col_sq_le G x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x) 2) (Nat.cast_nonneg M))
    _ = M * (‖G'‖ * B * a) ^ 2 := by ring

end QD.Lib.ResidualBox
