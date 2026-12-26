module

public import QD.Lib.M9RemovalSupport
public import QD.Lib.M9RemovalWeighted
public import QD.Lib.MatrixNorms
public import QD.Lib.ProfileBounds

/-!
# Library: the fixed shift of removing a correction (proof of Lemma 14.17)

`Ψ` is supported on the sites of `𝒜` (`Ψ = P_𝒜 Ψ P_𝒜`), `|𝒜| ≤ N`. With `a(x) = ∑_{u ∈ 𝒜} p_J(x,u)`:

* `‖(ZΨZ')_{xy}‖ ≤ ‖Ψ‖ K₁ a(x) K₂ a(y)` for `‖Z_{xy}‖ ≤ K₁ p_J`, `‖Z'_{xy}‖ ≤ K₂ p_J`, and the weighted bound of `ZΨZ'` from that of
  `Ψ` ("the longest of the three distances" );
* `∑_x a(x)⁴ ≤ N⁴ · 54 C_pr q J` (columns of `p²` of Euclidean norm `C√J`);
* the diagonal estimate `∑_x ‖(ZΨZ')_{xx}‖² ≤ (‖Ψ‖K₁K₂)² N⁴ · 54 C_pr q J` ((14.30), first part), and
* the two-resolvent estimate: if `‖(Z₁ - Y₁)_{xy}‖ ≤ c a(x) a(y)`, `‖Z₂_{yx}‖, ‖Y₁_{xy}‖ ≤ k p_J(x,y)` and
  `‖(Z₂ - Y₂)_{yx}‖ ≤ c a(x) a(y)`, then `‖𝒳(Z₁,Z₂) - 𝒳(Y₁,Y₂)‖² ≤ (2ck)² · 54² (C_pr q J)³ N⁴` ((14.30), second part:
  "two column norms and the row-sum bound between them").
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9RemovalShift

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalSupport QD.Lib.M9RemovalWeighted

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The row of `P_x Z P_𝒜`: `‖P_x Z P_𝒜‖ ≤ ∑_{v ∈ 𝒜} ‖Z_{xv}‖`. -/
lemma norm_row_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (A : Finset (Fin 3 → ℤ)) :
    ‖orbProjSet M {x.1} * Z * orbProjSet M A‖ ≤ ∑ v : Λ, if v.1 ∈ A then ‖block Z x v‖ else 0 := by
  refine (norm_le_sum_blocks _).trans_eq ?_
  rw [sum_eq_single x]
  · refine sum_congr rfl fun v _ => ?_
    rw [block_mul_proj, block_proj_mul]
    by_cases hv : v.1 ∈ A <;> simp [hv]
  · intro u _ hu
    refine sum_eq_zero fun v _ => ?_
    have hu' : u.1 ∉ ({x.1} : Finset (Fin 3 → ℤ)) := by
      rw [mem_singleton]; exact fun h => hu (Subtype.ext h)
    rw [block_mul_proj, block_proj_mul]
    simp [hu']
  · simp

/-- The column of `P_𝒜 Z P_y`: `‖P_𝒜 Z P_y‖ ≤ ∑_{u ∈ 𝒜} ‖Z_{uy}‖`. -/
lemma norm_col_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (A : Finset (Fin 3 → ℤ)) :
    ‖orbProjSet M A * Z * orbProjSet M {y.1}‖ ≤ ∑ u : Λ, if u.1 ∈ A then ‖block Z u y‖ else 0 := by
  refine (norm_le_sum_blocks _).trans_eq ?_
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single y]
  · rw [block_mul_proj, block_proj_mul]
    by_cases hu : u.1 ∈ A <;> simp [hu]
  · intro v _ hv
    have hv' : v.1 ∉ ({y.1} : Finset (Fin 3 → ℤ)) := by
      rw [mem_singleton]; exact fun h => hv (Subtype.ext h)
    rw [block_mul_proj]
    simp [hv']
  · simp

/-- The block of a product through `Ψ = P_𝒜 Ψ P_𝒜`: `‖(ZΨZ')_{xy}‖ ≤ ‖P_x Z P_𝒜‖ ‖Ψ‖ ‖P_𝒜 Z' P_y‖`. -/
lemma norm_block_conj_le (Z Ψ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {A : Finset (Fin 3 → ℤ)}
    (hL : orbProjSet M A * Ψ = Ψ) (hR : Ψ * orbProjSet M A = Ψ) (x y : Λ) :
    ‖block (Z * Ψ * Z') x y‖ ≤
      ‖orbProjSet M {x.1} * Z * orbProjSet M A‖ * ‖Ψ‖ * ‖orbProjSet M A * Z' * orbProjSet M {y.1}‖ := by
  have e : block (Z * Ψ * Z') x y = block ((orbProjSet M {x.1} * Z * orbProjSet M A) * Ψ *
      (orbProjSet M A * Z' * orbProjSet M {y.1})) x y := by
    have e1 : (orbProjSet M {x.1} * Z * orbProjSet M A) * Ψ * (orbProjSet M A * Z' * orbProjSet M {y.1}) =
        orbProjSet M {x.1} * (Z * (orbProjSet M A * Ψ) * Z') * orbProjSet M {y.1} := by
      rw [← hR]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (orbProjSet M A) (orbProjSet M A), QD.Lib.OrbProfileTools.orbProjSet_mul_self]
    rw [e1, hL, block_mul_proj, block_proj_mul]
    simp
  rw [e]
  refine (QD.Lib.norm_block_le _ _ _).trans ?_
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

variable {Cpr q J : ℝ}

/-- The profile mass of `𝒜` seen from `x`: `a(x) = ∑_{u ∈ 𝒜} p_J(x,u)`. -/
noncomputable def mass (Cpr q J : ℝ) (A : Finset (Fin 3 → ℤ)) (x : Λ) : ℝ :=
  ∑ u : Λ, if u.1 ∈ A then profile Cpr q J x.1 u.1 else 0

/-- **The block of `ZΨZ'`**: `‖(ZΨZ')_{xy}‖ ≤ ‖Ψ‖ (K₁ a(x)) (K₂ a(y))`. -/
lemma norm_block_conj_mass_le {Z Ψ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {K₁ K₂ ψ : ℝ}
    (hL : orbProjSet M A * Ψ = Ψ) (hR : Ψ * orbProjSet M A = Ψ) (hψ : ‖Ψ‖ ≤ ψ)
    (hZ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₁ Z)
    (hZ' : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₂ Z') (x y : Λ) :
    ‖block (Z * Ψ * Z') x y‖ ≤ ψ * (K₁ * mass Cpr q J A x) * (K₂ * mass Cpr q J A y) := by
  have h1 : ‖orbProjSet M {x.1} * Z * orbProjSet M A‖ ≤ K₁ * mass Cpr q J A x := by
    refine (norm_row_le Z x A).trans ?_
    rw [mass, mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v.1 ∈ A <;> simp [hv, hZ x v]
  have h2 : ‖orbProjSet M A * Z' * orbProjSet M {y.1}‖ ≤ K₂ * mass Cpr q J A y := by
    refine (norm_col_le Z' y A).trans ?_
    rw [mass, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases hu : u.1 ∈ A
    · simp only [hu, ↓reduceIte]
      rw [QD.Lib.M9RemovalProfile.profile_symm]
      exact hZ' u y
    · simp [hu]
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  refine (norm_block_conj_le Z Ψ Z' hL hR x y).trans ?_
  calc ‖orbProjSet M {x.1} * Z * orbProjSet M A‖ * ‖Ψ‖ * ‖orbProjSet M A * Z' * orbProjSet M {y.1}‖
      ≤ K₁ * mass Cpr q J A x * ψ * (K₂ * mass Cpr q J A y) :=
        mul_le_mul (mul_le_mul h1 hψ (norm_nonneg _) ((norm_nonneg _).trans h1)) h2 (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans h1) hψ0)
    _ = ψ * (K₁ * mass Cpr q J A x) * (K₂ * mass Cpr q J A y) := by ring

/-- The power mean `(∑_{v ∈ S} t_v)⁴ ≤ |S|³ ∑_{v ∈ S} t_v⁴`. -/
lemma sum_pow_four_le {ι : Type*} (S : Finset ι) (t : ι → ℝ) :
    (∑ v ∈ S, t v) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ v ∈ S, t v ^ 4 := by
  have h1 : (∑ v ∈ S, t v) ^ 2 ≤ S.card * ∑ v ∈ S, t v ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) t
    simpa using this
  have h2 : (∑ v ∈ S, t v ^ 2) ^ 2 ≤ S.card * ∑ v ∈ S, t v ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun v => t v ^ 2)
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at this
    convert this using 3 with v
    ring
  have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc (∑ v ∈ S, t v) ^ 4 = ((∑ v ∈ S, t v) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ v ∈ S, t v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (S.card : ℝ) ^ 2 * (∑ v ∈ S, t v ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) ^ 2 * (S.card * ∑ v ∈ S, t v ^ 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (S.card : ℝ) ^ 3 * ∑ v ∈ S, t v ^ 4 := by ring

/-- `∑_x a(x)⁴ ≤ |𝒜|⁴ · 54 C_pr q J`. -/
lemma sum_mass_four_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL1 : 1 ≤ Cpr * q * J) (A : Finset (Fin 3 → ℤ)) :
    ∑ x : Λ, mass Cpr q J A x ^ 4 ≤ (A.card : ℝ) ^ 4 * (54 * (Cpr * q * J)) := by
  set S := univ.filter fun u : Λ => u.1 ∈ A with hS
  have hSc : (S.card : ℝ) ≤ A.card := by exact_mod_cast card_filter_mem_le A
  have hm : ∀ x : Λ, mass Cpr q J A x = ∑ u ∈ S, profile Cpr q J x.1 u.1 := fun x => by
    rw [mass, hS, sum_filter]
  have h1 : ∀ x : Λ, mass Cpr q J A x ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ u ∈ S, profile Cpr q J x.1 u.1 ^ 4 := fun x => by
    rw [hm]; exact sum_pow_four_le S _
  have h2 : ∑ x : Λ, ∑ u ∈ S, profile Cpr q J x.1 u.1 ^ 4 ≤ S.card * (54 * (Cpr * q * J)) := by
    rw [sum_comm]
    have := sum_le_sum fun (u : Λ) (_ : u ∈ S) => (show ∑ x : Λ, profile Cpr q J x.1 u.1 ^ 4 ≤ 54 * (Cpr * q * J) by
      simp_rw [QD.Lib.M9RemovalProfile.profile_symm _ u.1]
      exact QD.Lib.M9RemovalProfile.sum_profile_four_le hC hq hJ hL1 u.1)
    simpa using this
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc ∑ x : Λ, mass Cpr q J A x ^ 4 ≤ ∑ x : Λ, (S.card : ℝ) ^ 3 * ∑ u ∈ S, profile Cpr q J x.1 u.1 ^ 4 :=
        sum_le_sum fun x _ => h1 x
    _ = (S.card : ℝ) ^ 3 * ∑ x : Λ, ∑ u ∈ S, profile Cpr q J x.1 u.1 ^ 4 := by rw [mul_sum]
    _ ≤ (S.card : ℝ) ^ 3 * (S.card * (54 * (Cpr * q * J))) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hS0 3)
    _ = (S.card : ℝ) ^ 4 * (54 * (Cpr * q * J)) := by ring
    _ ≤ (A.card : ℝ) ^ 4 * (54 * (Cpr * q * J)) := by gcongr

/-- **The diagonal estimate** ((14.30), first part): `∑_x ‖(ZΨZ')_{xx}‖² ≤ (ψK₁K₂)² |𝒜|⁴ · 54 C_pr q J`. -/
lemma sum_diag_sq_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL1 : 1 ≤ Cpr * q * J)
    {Z Ψ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {K₁ K₂ ψ : ℝ}
    (hL : orbProjSet M A * Ψ = Ψ) (hR : Ψ * orbProjSet M A = Ψ) (hψ : ‖Ψ‖ ≤ ψ)
    (hZ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₁ Z)
    (hZ' : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₂ Z') :
    ∑ x : Λ, ‖block (Z * Ψ * Z') x x‖ ^ 2 ≤ (ψ * K₁ * K₂) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) := by
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  have hm0 : ∀ x : Λ, 0 ≤ mass Cpr q J A x := fun x => sum_nonneg fun u _ => by
    split_ifs
    · exact (QD.Lib.M9RemovalProfile.profile_pos (by nlinarith) _ _).le
    · exact le_rfl
  have h1 : ∀ x : Λ, ‖block (Z * Ψ * Z') x x‖ ^ 2 ≤ (ψ * K₁ * K₂) ^ 2 * mass Cpr q J A x ^ 4 := fun x => by
    have := norm_block_conj_mass_le hL hR hψ hZ hZ' x x
    have e : ψ * (K₁ * mass Cpr q J A x) * (K₂ * mass Cpr q J A x) = ψ * K₁ * K₂ * mass Cpr q J A x ^ 2 := by ring
    rw [e] at this
    calc ‖block (Z * Ψ * Z') x x‖ ^ 2 ≤ (ψ * K₁ * K₂ * mass Cpr q J A x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = (ψ * K₁ * K₂) ^ 2 * mass Cpr q J A x ^ 4 := by ring
  calc ∑ x : Λ, ‖block (Z * Ψ * Z') x x‖ ^ 2 ≤ ∑ x : Λ, (ψ * K₁ * K₂) ^ 2 * mass Cpr q J A x ^ 4 :=
        sum_le_sum fun x _ => h1 x
    _ = (ψ * K₁ * K₂) ^ 2 * ∑ x : Λ, mass Cpr q J A x ^ 4 := by rw [mul_sum]
    _ ≤ (ψ * K₁ * K₂) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) :=
        mul_le_mul_of_nonneg_left (sum_mass_four_le hC hq hJ hL1 A) (sq_nonneg _)

/-- `𝒳` is bilinear: `𝒳(Z₁,Z₂) - 𝒳(Y₁,Y₂) = 𝒳(Z₁ - Y₁, Z₂) + 𝒳(Y₁, Z₂ - Y₂)`. -/
lemma twoRes_sub_twoRes (Z₁ Z₂ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes Z₁ Z₂ - twoRes Y₁ Y₂ = twoRes (Z₁ - Y₁) Z₂ + twoRes Y₁ (Z₂ - Y₂) := by
  ext x y
  simp only [twoRes, Matrix.sub_apply, Matrix.add_apply, ← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- **The two-resolvent estimate** ((14.30), second part). -/
lemma norm_twoRes_sub_sq_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL1 : 1 ≤ Cpr * q * J)
    {Z₁ Z₂ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (h1 : ∀ x y, ‖block (Z₁ - Y₁) x y‖ ≤ c * mass Cpr q J A x * mass Cpr q J A y)
    (h2 : ∀ x y, ‖block (Z₂ - Y₂) y x‖ ≤ c * mass Cpr q J A x * mass Cpr q J A y)
    (h3 : ∀ x y, ‖block Z₂ y x‖ ≤ k * profile Cpr q J x.1 y.1)
    (h4 : ∀ x y, ‖block Y₁ x y‖ ≤ k * profile Cpr q J x.1 y.1) :
    ‖twoRes Z₁ Z₂ - twoRes Y₁ Y₂‖ ^ 2 ≤ (2 * c * k) ^ 2 * (54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 *
      (54 * (Cpr * q * J)))) := by
  set a := mass Cpr q J A with ha
  set p := fun x y : Λ => profile Cpr q J x.1 y.1 with hp
  have hm0 : ∀ x : Λ, 0 ≤ a x := fun x => sum_nonneg fun u _ => by
    split_ifs
    · exact (QD.Lib.M9RemovalProfile.profile_pos (by nlinarith) _ _).le
    · exact le_rfl
  have hp0 : ∀ x y : Λ, 0 ≤ p x y := fun x y => (QD.Lib.M9RemovalProfile.profile_pos (by nlinarith) _ _).le
  have hent : ∀ x y, ‖(twoRes Z₁ Z₂ - twoRes Y₁ Y₂) x y‖ ≤ 2 * c * k * (a x * a y * p x y) := by
    intro x y
    rw [twoRes_sub_twoRes, Matrix.add_apply]
    refine (norm_add_le _ _).trans ?_
    have e1 := (norm_twoRes_apply_le (Z₁ - Y₁) Z₂ x y).trans
      (mul_le_mul (h1 x y) (h3 x y) (norm_nonneg _) (mul_nonneg (mul_nonneg hc (hm0 x)) (hm0 y)))
    have e2 := (norm_twoRes_apply_le Y₁ (Z₂ - Y₂) x y).trans
      (mul_le_mul (h4 x y) (h2 x y) (norm_nonneg _) (mul_nonneg hk (hp0 x y)))
    have e3 : c * a x * a y * (k * p x y) + k * p x y * (c * a x * a y) = 2 * c * k * (a x * a y * p x y) := by ring
    linarith
  have hsum : ∑ x : Λ, ∑ y : Λ, (a x * a y * p x y) ^ 2 ≤
      54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) := by
    have hrow : ∀ x : Λ, ∑ y : Λ, p x y ^ 2 ≤ 54 * (Cpr * q * J) ^ 2 := fun x =>
      QD.Lib.M9RemovalProfile.sum_profile_sq_le hC hq hJ hL1 x.1
    have hbd : ∀ x y : Λ, (a x * a y * p x y) ^ 2 ≤ (a x ^ 4 * p x y ^ 2 + a y ^ 4 * p y x ^ 2) / 2 := by
      intro x y
      have hs : p y x = p x y := QD.Lib.M9RemovalProfile.profile_symm _ _
      rw [hs]
      nlinarith [sq_nonneg (a x ^ 2 - a y ^ 2), sq_nonneg (p x y)]
    have hA : ∑ x : Λ, ∑ y : Λ, a x ^ 4 * p x y ^ 2 ≤
        54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) := by
      calc ∑ x : Λ, ∑ y : Λ, a x ^ 4 * p x y ^ 2 = ∑ x : Λ, a x ^ 4 * ∑ y : Λ, p x y ^ 2 := by
            simp_rw [mul_sum]
        _ ≤ ∑ x : Λ, a x ^ 4 * (54 * (Cpr * q * J) ^ 2) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (pow_nonneg (hm0 x) 4)
        _ = 54 * (Cpr * q * J) ^ 2 * ∑ x : Λ, a x ^ 4 := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ ≤ 54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) :=
            mul_le_mul_of_nonneg_left (sum_mass_four_le hC hq hJ hL1 A) (by positivity)
    have hB : ∑ x : Λ, ∑ y : Λ, a y ^ 4 * p y x ^ 2 = ∑ x : Λ, ∑ y : Λ, a x ^ 4 * p x y ^ 2 := sum_comm
    calc ∑ x : Λ, ∑ y : Λ, (a x * a y * p x y) ^ 2
        ≤ ∑ x : Λ, ∑ y : Λ, (a x ^ 4 * p x y ^ 2 + a y ^ 4 * p y x ^ 2) / 2 :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hbd x y
      _ = ((∑ x : Λ, ∑ y : Λ, a x ^ 4 * p x y ^ 2) + ∑ x : Λ, ∑ y : Λ, a y ^ 4 * p y x ^ 2) / 2 := by
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun x _ => by rw [← sum_add_distrib, sum_div]
      _ ≤ 54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) := by rw [hB]; linarith
  refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans ?_
  calc ∑ x : Λ, ∑ y : Λ, ‖(twoRes Z₁ Z₂ - twoRes Y₁ Y₂) x y‖ ^ 2
      ≤ ∑ x : Λ, ∑ y : Λ, (2 * c * k) ^ 2 * (a x * a y * p x y) ^ 2 := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hent x y) 2
    _ = (2 * c * k) ^ 2 * ∑ x : Λ, ∑ y : Λ, (a x * a y * p x y) ^ 2 := by simp_rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

/-- **The weighted bound of `ZΨZ'`** ("the longest of the three distances", proof of Lemma 14.17): with `p_J(x,u)p_J(u,y) ≤
C p_J(x,y)(p_J(x,u) + p_J(u,y))`, `Ψ = P_𝒜 Ψ P_𝒜` and weighted bounds `K₁, K₂, K₃` of `Z, Ψ, Z'`, the product has weighted bound
`2C|𝒜| (2C|𝒜| K₁K₂) K₃`. -/
lemma conj_profBound (hC : 0 < Cpr) (hq : 0 < q) (hJ : 0 < J) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hprod : ∀ x u y : Λ, profile Cpr q J x.1 u.1 * profile Cpr q J u.1 y.1 ≤
      Cp * profile Cpr q J x.1 y.1 * (profile Cpr q J x.1 u.1 + profile Cpr q J u.1 y.1))
    {Z Ψ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {K₁ K₂ K₃ : ℝ}
    (hL : orbProjSet M A * Ψ = Ψ) (hR : Ψ * orbProjSet M A = Ψ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hZ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₁ Z)
    (hΨ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₂ Ψ)
    (hZ' : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K₃ Z') :
    ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1)
      (2 * Cp * A.card * (2 * Cp * A.card * K₁ * K₂) * K₃) (Z * Ψ * Z') := by
  have hP0 : ∀ u v : Λ, 0 ≤ profile Cpr q J u.1 v.1 := fun u v =>
    (QD.Lib.M9RemovalProfile.profile_pos (by positivity) _ _).le
  have hP1 : ∀ u v : Fin 3 → ℤ, profile Cpr q J u v ≤ 1 := fun u v =>
    QD.Lib.ProfileBounds.profile_le_one hC.le hq.le hJ.le u v
  have hi : ∀ u : Λ, ‖indicator A u‖ = if u.1 ∈ A then 1 else 0 := fun u => by
    by_cases h : u.1 ∈ A <;> simp [indicator, h]
  have hsum : ∀ f : Λ → ℝ, (∀ u, 0 ≤ f u) → (∀ u, f u ≤ 1) → ∑ u, f u * ‖indicator A u‖ ≤ A.card := by
    intro f hf0 hf1
    calc ∑ u, f u * ‖indicator A u‖ ≤ ∑ u : Λ, if u.1 ∈ A then (1 : ℝ) else 0 := by
          refine sum_le_sum fun u _ => ?_
          rw [hi]
          split_ifs
          · rw [mul_one]; exact hf1 u
          · rw [mul_zero]
      _ = ((univ.filter fun u : Λ => u.1 ∈ A).card : ℝ) := by rw [sum_boole]
      _ ≤ A.card := by exact_mod_cast card_filter_mem_le A
  have hrow : ∀ x : Λ, ∑ u, profile Cpr q J x.1 u.1 * ‖indicator A u‖ ≤ A.card := fun x =>
    hsum _ (fun u => hP0 x u) (fun u => hP1 _ _)
  have hcol : ∀ y : Λ, ∑ u, profile Cpr q J u.1 y.1 * ‖indicator A u‖ ≤ A.card := fun y =>
    hsum _ (fun u => hP0 u y) (fun u => hP1 _ _)
  have hD : (orbProjSet M A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbDiag (indicator A) := rfl
  have e : Z * Ψ * Z' = Z * orbDiag (indicator A) * Ψ * orbDiag (indicator A) * Z' := by
    rw [← hD]
    calc Z * Ψ * Z' = Z * (orbProjSet M A * Ψ) * orbProjSet M A * Z' := by
          rw [hL, Matrix.mul_assoc Z Ψ (orbProjSet M A), hR]
      _ = Z * orbProjSet M A * Ψ * orbProjSet M A * Z' := by simp only [Matrix.mul_assoc]
  rw [e]
  have h1 := ProfBound.mul_diag hP0 hprod hrow hcol hK₁ hK₂ hZ hΨ
  exact ProfBound.mul_diag hP0 hprod hrow hcol (by positivity) hK₃ h1 hZ'

/-- **Closeness of two-resolvent matrices**: weighted bounds `‖(G₁ - G')_{xy}‖, ‖(G₂ - G')_{xy}‖ ≤ a p_J`, `‖G'_{xy}‖ ≤ k p_J`,
`‖G₂_{xy}‖ ≤ k₂ p_J` give `‖𝒳(G₁, G₂) - 𝒳(G', G')‖ ≤ (a k₂ + k a) · 54 (C_pr q J)²` (Schur's test on `p_J²`). -/
lemma norm_twoRes_close_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL1 : 1 ≤ Cpr * q * J)
    {G₁ G₂ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a k k₂ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hk₂ : 0 ≤ k₂)
    (h1 : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) a (G₁ - G'))
    (h2 : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) a (G₂ - G'))
    (h3 : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) k G')
    (h4 : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) k₂ G₂) :
    ‖twoRes G₁ G₂ - twoRes G' G'‖ ≤ (a * k₂ + k * a) * (54 * (Cpr * q * J) ^ 2) := by
  have hs : ∀ x y : Fin 3 → ℤ, profile Cpr q J x y * profile Cpr q J y x = M6.sqProfile Cpr q J x y := fun x y => by
    rw [QD.Lib.M9RemovalProfile.profile_symm y x, QD.Lib.Profile.profile_mul_self hC hq hJ]
  refine QD.Lib.SqProfileSum.matOpNorm_le_of_sqProfile hL1 (by linarith)
    (add_nonneg (mul_nonneg ha hk₂) (mul_nonneg hk ha)) _ fun x y => ?_
  rw [twoRes_sub_twoRes, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have e1 := (norm_twoRes_apply_le (G₁ - G') G₂ x y).trans
    (mul_le_mul (h1 x y) (h4 y x) (norm_nonneg _) (mul_nonneg ha
      (QD.Lib.M9RemovalProfile.profile_pos (by nlinarith) _ _).le))
  have e2 := (norm_twoRes_apply_le G' (G₂ - G') x y).trans
    (mul_le_mul (h3 x y) (h2 y x) (norm_nonneg _) (mul_nonneg hk
      (QD.Lib.M9RemovalProfile.profile_pos (by nlinarith) _ _).le))
  have e3 := hs x.1 y.1
  have : a * profile Cpr q J x.1 y.1 * (k₂ * profile Cpr q J y.1 x.1) +
      k * profile Cpr q J x.1 y.1 * (a * profile Cpr q J y.1 x.1) =
      (a * k₂ + k * a) * M6.sqProfile Cpr q J x.1 y.1 := by rw [← e3]; ring
  linarith

end QD.Lib.M9RemovalShift
