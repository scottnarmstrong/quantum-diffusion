module

public import QD.Lib.BlockSum
public import QD.Lib.DiagonalForms
public import QD.Lib.BlockNorm
public import QD.Lib.Walk
public import QD.Defs.M1.Walk
public import QD.Defs.Model.Semicircle

/-!
# Library: block tools for removing a correction (proof of Lemma 14.17)

The fibre inclusions `Jₓ : ℂ^M → ℓ²(σ; ℂ^M)`, `Z_{xy} = Jₓ* Z J_y`; a matrix is bounded by the sum of the norms of its blocks
(also after compression by a site projection); a normalized trace and an entry of `𝒳(Z, Z')` are bounded by products of block norms
("The normalized orbital trace is bounded by the product of block norms" ).
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9RemovalBlocks

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The inclusion `Jₓ` of the fibre at the site `x`. -/
def fib (M : ℕ) (x : σ) : Matrix (σ × Fin M) (Fin M) ℂ :=
  Matrix.of fun p a => if p = (x, a) then 1 else 0

/-- `Jₓ* Jₓ = 1`. -/
lemma fib_conjTranspose_mul_self (x : σ) : (fib M x)ᴴ * fib M x = 1 := by
  ext a b
  simp [fib, Matrix.mul_apply, Matrix.one_apply, apply_ite, eq_comm]

/-- The fibre inclusion has norm at most one. -/
lemma norm_fib_le (x : σ) : ‖fib M x‖ ≤ 1 := by
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (fib M x)
  rw [fib_conjTranspose_mul_self] at h2
  have h3 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (fib M x)]

/-- The adjoint of a fibre inclusion has norm at most one. -/
lemma norm_fib_conjTranspose_le (x : σ) : ‖(fib M x)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_fib_le x

/-- `(Jₓ* Z)_{a,q} = Z_{(x,a),q}`. -/
lemma fib_conjTranspose_mul_apply {l : Type*} (x : σ) (Z : Matrix (σ × Fin M) l ℂ) (a : Fin M) (q : l) :
    ((fib M x)ᴴ * Z) a q = Z (x, a) q := by
  simp [fib, Matrix.mul_apply, apply_ite (starRingEnd ℂ)]

/-- `(Z J_y)_{p,b} = Z_{p,(y,b)}`. -/
lemma mul_fib_apply {l : Type*} (y : σ) (Z : Matrix l (σ × Fin M) ℂ) (p : l) (b : Fin M) :
    (Z * fib M y) p b = Z p (y, b) := by
  simp [fib, Matrix.mul_apply]

/-- `Z_{xy} = Jₓ* Z J_y`. -/
lemma block_eq (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : block Z x y = (fib M x)ᴴ * Z * fib M y := by
  ext a b
  rw [mul_fib_apply, fib_conjTranspose_mul_apply]
  rfl

/-- `Jₓ B J_y*` has norm at most `‖B‖`. -/
lemma norm_fib_mul_mul_le (x y : σ) (B : Matrix (Fin M) (Fin M) ℂ) : ‖fib M x * B * (fib M y)ᴴ‖ ≤ ‖B‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  have h1 := norm_fib_le (M := M) x
  have h2 := norm_fib_conjTranspose_le (M := M) y
  calc ‖fib M x‖ * ‖B‖ * ‖(fib M y)ᴴ‖ ≤ 1 * ‖B‖ * 1 := by gcongr
    _ = ‖B‖ := by ring

omit [Fintype σ] in
/-- `(Jₓ B J_y*)_{p,q} = [p.1 = x][q.1 = y] B_{p.2,q.2}`. -/
lemma fib_mul_mul_apply (x y : σ) (B : Matrix (Fin M) (Fin M) ℂ) (p q : σ × Fin M) :
    (fib M x * B * (fib M y)ᴴ) p q = if p.1 = x ∧ q.1 = y then B p.2 q.2 else 0 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Matrix.mul_apply, fib, Matrix.conjTranspose_apply, Matrix.of_apply, Prod.mk.injEq]
  by_cases hp : p1 = x <;> by_cases hq : q1 = y <;> simp [hp, hq, apply_ite (starRingEnd ℂ)]

/-- The block decomposition `Z = ∑_{u,v} J_u Z_{uv} J_v*`. -/
lemma eq_sum_blocks (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    Z = ∑ u, ∑ v, fib M u * block Z u v * (fib M v)ᴴ := by
  ext p q
  simp only [Matrix.sum_apply, fib_mul_mul_apply]
  rw [Finset.sum_eq_single p.1 (fun u _ hu => by simp [Ne.symm hu]) (by simp),
    Finset.sum_eq_single q.1 (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp [block]

/-- A matrix is bounded by the sum of the norms of its blocks. -/
lemma norm_le_sum_blocks (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) : ‖Z‖ ≤ ∑ u, ∑ v, ‖block Z u v‖ := by
  conv_lhs => rw [eq_sum_blocks Z]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_))
  exact norm_fib_mul_mul_le u v _

omit [Fintype σ] [DecidableEq σ] in
/-- The block of a conjugate transpose. -/
lemma block_conjTranspose (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : block Zᴴ x y = (block Z y x)ᴴ := by
  ext a b
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- A block of the conjugate transpose has the norm of the transposed block. -/
lemma norm_block_conjTranspose (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖block Zᴴ x y‖ = ‖block Z y x‖ := by
  rw [block_conjTranspose, Matrix.l2_opNorm_conjTranspose]

omit [Fintype σ] [DecidableEq σ] in
/-- The block of a difference. -/
lemma block_sub (Y Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : block (Y - Z) x y = block Y x y - block Z x y := by
  ext a b
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The block of a sum. -/
lemma block_add (Y Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : block (Y + Z) x y = block Y x y + block Z x y := by
  ext a b
  rfl

/-- `‖M⁻¹ Tr C‖ ≤ ‖C‖` for an `M × M` matrix. -/
lemma norm_normTrace_le (C : Matrix (Fin M) (Fin M) ℂ) : ‖(M : ℂ)⁻¹ * ∑ a, C a a‖ ≤ ‖C‖ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h : ‖∑ a, C a a‖ ≤ M * ‖C‖ := by
    refine (norm_sum_le _ _).trans ?_
    have := sum_le_sum fun (a : Fin M) (_ : a ∈ univ) => QD.Lib.Walk.norm_entry_le_norm C a a
    simpa using this
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hM']
  exact h

omit [Fintype σ] [DecidableEq σ] in
/-- A normalized trace is bounded by the norm of the block. -/
lemma norm_siteTrace_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) : ‖siteTrace Z x‖ ≤ ‖block Z x x‖ :=
  norm_normTrace_le (block Z x x)

omit [Fintype σ] [DecidableEq σ] in
/-- An entry of `𝒳(Z, Z')` is bounded by the product of the block norms: `|𝒳(Z, Z')_{xy}| ≤ ‖Z_{xy}‖ ‖Z'_{yx}‖`. -/
lemma norm_twoRes_apply_le (Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖twoRes Z Z' x y‖ ≤ ‖block Z x y‖ * ‖block Z' y x‖ := by
  have e : twoRes Z Z' x y = (M : ℂ)⁻¹ * ∑ a, (block Z x y * block Z' y x) a a := by
    simp only [twoRes, Matrix.mul_apply, block]
  rw [e]
  exact (norm_normTrace_le _).trans (Matrix.l2_opNorm_mul _ _)

end QD.Lib.M9RemovalBlocks
