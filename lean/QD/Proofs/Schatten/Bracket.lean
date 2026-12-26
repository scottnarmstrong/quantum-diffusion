module

public import QD.Proofs.Schatten.Concat
public import QD.Lib.ResolventDrift
public import QD.Lib.Eigenbasis
public import QD.Lib.Resolvent
public import QD.Defs.M2.Displacement
public import QD.Lib.BlockTools
public import QD.Lib.Split

/-!
# One split of the noise: the bracket in the Loewner order, and the duality bound

Step 1 of the proof of Lemma 8.18: for a split `X V_ι Y` of the noise, (6.18) bounds
`∑_ι X V_ι Y Y^* V_ι^* X^*` by `C w X W X^*` when the site traces of `Y Y^*` are at most `w` times the weight; the row and column
norms follow. Step 4: the duality bound for `∑_ι (Re Tr Γ^* B_ι)²` through the nuclear norm and the rank-one
bracket.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ι : Type} [Fintype ι]

/-- The real normalized site trace of `Y Y^*`. -/
noncomputable def rST (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ q, ‖Y (y, a) q‖ ^ 2

lemma siteTraces_mul_conjTranspose (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    siteTraces (Y * Yᴴ) y = (rST Y y : ℂ) := by
  simp only [siteTraces, siteTrace, rST, mul_apply, conjTranspose_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj]
  norm_cast

/-- The weight `W^{1/2}` as an orbital diagonal matrix. -/
noncomputable def whalf (Wf : Λ → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbDiag (fun x => ((√(Wf x) : ℝ) : ℂ))

lemma whalf_conjTranspose (Wf : Λ → ℝ) : (whalf (M := M) Wf)ᴴ = whalf Wf := by
  rw [whalf, orbDiag, diagonal_conjTranspose]
  congr 1
  funext p
  simp

lemma whalf_mul_whalf (Wf : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x) :
    whalf (M := M) Wf * whalf Wf = orbDiag (fun x => (Wf x : ℂ)) := by
  simp only [whalf, orbDiag, diagonal_mul_diagonal]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hW p.1)]

lemma posSemidef_orbDiag_sub {f g : Λ → ℝ} (h : ∀ x, f x ≤ g x) :
    (orbDiag (M := M) (fun x => (g x : ℂ)) - orbDiag (fun x => (f x : ℂ))).PosSemidef := by
  rw [orbDiag, orbDiag, diagonal_sub]
  refine PosSemidef.diagonal ?_
  intro p
  change (0 : ℂ) ≤ (g p.1 : ℂ) - (f p.1 : ℂ)
  rw [← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.2 (h p.1)

lemma cplx_mulVec_ofReal (S : Matrix Λ Λ ℝ) (r : Λ → ℝ) (x : Λ) :
    (cplx S *ᵥ fun y => (r y : ℂ)) x = ((∑ y, S x y * r y : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, cplx, map_apply]
  push_cast
  rfl

/-- **One split, Loewner form** (proof of Lemma 8.18). -/
lemma loewner_split (S : Matrix Λ Λ ℝ) (Wf : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Cb w : ℝ} (hCb : 0 ≤ Cb) (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((Cb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ i, V i * Z * (V i)ᴴ).PosSemidef)
    (hw : ∀ x, ∑ y, S x y * rST Y y ≤ w * Wf x) :
    (((Cb * w : ℝ) : ℂ) • ((X * whalf Wf) * (X * whalf Wf)ᴴ) -
      ∑ i, (X * V i * Y) * (X * V i * Y)ᴴ).PosSemidef := by
  have h1 := hbr (Y * Yᴴ) (posSemidef_self_mul_conjTranspose Y)
  have hst : cplx S *ᵥ siteTraces (Y * Yᴴ) = fun x => ((∑ y, S x y * rST Y y : ℝ) : ℂ) := by
    funext x
    have e : siteTraces (Y * Yᴴ) = fun y => (rST Y y : ℂ) := funext (siteTraces_mul_conjTranspose Y)
    rw [e, cplx_mulVec_ofReal]
  rw [hst] at h1
  have h2 : (((Cb : ℝ) : ℂ) • (orbDiag (M := M) (fun x => ((w * Wf x : ℝ) : ℂ)) -
      orbDiag (fun x => ((∑ y, S x y * rST Y y : ℝ) : ℂ)))).PosSemidef :=
    (posSemidef_orbDiag_sub hw).smul (by exact_mod_cast hCb)
  have h3 := (h2.add h1).mul_mul_conjTranspose_same X
  convert h3 using 1
  have hww : whalf (M := M) Wf * (whalf Wf)ᴴ = orbDiag (fun x => (Wf x : ℂ)) := by
    rw [whalf_conjTranspose, whalf_mul_whalf Wf hW]
  have hwd : orbDiag (M := M) (fun x => ((w * Wf x : ℝ) : ℂ)) = (w : ℂ) • orbDiag (fun x => (Wf x : ℂ)) := by
    rw [orbDiag, orbDiag, ← diagonal_smul]
    congr 1
    funext p
    simp
  rw [smul_sub, sub_add_sub_cancel, hwd, smul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · rw [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, ← hww]
    push_cast
    simp only [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **One split, row norm** (proof of Lemma 8.18). -/
lemma rnorm_split_le [DecidableEq ι] (S : Matrix Λ Λ ℝ) (Wf : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Cb w q : ℝ} (hCb : 0 ≤ Cb) (hw0 : 0 ≤ w) (hq : 0 < q)
    (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((Cb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ i, V i * Z * (V i)ᴴ).PosSemidef)
    (hw : ∀ x, ∑ y, S x y * rST Y y ≤ w * Wf x) :
    rnorm q (fun i => X * V i * Y) ≤ √(Cb * w) * schattenNorm (2 * q) (X * whalf Wf) :=
  rnorm_le_of_loewner hq (mul_nonneg hCb hw0) (loewner_split S Wf hW V hCb X Y hbr hw)

/-- **One split, column norm** (proof of Lemma 8.18), from the bracket with the adjoint order
reversed. -/
lemma cnorm_split_le [DecidableEq ι] (S : Matrix Λ Λ ℝ) (Wf : Λ → ℝ) (hW : ∀ x, 0 ≤ Wf x)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Cb w q : ℝ} (hCb : 0 ≤ Cb) (hw0 : 0 ≤ w) (hq : 0 < q)
    (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((Cb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ i, (V i)ᴴ * Z * V i).PosSemidef)
    (hw : ∀ x, ∑ y, S x y * rST Xᴴ y ≤ w * Wf x) :
    cnorm q (fun i => X * V i * Y) ≤ √(Cb * w) * schattenNorm (2 * q) (whalf Wf * Y) := by
  have hbr' : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((Cb : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ i, (V i)ᴴ * Z * ((V i)ᴴ)ᴴ).PosSemidef := by
    intro Z hZ
    simpa only [conjTranspose_conjTranspose] using hbr Z hZ
  have key := rnorm_split_le S Wf hW (fun i => (V i)ᴴ) hCb hw0 hq Yᴴ Xᴴ hbr' hw
  have e1 : (fun i => (X * V i * Y)ᴴ) = fun i => Yᴴ * (V i)ᴴ * Xᴴ := by
    funext i
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have e2 : Yᴴ * whalf Wf = (whalf Wf * Y)ᴴ := by rw [conjTranspose_mul, whalf_conjTranspose]
  rw [e2, schattenNorm_conjTranspose (by positivity)] at key
  rw [cnorm_eq_rnorm hq, e1]
  exact key

/-! ### Site traces of displaced factors -/

lemma displacementMonomial_sq_swap (j : Fin 3 → ℕ) (x y : Fin 3 → ℤ) :
    ((displacementMonomial j (y - x) : ℝ)) ^ 2 = ((displacementMonomial j (x - y) : ℝ)) ^ 2 := by
  have e : y - x = -(x - y) := by abel
  rw [e, QD.Lib.displacementMonomial_neg]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

lemma norm_sq_displace (γ : ℕ → ℝ) (j : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p r : Λ × Fin M) :
    ‖orbDisplaceNorm γ j A p r‖ ^ 2 =
      ((displacementMonomial j (p.1.1 - r.1.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 * ‖A p r‖ ^ 2 := by
  rw [QD.Lib.orbDisplaceNorm_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_intCast,
    Real.norm_eq_abs, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs, div_eq_mul_inv]
  ring

lemma rST_right_le (γ : ℕ → ℝ) (j : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Wf : Λ → ℝ)
    (hW : ∀ x, 0 ≤ Wf x) (Q : Finset (Fin 3 → ℤ)) (y : Λ) :
    rST (orbDisplaceNorm γ j A * whalf Wf * orbProjSet M Q) y ≤
      ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
        (twoRes A Aᴴ y x).re := by
  set Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDisplaceNorm γ j A * whalf Wf * orbProjSet M Q with hY
  set c : Λ → ℝ := fun x => Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2)
  have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hent : ∀ (a : Fin M) (x : Λ) (b : Fin M),
      ‖Y (y, a) (x, b)‖ ^ 2 ≤ c x * ‖A (y, a) (x, b)‖ ^ 2 := by
    intro a x b
    have e : Y (y, a) (x, b) =
        orbDisplaceNorm γ j A (y, a) (x, b) * ((√(Wf x) : ℝ) : ℂ) * (if x.1 ∈ Q then 1 else 0) := by
      simp only [hY, whalf, orbDiag, orbProjSet, mul_diagonal]
    rw [e, norm_mul, norm_mul, mul_pow, mul_pow, norm_sq_displace, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hW x), displacementMonomial_sq_swap]
    have h1 : ‖(if x.1 ∈ Q then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by split_ifs <;> simp
    have h2 : 0 ≤ ((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 *
        ‖A (y, a) (x, b)‖ ^ 2 * Wf x := by
      have := hW x
      positivity
    calc ((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 * ‖A (y, a) (x, b)‖ ^ 2 *
          Wf x * ‖(if x.1 ∈ Q then (1 : ℂ) else 0)‖ ^ 2
        ≤ ((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 * ‖A (y, a) (x, b)‖ ^ 2 *
          Wf x * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = c x * ‖A (y, a) (x, b)‖ ^ 2 := by simp only [c]; ring
  have hre : ∀ x, (twoRes A Aᴴ y x).re = (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖A (y, a) (x, b)‖ ^ 2 := by
    intro x
    rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  calc rST Y y
      = (M : ℝ)⁻¹ * ∑ a, ∑ x, ∑ b, ‖Y (y, a) (x, b)‖ ^ 2 := by
        simp only [rST, Fintype.sum_prod_type]
    _ ≤ (M : ℝ)⁻¹ * ∑ a, ∑ x, ∑ b, c x * ‖A (y, a) (x, b)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun b _ => hent a x b) hM
    _ = ∑ x, c x * (twoRes A Aᴴ y x).re := by
        simp only [hre, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring

lemma rST_left_le (γ : ℕ → ℝ) (j : Fin 3 → ℕ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Wf : Λ → ℝ)
    (hW : ∀ x, 0 ≤ Wf x) (Q : Finset (Fin 3 → ℤ)) (y : Λ) :
    rST (orbProjSet M Q * whalf Wf * orbDisplaceNorm γ j A)ᴴ y ≤
      ∑ x, Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2) *
        (twoRes A Aᴴ x y).re := by
  set Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (orbProjSet M Q * whalf Wf * orbDisplaceNorm γ j A)ᴴ with hY
  set c : Λ → ℝ := fun x => Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2)
  have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hent : ∀ (a : Fin M) (x : Λ) (b : Fin M),
      ‖Y (y, a) (x, b)‖ ^ 2 ≤ c x * ‖A (x, b) (y, a)‖ ^ 2 := by
    intro a x b
    have e : Y (y, a) (x, b) =
        star ((if x.1 ∈ Q then 1 else 0) * ((√(Wf x) : ℝ) : ℂ) * orbDisplaceNorm γ j A (x, b) (y, a)) := by
      simp only [hY, conjTranspose_apply, whalf, orbDiag, orbProjSet, diagonal_mul, diagonal_mul_diagonal]
    rw [e, norm_star, norm_mul, norm_mul, mul_pow, mul_pow, norm_sq_displace, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hW x)]
    have h1 : ‖(if x.1 ∈ Q then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by split_ifs <;> simp
    have h2 : 0 ≤ Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 *
        ‖A (x, b) (y, a)‖ ^ 2) := by
      have := hW x
      positivity
    calc ‖(if x.1 ∈ Q then (1 : ℂ) else 0)‖ ^ 2 * Wf x *
          (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 * ‖A (x, b) (y, a)‖ ^ 2)
        ≤ 1 * (Wf x * (((displacementMonomial j (x.1 - y.1) : ℝ)) ^ 2 / γ (multiIndexAbs j) ^ 2 *
          ‖A (x, b) (y, a)‖ ^ 2)) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 h2
      _ = c x * ‖A (x, b) (y, a)‖ ^ 2 := by simp only [c]; ring
  have hre : ∀ x, (twoRes A Aᴴ x y).re = (M : ℝ)⁻¹ * ∑ b, ∑ a, ‖A (x, b) (y, a)‖ ^ 2 := by
    intro x
    rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  calc rST Y y
      = (M : ℝ)⁻¹ * ∑ a, ∑ x, ∑ b, ‖Y (y, a) (x, b)‖ ^ 2 := by
        simp only [rST, Fintype.sum_prod_type]
    _ ≤ (M : ℝ)⁻¹ * ∑ a, ∑ x, ∑ b, c x * ‖A (x, b) (y, a)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun b _ => hent a x b) hM
    _ = ∑ x, c x * (twoRes A Aᴴ x y).re := by
        simp only [hre, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring

/-! ### The duality bound and the rank-one bracket (Step 4) -/

/-- `(∑_ι (Re Tr Γ^* B_ι)²)^{1/2} ≤ ‖Γ‖₁ K` when `(∑_ι |u^* B_ι v|²)^{1/2} ≤ K ‖u‖ ‖v‖` (proof of Lemma
8.18). -/
lemma sqrt_sum_sq_re_trace_le {n : Type} [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt)
    (Γ : Matrix n n ℂ) (B : ι → Matrix n n ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u v : n → ℂ, √(∑ i, ‖star u ⬝ᵥ (B i *ᵥ v)‖ ^ 2) ≤ K * QD.Lib.nv u * QD.Lib.nv v) :
    √(∑ i, ((Γᴴ * B i).trace.re) ^ 2) ≤ schattenNorm 1 Γ * K := by
  classical
  set a : ι → ℝ := fun i => (Γᴴ * B i).trace.re with ha
  set A := √(∑ i, a i ^ 2) with hA
  set X : Matrix n n ℂ := ∑ i, (a i : ℂ) • B i with hX
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hXn : ‖X‖ ≤ A * K := by
    refine QD.Lib.norm_le_of_dot (mul_nonneg hA0 hK) fun u v => ?_
    have e : star u ⬝ᵥ (X *ᵥ v) = ∑ i, (a i : ℂ) * (star u ⬝ᵥ (B i *ᵥ v)) := by
      simp only [hX, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h u v) hA0
  have hsq : A ^ 2 = (Γᴴ * X).trace.re := by
    rw [hA, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hX, Matrix.mul_sum, trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, sq]
  have htr : (Γᴴ * X).trace.re ≤ schattenNorm 1 Γ * ‖X‖ := by
    refine (Complex.re_le_norm _).trans ?_
    have := (hSI n n n).2.2.2.2.1 Γᴴ X
    rwa [schattenNorm_conjTranspose one_ne_zero] at this
  have hΓ : 0 ≤ schattenNorm 1 Γ := schattenNorm_nonneg _ _
  have key : A ^ 2 ≤ schattenNorm 1 Γ * K * A := by
    rw [hsq]
    refine htr.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hXn hΓ]
  rcases hA0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by nlinarith) hpos
  · rw [← hzero]
    exact mul_nonneg hΓ hK

/-- The rank-one bracket for a split `X U_ι Y` (proof of Lemma 8.18). -/
lemma sum_triple_dot_le (S : Matrix Λ Λ ℝ) (V U : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (CB : ℝ)
    (h8 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, V ι * Z * (V ι)ᴴ).PosSemidef ∧
      (((CB : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι, (V ι)ᴴ * Z * V ι).PosSemidef)
    (hU : (∀ ι, U ι = V ι) ∨ ∀ ι, U ι = (V ι)ᴴ) (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u v : Λ × Fin M → ℂ) :
    ∑ ι, ‖star u ⬝ᵥ ((X * U ι * Y) *ᵥ v)‖ ^ 2 ≤
      CB / M * ∑ j, (S *ᵥ fun x => QD.Lib.nsq x (Y *ᵥ v)) j.1 * ‖(Xᴴ *ᵥ u) j‖ ^ 2 := by
  have e : ∀ ι, star u ⬝ᵥ ((X * U ι * Y) *ᵥ v) = star (Xᴴ *ᵥ u) ⬝ᵥ (U ι *ᵥ (Y *ᵥ v)) := by
    intro ι
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  simp only [e]
  refine (QD.Lib.dot_bracket S V U (Y *ᵥ v) CB h8 hU (star (Xᴴ *ᵥ u))).trans_eq ?_
  simp only [Pi.star_apply, norm_star]

/-- Site maxima of the first vector. -/
lemma weighted_le_max_left (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (p : Λ → ℝ) {A : ℝ} (hp : ∀ y, p y ≤ A) (f : Λ × Fin M → ℂ) :
    ∑ j, (S *ᵥ p) j.1 * ‖f j‖ ^ 2 ≤ A * ∑ j, ‖f j‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc (S *ᵥ p) j.1 = ∑ y, S j.1 y * p y := rfl
    _ ≤ ∑ y, S j.1 y * A := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hp y) (hS _ _)
    _ = A := by rw [← Finset.sum_mul, hrow, one_mul]

/-- Site maxima of the second vector. -/
lemma weighted_le_max_right (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hcol : ∀ y, ∑ x, S x y = 1)
    (p : Λ → ℝ) (hp : ∀ y, 0 ≤ p y) {B : ℝ} (f : Λ × Fin M → ℂ) (hf : ∀ x, QD.Lib.nsq x f ≤ B) :
    ∑ j, (S *ᵥ p) j.1 * ‖f j‖ ^ 2 ≤ B * ∑ y, p y := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  change ∑ x, (S *ᵥ p) x * QD.Lib.nsq x f ≤ B * ∑ y, p y
  calc ∑ x, (S *ᵥ p) x * QD.Lib.nsq x f = ∑ y, p y * ∑ x, S x y * QD.Lib.nsq x f := by
        simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y, p y * B := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        calc ∑ x, S x y * QD.Lib.nsq x f ≤ ∑ x, S x y * B :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hS _ _)
          _ = B := by rw [← Finset.sum_mul, hcol, one_mul]) (hp y)
    _ = B * ∑ y, p y := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _

end QD.Schatten
