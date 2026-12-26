module

public import QD.Statements.M6.M6Bracket
public import QD.Statements.M6.M6Group
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6MonotoneClaim
public import QD.Statements.M6.M6PoleLevelClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M1.Stability
public import QD.Proofs.M6Bracket.Loewner
public import QD.Lib.BlockSum
public import QD.Lib.MatrixNorms
public import QD.Lib.Profile
public import QD.Lib.RootSites
public import QD.Lib.Split
public import QD.Lib.Walk

/-!
# Lemma 10.8: brackets of a block

The positive and rank-one bracket estimates of Lemma 6.5 at order zero give (10.33) and the scalar variance. The far
bounds follow from (10.7), the near bounds from (10.11) and dyadic shells, the drift from the third bound of Lemma 10.5.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace QD.M6Bracket

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A bracket below `c R` in the Loewner order has size at most `c N(R)`. -/
private lemma size_le_of_loewner {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N)
    {br R : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} (hc : 0 ≤ c) (hbr : br.PosSemidef)
    (h : ((c : ℂ) • R - br).PosSemidef) : N br ≤ c * N R := by
  refine (hN.mono _ _ hbr h).trans ?_
  have h1 := hN.sum_le (univ : Finset Unit) (fun _ => c) (fun _ => R) fun _ _ => hc
  simpa using h1

private lemma size_sum_le {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N) {α : Type} (s : Finset α)
    (P : α → Matrix (Fin M) (Fin M) ℂ) : N (∑ a ∈ s, P a) ≤ ∑ a ∈ s, N (P a) := by
  have h := hN.sum_le s (fun _ => (1 : ℝ)) P fun _ _ => zero_le_one
  simpa using h

/-- Ward: a partial Gram sum is below `t Z`, when `Z = ∑ D_a P_a` with `D_a ≥ t⁻¹`. -/
private lemma size_partial_le {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N)
    (P : Λ → Matrix (Fin M) (Fin M) ℂ) (hP : ∀ a, (P a).PosSemidef) (D : Λ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ a, 1 ≤ t * D a) {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z = ∑ a, (D a : ℂ) • P a) (s : Finset Λ) :
    N (∑ a ∈ s, P a) ≤ t * N Z := by
  refine size_le_of_loewner hN ht (posSemidef_sum _ fun a _ => hP a) ?_
  have e : (t : ℂ) • Z - ∑ a ∈ s, P a = ∑ a, ((t * D a - if a ∈ s then 1 else 0 : ℝ) : ℂ) • P a := by
    have h1 : ∑ a ∈ s, P a = ∑ a, ((if a ∈ s then 1 else 0 : ℝ) : ℂ) • P a := by
      have h2 : ∀ a, ((if a ∈ s then 1 else 0 : ℝ) : ℂ) • P a = if a ∈ s then P a else 0 := fun a => by
        split_ifs
        · rw [Complex.ofReal_one, one_smul]
        · rw [Complex.ofReal_zero, zero_smul]
      simp only [h2]
      rw [sum_ite_mem, univ_inter]
    rw [h1, hZ, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_smul, Complex.ofReal_sub, sub_smul, Complex.ofReal_mul]
  rw [e]
  refine posSemidef_sum _ fun a _ => (hP a).smul ?_
  have h : (0 : ℝ) ≤ t * D a - if a ∈ s then 1 else 0 := by
    have := hD a
    split_ifs <;> linarith
  exact_mod_cast h

/-- The pairing `ψ^* (G V G)_{xy} ψ'` as the trace of `V` against a matrix of rank one. -/
private lemma pairing_eq_trace (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (ψ ψ' : Fin M → ℂ) :
    star ψ ⬝ᵥ (block (G * V * G) x y *ᵥ ψ') =
      (vecMulVec (G.submatrix id (fun b => (y, b)) *ᵥ ψ') (star ψ ᵥ* G.submatrix (fun a => (x, a)) id) * V).trace := by
  have e : block (G * V * G) x y = G.submatrix (fun a => (x, a)) id * V * G.submatrix id (fun b => (y, b)) := rfl
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMulVec_mul, trace_vecMulVec]
  exact dotProduct_comm _ _

/-- The Hilbert-Schmidt norm of a block of that matrix is at most the product of the two block norms. -/
private lemma hsNorm_block_sq_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y a a' : Λ) (ψ ψ' : Fin M → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hψ' : ∑ i, ‖ψ' i‖ ^ 2 = 1) :
    hsNorm (block (vecMulVec (G.submatrix id (fun b => (y, b)) *ᵥ ψ') (star ψ ᵥ* G.submatrix (fun a => (x, a)) id))
      a' a) ^ 2 ≤ ‖block G a' y‖ ^ 2 * ‖block G x a‖ ^ 2 := by
  set u : Λ × Fin M → ℂ := G.submatrix id (fun b => (y, b)) *ᵥ ψ' with hu
  set w : Λ × Fin M → ℂ := star ψ ᵥ* G.submatrix (fun a => (x, a)) id with hw
  have h1 : hsNorm (block (vecMulVec u w) a' a) ^ 2 = (∑ i, ‖u (a', i)‖ ^ 2) * ∑ j, ‖w (a, j)‖ ^ 2 := by
    unfold hsNorm
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _), sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change ‖u (a', i) * w (a, j)‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  have h2 : ∑ i, ‖u (a', i)‖ ^ 2 ≤ ‖block G a' y‖ ^ 2 := by
    have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (block G a' y) ψ'
    rwa [hψ', mul_one] at h
  have h3 : ∑ j, ‖w (a, j)‖ ^ 2 ≤ ‖block G x a‖ ^ 2 := by
    have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (block G x a)ᴴ ψ
    rw [hψ, mul_one, l2_opNorm_conjTranspose] at h
    refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) h
    have e : w (a, j) = star (((block G x a)ᴴ *ᵥ ψ) j) := by
      simp only [hw, vecMul, mulVec, dotProduct, star_sum, star_mul', conjTranspose_apply, star_star, Pi.star_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_comm]
      rfl
    rw [e, norm_star]
  rw [h1]
  exact mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- The first bracket: conjugate the positive estimate at `Z = C C^*` by the row `x` of `G` ((10.33)). -/
private lemma loewner_fst {ι : Type*} [Fintype ι] (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (C₂ : ℝ)
    (hB : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C₂ : ℝ) : ℂ) • orbDiag (S.map (fun r => (r : ℂ)) *ᵥ siteTraces Z) - ∑ i, V i * Z * (V i)ᴴ).PosSemidef)
    (x y : Λ) (B : ι → Matrix (Fin M) (Fin M) ℂ) (hBV : ∀ i, B i = -block (G * V i * G) x y) :
    (C₂ • (∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ a' y) • (block G x a * (block G x a)ᴴ)) -
      ∑ i, B i * (B i)ᴴ).PosSemidef := by
  set R : Matrix (Fin M) (Λ × Fin M) ℂ := G.submatrix (fun a => (x, a)) id with hR
  set Cc : Matrix (Λ × Fin M) (Fin M) ℂ := G.submatrix id (fun b => (y, b)) with hCc
  set w : Λ → ℂ := fun a => ∑ a', (S a a' : ℂ) * twoRes G Gᴴ a' y with hw
  have h := (hB (Cc * Ccᴴ) (posSemidef_self_mul_conjTranspose _)).mul_mul_conjTranspose_same R
  have e1 : S.map (fun r => (r : ℂ)) *ᵥ siteTraces (Cc * Ccᴴ) = w := by
    have h1 : siteTraces (Cc * Ccᴴ) = fun a => twoRes G Gᴴ a y := rfl
    rw [h1]
    rfl
  have e2 : R * orbDiag w * Rᴴ = ∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ a' y) •
      (block G x a * (block G x a)ᴴ) := by
    refine (QD.Lib.BlockSum.block_mul_orbDiag_mul G Gᴴ w x x).trans (sum_congr rfl fun a _ => ?_)
    rw [← sum_smul]
    rfl
  have e3 : ∑ i, B i * (B i)ᴴ = R * (∑ i, V i * (Cc * Ccᴴ) * (V i)ᴴ) * Rᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e : block (G * V i * G) x y = R * V i * Cc := rfl
    rw [hBV, e, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e2, ← e3] at h
  exact h

/-- The second bracket: conjugate the positive estimate at `Z = R^* R` by the column `y` of `G`. -/
private lemma loewner_snd {ι : Type*} [Fintype ι] (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (hS : ∀ u v, S u v = S v u) (C₂ : ℝ)
    (hB : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C₂ : ℝ) : ℂ) • orbDiag (S.map (fun r => (r : ℂ)) *ᵥ siteTraces Z) - ∑ i, (V i)ᴴ * Z * V i).PosSemidef)
    (x y : Λ) (B : ι → Matrix (Fin M) (Fin M) ℂ) (hBV : ∀ i, B i = -block (G * V i * G) x y) :
    (C₂ • (∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ x a) • ((block G a' y)ᴴ * block G a' y)) -
      ∑ i, (B i)ᴴ * B i).PosSemidef := by
  set R : Matrix (Fin M) (Λ × Fin M) ℂ := G.submatrix (fun a => (x, a)) id with hR
  set Cc : Matrix (Λ × Fin M) (Fin M) ℂ := G.submatrix id (fun b => (y, b)) with hCc
  set w : Λ → ℂ := fun a' => ∑ a, (S a a' : ℂ) * twoRes G Gᴴ x a with hw
  have h := (hB (Rᴴ * R) (posSemidef_conjTranspose_mul_self _)).conjTranspose_mul_mul_same Cc
  have e1 : S.map (fun r => (r : ℂ)) *ᵥ siteTraces (Rᴴ * R) = w := by
    have h1 : siteTraces (Rᴴ * R) = fun a => twoRes G Gᴴ x a := funext fun a => by
      change (M : ℂ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, star (G (x, j) (a, i)) * G (x, j) (a, i) =
        (M : ℂ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, G (x, i) (a, j) * star (G (x, i) (a, j))
      rw [sum_comm]
      simp only [mul_comm]
    rw [h1]
    funext a'
    exact sum_congr rfl fun a _ => by rw [hS a a']; rfl
  have e2 : Ccᴴ * orbDiag w * Cc = ∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ x a) •
      ((block G a' y)ᴴ * block G a' y) := by
    refine (QD.Lib.BlockSum.block_mul_orbDiag_mul Gᴴ G w y y).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    rw [← sum_smul]
    rfl
  have e3 : ∑ i, (B i)ᴴ * B i = Ccᴴ * (∑ i, (V i)ᴴ * (Rᴴ * R) * V i) * Cc := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e : block (G * V i * G) x y = R * V i * Cc := rfl
    rw [hBV, e, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e2, ← e3] at h
  exact h

/-- The size of one bracket, anchored at `u`, with weights anchored at `v`: the far bound and the near bound. -/
private lemma bracket_size {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N) (hN0 : ∀ A, 0 ≤ N A)
    (P : Λ → Matrix (Fin M) (Fin M) ℂ) (hP : ∀ a, (P a).PosSemidef) (w D : Λ → ℝ)
    (br Z : Matrix (Fin M) (Fin M) ℂ) (u v : Λ) (fu fv : Λ → ℝ) {V₀ U W T C₂ : ℝ} (hW : 0 ≤ W) (hV₀ : 0 ≤ V₀)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hC₂ : 0 ≤ C₂) (hbr : br.PosSemidef)
    (hL : (C₂ • (∑ a, ((w a : ℝ) : ℂ) • P a) - br).PosSemidef)
    (hfu : ∀ a : Λ, fu a ≤ (1 + (supDist u.1 a.1 : ℝ))⁻¹) (hfv0 : ∀ a, 0 ≤ fv a)
    (hfv : ∀ a : Λ, fv a ≤ (1 + (supDist a.1 v.1 : ℝ))⁻¹) (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ W * fv a)
    (hPn : ∀ a, N (P a) ≤ V₀ * fu a) (hTD : ∀ a, 1 ≤ T * D a) (hZ : Z = ∑ a, (D a : ℂ) • P a) (hZU : T * N Z ≤ U) :
    (∀ F : ℝ, ∑ a, fu a * fv a ≤ F → N br ≤ C₂ * (W * V₀ * F)) ∧ N br ≤ C₂ * (8 * W * √(247 * V₀ * U)) := by
  have h := size_le_of_loewner hN hC₂ hbr (R := ∑ a, ((w a : ℝ) : ℂ) • P a) (by
    rwa [Complex.coe_smul])
  refine ⟨fun F hF => h.trans (mul_le_mul_of_nonneg_left ?_ hC₂), h.trans (mul_le_mul_of_nonneg_left ?_ hC₂)⟩
  · exact far_le hN P fu fv w hfv0 hW hV₀ hw0 hw hPn (fun a => hN0 _) hF
  · refine near_le hN P hP u.1 v.1 fu w hW hV₀ hU hfu hw0
      (fun a => (hw a).trans (mul_le_mul_of_nonneg_left (hfv a) hW)) hPn (fun t => size_sum_le hN t P) fun t => ?_
    exact (size_partial_le hN P hP D hT hTD hZ t).trans hZU

/-- The first bound of (10.36), from the rank-one estimate of Lemma 6.5. -/
private lemma scalar_le {ι : Type*} [Fintype ι] (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (hS0 : ∀ u v, 0 ≤ S u v) {C₂ K Cop : ℝ}
    (hC₂ : 0 ≤ C₂) (hCop : 0 ≤ Cop)
    (hB : ∀ u w : Λ × Fin M → ℂ, ∑ i, ‖(vecMulVec u w * V i).trace‖ ^ 2 ≤
      C₂ * (M : ℝ)⁻¹ * ∑ a : Λ, ∑ a' : Λ, S a a' * hsNorm (block (vecMulVec u w) a' a) ^ 2)
    (f : Λ → Λ → ℝ) (hf0 : ∀ u v, 0 ≤ f u v) (hblock : ∀ u v : Λ, ‖block G u v‖ ^ 2 ≤ Cop ^ 2 * f u v)
    (x y : Λ) (hSf : ∀ a, ∑ a', S a a' * f a' y ≤ K * f a y)
    (B : ι → Matrix (Fin M) (Fin M) ℂ) (hBV : ∀ i, B i = -block (G * V i * G) x y)
    (ψ ψ' : Fin M → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hψ' : ∑ i, ‖ψ' i‖ ^ 2 = 1) :
    ∑ i, ‖star ψ ⬝ᵥ (B i *ᵥ ψ')‖ ^ 2 ≤ C₂ * K * (Cop ^ 4 / M * ∑ u : Λ, f x u * f u y) := by
  have h1 : ∀ i, ‖star ψ ⬝ᵥ (B i *ᵥ ψ')‖ ^ 2 = ‖(vecMulVec (G.submatrix id (fun b => (y, b)) *ᵥ ψ')
      (star ψ ᵥ* G.submatrix (fun a => (x, a)) id) * V i).trace‖ ^ 2 := fun i => by
    rw [hBV, neg_mulVec, dotProduct_neg, norm_neg, pairing_eq_trace]
  simp only [h1]
  refine (hB _ _).trans ?_
  have h2 : ∑ a : Λ, ∑ a' : Λ, S a a' * hsNorm (block (vecMulVec (G.submatrix id (fun b => (y, b)) *ᵥ ψ')
        (star ψ ᵥ* G.submatrix (fun a => (x, a)) id)) a' a) ^ 2 ≤ K * Cop ^ 4 * ∑ u : Λ, f x u * f u y := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h3 : ∀ a' ∈ univ, S a a' * hsNorm (block (vecMulVec (G.submatrix id (fun b => (y, b)) *ᵥ ψ')
        (star ψ ᵥ* G.submatrix (fun a => (x, a)) id)) a' a) ^ 2 ≤
        Cop ^ 4 * f x a * (S a a' * f a' y) := fun a' _ => by
      refine (mul_le_mul_of_nonneg_left ((hsNorm_block_sq_le G x y a a' ψ ψ' hψ hψ').trans
        (mul_le_mul (hblock a' y) (hblock x a) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hf0 a' y))))
        (hS0 a a')).trans_eq ?_
      ring
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hSf a) (mul_nonneg (pow_nonneg hCop 4) (hf0 x a))).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₂ (inv_nonneg.2 (Nat.cast_nonneg M)))).trans_eq ?_
  ring

/-- The second bound of (10.36): sum the third bound of Lemma 10.5 over the groups. -/
private lemma drift_le (W : Root Λ → Matrix (Fin M) (Fin M) ℂ) (p : Λ → Λ → ℝ) (hp0 : ∀ u v, 0 ≤ p u v)
    (hp : ∀ u v, p u v = p v u) {Cq₂ Cq₃ h : ℝ} (hCq₂ : 0 ≤ Cq₂) (hh : 0 < h) (hM : 0 < M) (x y : Λ)
    (hW : ∀ bA : Root Λ, ‖W bA‖ ≤
      Cq₂ * (M : ℝ) ^ (-2 : ℝ) * h ^ (-(1 / 2) : ℝ) * p x bA.site * p y bA.site)
    (hconv : ∑ u : Λ, p x u * p u y ≤ Cq₃ * min (h ^ 2) (h ^ (5 / 2 : ℝ) * p x y)) :
    ‖∑ bA : Root Λ, W bA‖ ≤ 4 * Cq₂ * Cq₃ / (M : ℝ) ^ 2 * min (h ^ (3 / 2 : ℝ)) (h ^ 2 * p x y) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ∀ bA : Root Λ, ‖W bA‖ ≤
      Cq₂ * (M : ℝ) ^ (-2 : ℝ) * h ^ (-(1 / 2) : ℝ) * (p x bA.site * p bA.site y) := fun bA => by
    refine (hW bA).trans_eq ?_
    rw [hp y]
    ring
  have hk : 0 ≤ Cq₂ * (M : ℝ) ^ (-2 : ℝ) * h ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (mul_nonneg hCq₂ (Real.rpow_nonneg hM0.le _)) (Real.rpow_nonneg hh.le _)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun bA _ => h1 bA).trans ?_)
  rw [← mul_sum]
  have h3 := QD.Lib.RootSites.sum_root_site_le (fun u => p x u * p u y) fun u => mul_nonneg (hp0 _ _) (hp0 _ _)
  refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hconv (by norm_num))) hk).trans_eq ?_
  have e1 : h ^ (-(1 / 2) : ℝ) * h ^ 2 = h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh]
    norm_num
  have e2 : h ^ (-(1 / 2) : ℝ) * h ^ (5 / 2 : ℝ) = h ^ 2 := by
    rw [← Real.rpow_add hh, ← Real.rpow_natCast]
    norm_num
  have e3 : h ^ (-(1 / 2) : ℝ) * min (h ^ 2) (h ^ (5 / 2 : ℝ) * p x y) = min (h ^ (3 / 2 : ℝ)) (h ^ 2 * p x y) := by
    rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hh.le _), ← mul_assoc, e1, e2]
  have e4 : (M : ℝ) ^ (-2 : ℝ) = ((M : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hM0.le, Real.rpow_two]
  rw [← e3, e4]
  ring

theorem proof : QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M6Group.Stmt → QD.M6Profiles.Stmt → QD.Stability.Stmt →
    QD.M6MonotoneClaim.Stmt → QD.M6PoleLevelClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.SchattenInequalities.Stmt →
    QD.M6Bracket.Stmt := by
  intro hBr _ hGroup hProf _ hMono hPole hStop hSI a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CS, hCS1, hS⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CG, -, hG⟩ := hGroup a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CS CG, hCS1.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos => ?_⟩
  have hCprS : CS ≤ Cpr := (le_max_left _ _).trans hCpr
  have hCpr1 : 1 ≤ Cpr := hCS1.trans hCprS
  obtain ⟨C₀, c, hC₀, hc, hS'⟩ := hS Cpr hCprS
  obtain ⟨C₂, hC₂, hBr'⟩ := hBr C₀ hC₀
  obtain ⟨Cf, hCf, hProf'⟩ := hProf Cpr hCpr1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * Real.exp (√2 / Cpr) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Cpos * K := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg (by linarith) hK0
  have hr0 : 0 ≤ √(247 / c) := Real.sqrt_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₂ + C₂ * (W * Cf) + C₂ * (8 * W * √(247 / c)) + C₂ * K := ⟨_, rfl⟩
  have hC1 : 0 ≤ C₂ * (W * Cf) := by have := hCf.le; positivity
  have hC3 : 0 ≤ C₂ * (8 * W * √(247 / c)) := by positivity
  have hC4 : 0 ≤ C₂ * K := by positivity
  have hCC₂ : C₂ ≤ C := by linarith
  have hCfar : C₂ * (W * Cf) ≤ C := by linarith
  have hCnear : C₂ * (8 * W * √(247 / c)) ≤ C := by linarith
  have hCK : C₂ * K ≤ C := by linarith
  refine ⟨C, by linarith, fun Cmom Cop hCmom hCop q hq b hb => ?_⟩
  obtain ⟨Cq₁, -, M₁, h₁⟩ := hS' CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨Cq₂, hCq₂, M₂, h₂⟩ := hG Cpr ((le_max_right _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨Cq₃, hCq₃, hP⟩ := hProf' q (by linarith)
  refine ⟨4 * Cq₂ * Cq₃, by positivity, max (max M₁ M₂) 1,
    fun M hM n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1 hs2 hheight H' hH' hR g => ?_⟩
  intro S z m hbranch hstop G τ h f p x y B br₁ br₂
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := hM1
  have hM0r : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  -- the length
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · rw [h]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; norm_num
    · exact h.2
  have hsum0 : 0 < 1 - s + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · have := hs2 h.symm
      linarith
  have hh0 : 0 < h := Real.rpow_pos_of_pos hsum0 _
  have hhlow : 1 / √2 ≤ h := by
    have h2 : 1 - s + η ≤ 2 := by linarith
    change 1 / √2 ≤ (1 - s + η) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hsum0.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hsum0) (Real.sqrt_le_sqrt h2)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 : h ≤ A * n := hheight.trans (min_le_right _ _)
      rw [h0, Nat.cast_zero, mul_zero] at h1
      exact absurd h1 (not_le.2 hh0)
    · exact h0
  -- the profiles
  have hC0 : 0 < Cpr := by linarith
  have hq0 : 0 < q := by linarith
  have hfdef : ∀ u v : Λ, f u v =
      (1 + (supDist u.1 v.1 : ℝ))⁻¹ * (1 + (supDist u.1 v.1 : ℝ) / (Cpr * q * h)) ^ (-q) := fun _ _ => rfl
  have hbase : ∀ u v : Λ, 1 ≤ 1 + (supDist u.1 v.1 : ℝ) / (Cpr * q * h) := fun u v =>
    le_add_of_nonneg_right (by positivity)
  have hf0 : ∀ u v : Λ, 0 ≤ f u v := fun u v => by
    rw [hfdef]
    have := hbase u v
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  have hfle : ∀ u v : Λ, f u v ≤ (1 + (supDist u.1 v.1 : ℝ))⁻¹ := fun u v => by
    rw [hfdef]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (hbase u v) (by linarith))
  have hfsymm : ∀ u v : Λ, f u v = f v u := fun u v => by
    rw [hfdef, hfdef, QD.Lib.SupDist.supDist_comm]
  have hfself : ∀ u : Λ, f u u = 1 := fun u => by
    rw [hfdef, QD.Lib.Walk.supDist_self]
    simp
  have hfmove : ∀ u u' v : Λ, supDist u.1 u'.1 ≤ 1 → f u v ≤ K * f u' v := fun u u' v huu => by
    rw [hK]
    exact ((hMono Cpr hCpr1).2.1 q h (by linarith) hhlow u.1 u'.1 v.1 huu).1
  have hpf : ∀ u v : Λ, p u v * p u v = f u v := fun u v =>
    QD.Lib.Profile.profile_mul_self hC0 (by linarith) hh0 u.1 v.1
  have hp0 : ∀ u v : Λ, 0 ≤ p u v := fun u v => by
    have := hbase u v
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hppos : ∀ u v : Λ, 0 < p u v := fun u v => by
    have := hbase u v
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hpsymm : ∀ u v : Λ, p u v = p v u := fun u v => by
    change profile Cpr q h u.1 v.1 = profile Cpr q h v.1 u.1
    unfold profile
    rw [QD.Lib.SupDist.supDist_comm]
  -- the resolvent
  have hTS := h₁ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0 hs1
    hs2 hheight H' hH' hR g hbranch hstop
  obtain ⟨hD, hIm1, hIm2, -, -, -, hunit, -, hnorm, -⟩ := hTS
  let D : Λ → ℝ := fun x => η + τ * (S *ᵥ fun y => (g y).im) x
  have hblock : ∀ u v : Λ, ‖block G u v‖ ≤ Cop * p u v := fun u v => by
    obtain ⟨lam, hlam⟩ := ((hPole M hM0 Cop hCop).1 (p u v)⁻¹ (block G u v) (inv_pos.mpr (hppos u v))).1.exists
    have hlam' : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G u v) lam := hlam
    exact (hPole M hM0 Cop hCop).2.2 Λ Cpr q h hC0 hq0 hh0 G u v lam hlam' (hstop.2.2.2.2.2.2.2 u v lam hlam')
  have hblock2 : ∀ u v : Λ, ‖block G u v‖ ^ 2 ≤ Cop ^ 2 * f u v := fun u v => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hblock u v) 2).trans_eq ?_
    rw [mul_pow, sq (p u v), hpf]
  have hmom : ∀ u v : Λ, (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (block G u v) ^ 2 ≤ Cmom * f u v :=
    fun u v => hstop.2.2.2.2.2.2.1 u v
  -- the two-resolvent matrix `X⁺`
  let X : Λ → Λ → ℝ := fun u v => (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, ‖G (u, i) (v, j)‖ ^ 2
  have hX : ∀ u v, twoRes G Gᴴ u v = (X u v : ℂ) := fun u v => by
    simp only [twoRes, X, conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
    push_cast
    rfl
  have hX0 : ∀ u v, 0 ≤ X u v := fun u v => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hXle : ∀ u v, X u v ≤ Cpos * f u v := fun u v => by
    have h : (twoRes G Gᴴ u v).re ≤ Cpos * f u v := hstop.2.2.2.2.2.1 u v
    rwa [hX, Complex.ofReal_re] at h
  -- the walk
  have hS0 : ∀ u v, 0 ≤ S u v := QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg
  have hSsymm : ∀ u v, S u v = S v u := QD.Lib.Walk.walkMatrix_symm
  have hSrow : ∀ u, ∑ v, S u v = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hSmove : ∀ (u v : Λ) (F : Λ → ℝ) (t : ℝ), (∀ w : Λ, supDist u.1 w.1 ≤ 1 → F w ≤ t) → ∑ w, S u w * F w ≤ t := by
    intro u v F t hF
    have h1 : ∀ w ∈ univ, S u w * F w ≤ S u w * t := fun w _ => by
      rcases eq_or_ne (S u w) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hF w (QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero u w h0)) (hS0 u w)
    refine (sum_le_sum h1).trans_eq ?_
    rw [← sum_mul, hSrow, one_mul]
  have hXmove : ∀ a v : Λ, ∑ a', S a a' * X a' v ≤ W * f a v := fun a v => by
    refine hSmove a v (fun a' => X a' v) _ fun a' ha' => (hXle a' v).trans ?_
    rw [hW, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hfmove a' a v ?_) (by linarith)
    rwa [QD.Lib.SupDist.supDist_comm]
  let w₁ : Λ → ℝ := fun a => ∑ a', S a a' * X a' y
  let w₂ : Λ → ℝ := fun a' => ∑ a, S a a' * X x a
  have hw₁0 : ∀ a, 0 ≤ w₁ a := fun a => sum_nonneg fun a' _ => mul_nonneg (hS0 _ _) (hX0 _ _)
  have hw₂0 : ∀ a, 0 ≤ w₂ a := fun a => sum_nonneg fun a' _ => mul_nonneg (hS0 _ _) (hX0 _ _)
  have hw₁le : ∀ a, w₁ a ≤ W * f a y := fun a => hXmove a y
  have hw₂le : ∀ a, w₂ a ≤ W * f x a := fun a => by
    have e : w₂ a = ∑ a', S a a' * X x a' := sum_congr rfl fun a' _ => by rw [hSsymm]
    rw [e]
    refine hSmove a x (fun a' => X x a') _ fun a' ha' => (hXle x a').trans ?_
    rw [hW, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [hfsymm x a', hfsymm x a]
    exact hfmove a' a x (by rwa [QD.Lib.SupDist.supDist_comm])
  let P₁ : Λ → Matrix (Fin M) (Fin M) ℂ := fun a => block G x a * (block G x a)ᴴ
  let P₂ : Λ → Matrix (Fin M) (Fin M) ℂ := fun a => (block G a y)ᴴ * block G a y
  have hP₁psd : ∀ a, (P₁ a).PosSemidef := fun a => posSemidef_self_mul_conjTranspose _
  have hP₂psd : ∀ a, (P₂ a).PosSemidef := fun a => posSemidef_conjTranspose_mul_self _
  have hrhs₁ : ∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ a' y) • (block G x a * (block G x a)ᴴ) =
      ∑ a, ((w₁ a : ℝ) : ℂ) • P₁ a := by
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_smul]
    congr 1
    simp only [w₁, hX]
    push_cast
    rfl
  have hrhs₂ : ∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ x a) • ((block G a' y)ᴴ * block G a' y) =
      ∑ a, ((w₂ a : ℝ) : ℂ) • P₂ a := by
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    rw [← sum_smul]
    congr 1
    simp only [w₂, hX]
    push_cast
    rfl
  -- Lemma 6.5 at order zero
  have hBr2 := hBr' cstar hcs hcs' n Λ hn1 hΛ cd hcd hdeg M hM1 s G hs0 hs1 hunit hnorm
  obtain ⟨hB1a, hB1b, -⟩ := hBr2.1 (fun _ => 1) ⟨fun _ => one_pos, rfl⟩ 0 univ
  let V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun ι => modDirection S s G (direction S ι)
  have hV : ∀ ι, orbDisplaceNorm (fun _ => 1) 0
      (modDirection (walkMatrix cd Λ) s G (direction (walkMatrix cd Λ) ι)) = V ι := fun ι => by
    ext i j
    rw [QD.Lib.orbDisplaceNorm_apply]
    simp [displacementMonomial, V, S]
  have hB2a : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C₂ : ℝ) : ℂ) • orbDiag (S.map (fun r => (r : ℂ)) *ᵥ siteTraces Z) - ∑ ι, V ι * Z * (V ι)ᴴ).PosSemidef ∧
      (((C₂ : ℝ) : ℂ) • orbDiag (S.map (fun r => (r : ℂ)) *ᵥ siteTraces Z) - ∑ ι, (V ι)ᴴ * Z * V ι).PosSemidef := by
    intro Z hZ
    have h := hB1a Z hZ
    simp only [hV, one_pow, inv_one, mul_one] at h
    exact h
  have hB2b : ∀ u w : Λ × Fin M → ℂ, ∑ ι, ‖(vecMulVec u w * V ι).trace‖ ^ 2 ≤
      C₂ * (M : ℝ)⁻¹ * ∑ a : Λ, ∑ a' : Λ, S a a' * hsNorm (block (vecMulVec u w) a' a) ^ 2 := by
    intro u w
    have h := hB1b u w
    simp only [hV, one_pow, inv_one, mul_one] at h
    exact h
  have hBV : ∀ ι, B ι = -block (G * V ι * G) x y := fun ι => rfl
  have hbr₁psd : br₁.PosSemidef := posSemidef_sum _ fun ι _ => posSemidef_self_mul_conjTranspose _
  have hbr₂psd : br₂.PosSemidef := posSemidef_sum _ fun ι _ => posSemidef_conjTranspose_mul_self _
  have hL₁ := loewner_fst G V S C₂ (fun Z hZ => (hB2a Z hZ).1) x y B hBV
  have hL₂ := loewner_snd G V S hSsymm C₂ (fun Z hZ => (hB2a Z hZ).2) x y B hBV
  have hraise : ∀ {br R : Matrix (Fin M) (Fin M) ℂ}, R.PosSemidef → (C₂ • R - br).PosSemidef →
      (C • R - br).PosSemidef := by
    intro br R hR hbr
    have e : C • R - br = ((C - C₂ : ℝ) : ℂ) • R + (C₂ • R - br) := by
      rw [Complex.coe_smul, sub_smul]
      abel
    rw [e]
    refine (hR.smul ?_).add hbr
    exact_mod_cast sub_nonneg.2 hCC₂
  have hR₁psd : (∑ a, ((w₁ a : ℝ) : ℂ) • P₁ a).PosSemidef :=
    posSemidef_sum _ fun a _ => (hP₁psd a).smul (by exact_mod_cast hw₁0 a)
  have hR₂psd : (∑ a, ((w₂ a : ℝ) : ℂ) • P₂ a).PosSemidef :=
    posSemidef_sum _ fun a _ => (hP₂psd a).smul (by exact_mod_cast hw₂0 a)
  rw [hrhs₁] at hL₁
  rw [hrhs₂] at hL₂
  -- Ward
  let T : ℝ := h ^ 2 / c
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) hc.le
  have hTD : ∀ a, 1 ≤ T * D a := fun a => by
    have h1 : c * h ^ (-2 : ℝ) ≤ D a := (hD a).1
    rw [Real.rpow_neg hh0.le, Real.rpow_two] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hT0)
    have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0.ne'
    have h3 := hc.ne'
    simp only [T]
    field_simp
  have hZ₁ : matImPart (block G x x) = ∑ a, (D a : ℂ) • P₁ a := by
    have e : matImPart (block G x x) = block (matImPart G) x x := rfl
    rw [e, hIm2]
    exact QD.Lib.BlockSum.block_mul_orbDiag_mul G Gᴴ (fun a => (D a : ℂ)) x x
  have hZ₂ : matImPart (block G y y) = ∑ a, (D a : ℂ) • P₂ a := by
    have e : matImPart (block G y y) = block (matImPart G) y y := rfl
    rw [e, hIm1]
    exact QD.Lib.BlockSum.block_mul_orbDiag_mul Gᴴ G (fun a => (D a : ℂ)) y y
  -- the far and near bounds in an abstract size
  have hfar := (hP.1 Λ h hhlow).2.2
  have side : ∀ (N : Matrix (Fin M) (Fin M) ℂ → ℝ), IsMonoSize N → (∀ A, 0 ≤ N A) → ∀ (V₀ U : ℝ), 0 ≤ V₀ → 0 ≤ U →
      (∀ u v : Λ, N (block G u v * (block G u v)ᴴ) ≤ V₀ * f u v) →
      (∀ u v : Λ, N ((block G u v)ᴴ * block G u v) ≤ V₀ * f u v) →
      (∀ u : Λ, T * N (matImPart (block G u u)) ≤ U) →
      (M6.IsFarTime Cpr q η x.1 y.1 s →
        N br₁ ≤ C₂ * (W * V₀ * (Cf * h ^ 2 * f x y)) ∧ N br₂ ≤ C₂ * (W * V₀ * (Cf * h ^ 2 * f x y))) ∧
      (N br₁ ≤ C₂ * (8 * W * √(247 * V₀ * U)) ∧ N br₂ ≤ C₂ * (8 * W * √(247 * V₀ * U))) := by
    intro N hN hN0 V₀ U hV₀ hU h1 h2 h3
    have k₁ := bracket_size hN hN0 P₁ hP₁psd w₁ D br₁ _ x y (fun a => f x a) (fun a => f a y) hW0 hV₀ hU hT0 hC₂.le
      hbr₁psd hL₁ (fun a => hfle x a) (fun a => hf0 a y) (fun a => hfle a y) hw₁0 hw₁le (fun a => h1 x a) hTD hZ₁ (h3 x)
    have k₂ := bracket_size hN hN0 P₂ hP₂psd w₂ D br₂ _ y x (fun a => f y a) (fun a => f x a) hW0 hV₀ hU hT0 hC₂.le
      hbr₂psd hL₂ (fun a => hfle y a) (fun a => hf0 x a) (fun a => (hfsymm x a).trans_le (hfle a x)) hw₂0 hw₂le
      (fun a => (h2 a y).trans_eq (by rw [hfsymm])) hTD hZ₂ (h3 y)
    refine ⟨fun hfr => ?_, k₁.2, k₂.2⟩
    have hF : ∑ u : Λ, f x u * f u y ≤ Cf * h ^ 2 * f x y :=
      (sum_coe_sort Λ fun u => M6.sqProfile Cpr q h x.1 u * M6.sqProfile Cpr q h u y.1).trans_le (hfar x.1 y.1 hfr)
    refine ⟨k₁.1 _ hF, k₂.1 _ (le_of_eq_of_le (sum_congr rfl fun a _ => ?_) hF)⟩
    rw [mul_comm, hfsymm y a]
  have hCop0 : 0 ≤ Cop := by linarith
  have hCm0 : 0 ≤ Cmom := by linarith
  -- the operator norm
  have hop := side (fun A => ‖A‖) isMonoSize_opNorm (fun _ => norm_nonneg _) (Cop ^ 2) (T * Cop) (sq_nonneg _)
    (mul_nonneg hT0 hCop0)
    (fun u v => by
      have h := l2_opNorm_conjTranspose_mul_self (block G u v)ᴴ
      rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, ← sq] at h
      exact h.trans_le (hblock2 u v))
    (fun u v => by
      have h := l2_opNorm_conjTranspose_mul_self (block G u v)
      rw [← sq] at h
      exact h.trans_le (hblock2 u v))
    (fun u => by
      refine mul_le_mul_of_nonneg_left ((QD.Lib.MatImPart.norm_matImPart_le _).trans ((hblock u u).trans_eq ?_)) hT0
      have h1 : p u u = 1 := (pow_eq_one_iff_of_nonneg (hp0 u u) two_ne_zero).1 (by rw [sq, hpf, hfself])
      rw [h1, mul_one])
  -- the Schatten norm
  have hsch := side (fun A => (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 A) (isMonoSize_schatten hSI)
    (fun _ => mul_nonneg (by positivity) (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _)) Cmom (T * √Cmom) hCm0
    (mul_nonneg hT0 (Real.sqrt_nonneg _))
    (fun u v => by
      rw [QD.Lib.SchattenNorm.schattenNorm_mul_conjTranspose (by norm_num), show (2 : ℝ) * 8 = 16 by norm_num]
      exact hmom u v)
    (fun u v => by
      rw [QD.Lib.SchattenNorm.schattenNorm_conjTranspose_mul_self (by norm_num), show (2 : ℝ) * 8 = 16 by norm_num]
      exact hmom u v)
    (fun u => by
      refine mul_le_mul_of_nonneg_left ((schatten_matImPart_le hSI hM0 _).trans (Real.sqrt_le_sqrt ?_)) hT0
      have h := hmom u u
      rwa [hfself, mul_one] at h)
  have hfarC : ∀ V₀ : ℝ, 0 ≤ V₀ → C₂ * (W * V₀ * (Cf * h ^ 2 * f x y)) ≤ C * V₀ * h ^ 2 * f x y := fun V₀ hV₀ => by
    have h0 : 0 ≤ V₀ * h ^ 2 * f x y := mul_nonneg (mul_nonneg hV₀ (sq_nonneg _)) (hf0 x y)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hCfar h0).trans_eq ?_) <;> ring
  have hnearC : ∀ V₀ U t : ℝ, 0 ≤ t → √(247 * V₀ * U) = √(247 / c) * t * h →
      C₂ * (8 * W * √(247 * V₀ * U)) ≤ C * t * h := fun V₀ U t ht e => by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hCnear (mul_nonneg ht hh0.le)).trans_eq ?_)
    · rw [e]
      ring
    · ring
  have hsqrt : ∀ Y t : ℝ, 0 ≤ t → Y = 247 / c * (t * h) ^ 2 → √Y = √(247 / c) * t * h := fun Y t ht e => by
    rw [e, Real.sqrt_mul (div_nonneg (by norm_num) hc.le), Real.sqrt_sq (mul_nonneg ht hh0.le), mul_assoc]
  have hopnear : C₂ * (8 * W * √(247 * Cop ^ 2 * (T * Cop))) ≤ C * Cop ^ (3 / 2 : ℝ) * h := by
    refine hnearC _ _ _ (Real.rpow_nonneg hCop0 _) (hsqrt _ _ (Real.rpow_nonneg hCop0 _) ?_)
    have e : (Cop ^ (3 / 2 : ℝ)) ^ 2 = Cop ^ 3 := by
      rw [← Real.rpow_mul_natCast hCop0, ← Real.rpow_natCast Cop 3]
      norm_num
    rw [mul_pow, e]
    simp only [T]
    ring
  have hschnear : C₂ * (8 * W * √(247 * Cmom * (T * √Cmom))) ≤ C * Cmom ^ (3 / 4 : ℝ) * h := by
    refine hnearC _ _ _ (Real.rpow_nonneg hCm0 _) (hsqrt _ _ (Real.rpow_nonneg hCm0 _) ?_)
    have e : (Cmom ^ (3 / 4 : ℝ)) ^ 2 = Cmom * √Cmom := by
      have h1 : Cmom * √Cmom = Cmom ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        nth_rewrite 1 [← Real.rpow_one Cmom]
        rw [← Real.rpow_add (by linarith)]
        norm_num
      rw [h1, ← Real.rpow_mul_natCast hCm0]
      norm_num
    rw [mul_pow, e]
    simp only [T]
    ring
  refine ⟨?_, ?_, fun hfr => ?_, fun _ => ?_, fun ψ ψ' hψ hψ' => ?_, ?_⟩
  · rw [hrhs₁]
    exact hraise hR₁psd hL₁
  · rw [hrhs₂]
    exact hraise hR₂psd hL₂
  · obtain ⟨o₁, o₂⟩ := hop.1 hfr
    obtain ⟨s₁, s₂⟩ := hsch.1 hfr
    exact ⟨o₁.trans (hfarC _ (sq_nonneg _)), o₂.trans (hfarC _ (sq_nonneg _)), s₁.trans (hfarC _ hCm0),
      s₂.trans (hfarC _ hCm0)⟩
  · exact ⟨hop.2.1.trans hopnear, hop.2.2.trans hopnear, hsch.2.1.trans hschnear, hsch.2.2.trans hschnear⟩
  · -- the scalar variance
    have hSf : ∀ a, ∑ a', S a a' * f a' y ≤ K * f a y := fun a =>
      hSmove a y (fun a' => f a' y) _ fun a' ha' => hfmove a' a y (by rwa [QD.Lib.SupDist.supDist_comm])
    refine (scalar_le G V S hS0 hC₂.le hCop0 hB2b f hf0 hblock2 x y hSf B hBV ψ ψ' hψ hψ').trans ?_
    have h5 : 0 ≤ Cop ^ 4 / M * ∑ u : Λ, f x u * f u y :=
      mul_nonneg (div_nonneg (pow_nonneg hCop0 4) hM0r.le) (sum_nonneg fun u _ => mul_nonneg (hf0 _ _) (hf0 _ _))
    refine (mul_le_mul_of_nonneg_right hCK h5).trans_eq ?_
    ring
  · -- the drift
    have hconv : ∑ u : Λ, p x u * p u y ≤ Cq₃ * min (h ^ 2) (h ^ (5 / 2 : ℝ) * p x y) := ((hP.1 Λ h hhlow).2.1 x.1 y.1).2.1
      |> le_of_eq_of_le (sum_coe_sort Λ fun u => profile Cpr q h x.1 u * profile Cpr q h u y.1)
    refine drift_le (fun bA => block (rootDrift S s G bA) x y) p hp0 hpsymm hCq₂.le hh0 hM0 x y (fun bA => ?_) hconv
    exact (h₂ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη s hs0
      hs1 hs2 hheight H' hH' hR g hbranch hstop G (Or.inl rfl) bA x y).2.2

end QD.M6Bracket
