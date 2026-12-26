module

public import QD.Proofs.M6Bracket.Sums
public import QD.Lib.SchattenNorm
public import QD.Lib.SchattenSum
public import QD.Lib.MatImPart
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Norms monotone in the Loewner order, and the far and near bounds of a weighted Gram sum (proof of Lemma 10.8)

Both norms of Lemma 10.8 (the operator norm and `M^{-1/8}‖·‖₈`) are monotone on positive matrices and subadditive on sums
with nonnegative coefficients. The estimates of `∑_a w_a P_a` use only these two properties.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M6Bracket

variable {M : ℕ}

/-- A size of `M × M` matrices which is monotone in the Loewner order above zero and subadditive over nonnegative sums. -/
structure IsMonoSize (N : Matrix (Fin M) (Fin M) ℂ → ℝ) : Prop where
  mono : ∀ A B : Matrix (Fin M) (Fin M) ℂ, A.PosSemidef → (B - A).PosSemidef → N A ≤ N B
  sum_le : ∀ {κ : Type} (s : Finset κ) (c : κ → ℝ) (Q : κ → Matrix (Fin M) (Fin M) ℂ), (∀ k ∈ s, 0 ≤ c k) →
    N (∑ k ∈ s, ((c k : ℝ) : ℂ) • Q k) ≤ ∑ k ∈ s, c k * N (Q k)

lemma isMonoSize_opNorm : IsMonoSize (M := M) fun A => ‖A‖ where
  mono A B hA hBA := CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.2 hBA) (Matrix.nonneg_iff_posSemidef.2 hA)
  sum_le s c Q hc := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc k hk)]

lemma isMonoSize_schatten (hSI : QD.SchattenInequalities.Stmt) :
    IsMonoSize (M := M) fun A => (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 A where
  mono A B hA hBA := mul_le_mul_of_nonneg_left
    (QD.Lib.SchattenNorm.schattenNorm_le_of_posSemidef_sub (by norm_num) hA hBA) (by positivity)
  sum_le s c Q hc := by
    have h := QD.Lib.SchattenSum.schattenNorm_sum_smul_le hSI (p := 8) (by norm_num) s (fun k => ((c k : ℝ) : ℂ)) Q
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hc k hk)]
    ring

/-- `‖1‖_p = M^{1/p}`. -/
lemma schattenNorm_one_eq (p : ℝ) : schattenNorm p (1 : Matrix (Fin M) (Fin M) ℂ) = (M : ℝ) ^ (1 / p) := by
  have h : (1 : Matrix (Fin M) (Fin M) ℂ)ᴴ * 1 = 1 * diagonal (fun _ => ((1 : ℝ) : ℂ)) * (1 : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
    simp
  have hs := QD.Lib.SchattenNorm.sum_eigenvalues_of_diagonalization
    (isHermitian_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)) (fun _ => (1 : ℝ))
    (show (1 : Matrix (Fin M) (Fin M) ℂ)ᴴ * 1 = 1 by simp) h (fun x => x ^ (p / 2))
  unfold schattenNorm
  rw [hs]
  simp

/-- `M^{-1/8}‖Im B‖₈ ≤ √Y`, `Y = M^{-1/8}‖B‖₁₆²` (Hölder against the identity). -/
lemma schatten_matImPart_le (hSI : QD.SchattenInequalities.Stmt) (hM : 0 < M) (B : Matrix (Fin M) (Fin M) ℂ) :
    (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 (matImPart B) ≤
      √((M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 B ^ 2) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hI := hSI (Fin M) (Fin M) (Fin M)
  have h16 : 0 ≤ schattenNorm 16 B := QD.Lib.SchattenNorm.schattenNorm_nonneg _ _
  have hB : schattenNorm 8 B ≤ schattenNorm 16 B * (M : ℝ) ^ (1 / 16 : ℝ) := by
    have h := hI.2.2.1 16 16 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) B 1
    rwa [Matrix.mul_one, schattenNorm_one_eq] at h
  have hIm : schattenNorm 8 (matImPart B) ≤ schattenNorm 8 B := by
    have h2 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
    have h3 : schattenNorm 8 (-Bᴴ) = schattenNorm 8 B := by
      rw [← neg_one_smul ℂ Bᴴ, QD.Lib.SchattenNorm.schattenNorm_smul (by norm_num), norm_neg, norm_one, one_mul]
      exact hI.2.1 8 (by norm_num) B
    have h4 := hI.1 8 (by norm_num) B (-Bᴴ)
    rw [h3, ← sub_eq_add_neg] at h4
    rw [matImPart, QD.Lib.SchattenNorm.schattenNorm_smul (by norm_num), h2]
    linarith
  have e : (M : ℝ) ^ (-(1 / 8 : ℝ)) * (M : ℝ) ^ (1 / 16 : ℝ) = √((M : ℝ) ^ (-(1 / 8 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
    norm_num
  refine (mul_le_mul_of_nonneg_left (hIm.trans hB) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h16, ← e]
  ring

/-- The dyadic shells: weights at most `W/(1+d)` against balls of size at most `min(A(1+r)², B)`. -/
lemma shell_le {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N) {α : Type} [Fintype α]
    (P : α → Matrix (Fin M) (Fin M) ℂ) (hP : ∀ a, (P a).PosSemidef) (d : α → ℕ) (w : α → ℝ) {W A B : ℝ}
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ W / (1 + (d a : ℝ)))
    (hball : ∀ r : ℕ, N (∑ a ∈ univ.filter (fun a => d a ≤ r), P a) ≤ min (A * (1 + (r : ℝ)) ^ 2) B) :
    N (∑ a, ((w a : ℝ) : ℂ) • P a) ≤ 8 * W * √(A * B) := by
  classical
  set K : ℕ := univ.sup d + 1 with hK
  set Q : ℕ → Matrix (Fin M) (Fin M) ℂ := fun k => ∑ a ∈ univ.filter (fun a => d a ≤ 2 ^ (k + 1) - 1), P a with hQ
  set R : Matrix (Fin M) (Fin M) ℂ := ∑ a, ((w a : ℝ) : ℂ) • P a with hR
  have hRpsd : R.PosSemidef :=
    posSemidef_sum _ fun a _ => (hP a).smul (by exact_mod_cast hw0 a)
  have hRQ : (∑ k ∈ range K, ((W / 2 ^ k : ℝ) : ℂ) • Q k - R).PosSemidef := by
    set c : α → ℝ := fun a => (∑ k ∈ range K, if d a ≤ 2 ^ (k + 1) - 1 then W / 2 ^ k else 0) - w a with hc
    have e : ∑ k ∈ range K, ((W / 2 ^ k : ℝ) : ℂ) • Q k - R = ∑ a, ((c a : ℝ) : ℂ) • P a := by
      have h1 : ∀ k, ((W / 2 ^ k : ℝ) : ℂ) • Q k =
          ∑ a, (((if d a ≤ 2 ^ (k + 1) - 1 then W / 2 ^ k else 0 : ℝ)) : ℂ) • P a := by
        intro k
        simp only [hQ]
        rw [smul_sum, sum_filter]
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · rfl
        · rw [Complex.ofReal_zero, zero_smul]
      simp only [h1, hR, hc]
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_sum, sum_smul]
    rw [e]
    refine posSemidef_sum _ fun a _ => (hP a).smul ?_
    have hca : 0 ≤ c a := by
      set k₀ := Nat.log 2 (1 + d a) with hk₀
      have h1 : 2 ^ k₀ ≤ 1 + d a := Nat.pow_log_le_self 2 (by omega)
      have h2 : 1 + d a < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h3 : k₀ < K := by
        have h4 : d a ≤ univ.sup d := le_sup (mem_univ a)
        have h5 : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
        omega
      have h6 : W / 2 ^ k₀ ≤ ∑ k ∈ range K, if d a ≤ 2 ^ (k + 1) - 1 then W / 2 ^ k else 0 := by
        refine le_trans (le_of_eq ?_) (single_le_sum (fun k _ => ?_) (mem_range.2 h3))
        · rw [ite_eq_left (by omega)]
        · split_ifs
          · positivity
          · exact le_rfl
      have h7 : w a ≤ W / 2 ^ k₀ := by
        refine (hw a).trans (div_le_div_of_nonneg_left hW (by positivity) ?_)
        exact_mod_cast h1
      simp only [hc]
      linarith
    exact_mod_cast hca
  refine (hN.mono _ _ hRpsd hRQ).trans ?_
  refine (hN.sum_le (range K) (fun k => W / 2 ^ k) Q fun k _ => by positivity).trans ?_
  have h1 : ∀ k ∈ range K, W / 2 ^ k * N (Q k) ≤ W * min (4 * A * 2 ^ k) (B / 2 ^ k) := by
    intro k _
    have h := hball (2 ^ (k + 1) - 1)
    have e : (1 : ℝ) + ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 ^ (k + 1) := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    rw [e] at h
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have e2 : min (4 * A * 2 ^ k) (B / 2 ^ k) = min (A * (2 ^ (k + 1)) ^ 2) B / 2 ^ k := by
      rw [← min_div_div_right h2.le]
      congr 1
      rw [eq_div_iff h2.ne']
      ring
    rw [e2]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_min_two_pow_le (by positivity) hB K) hW).trans_eq ?_
  have e : √(4 * A * B) = 2 * √(A * B) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  ring

/-- The far bound of a weighted Gram sum anchored at `u`, with weights anchored at `v` ((10.34)). -/
lemma far_le {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N) {α : Type} [Fintype α]
    (P : α → Matrix (Fin M) (Fin M) ℂ) (fu fv w : α → ℝ) {V W F : ℝ} (hfv : ∀ a, 0 ≤ fv a)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ W * fv a) (hPn : ∀ a, N (P a) ≤ V * fu a)
    (hNP : ∀ a, 0 ≤ N (P a)) (hF : ∑ a, fu a * fv a ≤ F) :
    N (∑ a, ((w a : ℝ) : ℂ) • P a) ≤ W * V * F := by
  refine (hN.sum_le univ w P fun a _ => hw0 a).trans ?_
  have h : ∀ a ∈ univ, w a * N (P a) ≤ W * V * (fu a * fv a) := fun a _ =>
    (mul_le_mul (hw a) (hPn a) (hNP a) (mul_nonneg hW (hfv a))).trans_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hF (mul_nonneg hW hV)

/-- The near bound of a weighted Gram sum over the sites of `Λ`, anchored at `u`, with weights anchored at `v`
((10.35)). -/
lemma near_le {N : Matrix (Fin M) (Fin M) ℂ → ℝ} (hN : IsMonoSize N) {Λ : Finset (Fin 3 → ℤ)}
    (P : Λ → Matrix (Fin M) (Fin M) ℂ) (hP : ∀ a, (P a).PosSemidef) (u v : Fin 3 → ℤ) (fu w : Λ → ℝ)
    {V W U : ℝ} (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U) (hfu : ∀ a : Λ, fu a ≤ (1 + (supDist u a.1 : ℝ))⁻¹)
    (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a : Λ, w a ≤ W / (1 + (supDist a.1 v : ℝ))) (hPn : ∀ a, N (P a) ≤ V * fu a)
    (hsum : ∀ s : Finset Λ, N (∑ a ∈ s, P a) ≤ ∑ a ∈ s, N (P a)) (hU' : ∀ s : Finset Λ, N (∑ a ∈ s, P a) ≤ U) :
    N (∑ a, ((w a : ℝ) : ℂ) • P a) ≤ 8 * W * √(247 * V * U) := by
  refine shell_le hN P hP (fun a : Λ => supDist a.1 v) w hW (mul_nonneg (by norm_num) hV) hU hw0 hw fun r => ?_
  refine le_min ((hsum _).trans ?_) (hU' _)
  set s := univ.filter (fun a : Λ => supDist a.1 v ≤ r) with hs
  have h1 : ∑ a ∈ s, N (P a) ≤ V * ∑ a ∈ s, (1 + (supDist u a.1 : ℝ))⁻¹ := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => (hPn a).trans (mul_le_mul_of_nonneg_left (hfu a) hV)
  have h2 : ∑ a ∈ s, (1 + (supDist u a.1 : ℝ))⁻¹ ≤ 247 * (1 + (r : ℝ)) ^ 2 := by
    have h := sum_inv_supDist_le u v r (s.map (Function.Embedding.subtype _)) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
      exact (mem_filter.1 hb).2)
    rwa [sum_map] at h
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hV).trans_eq ?_)
  ring

end QD.M6Bracket
