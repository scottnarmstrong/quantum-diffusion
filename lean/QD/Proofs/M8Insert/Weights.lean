module

public import QD.Proofs.M8Insert.Boxes
public import QD.Lib.M8Shared
public import QD.Lib.M8Sizes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.6: the weights

The bounds of the box weights `Ψ_Q` from those of
`Ψ̂`, the multipliers of boxes of side `≲ h̃`, and the conditions on the large length.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open Filter QD.Lib.M8Shared QD.Lib.M8Sizes
open QD.Lib.TruncatedPart (mem_layerEnlarge_bounds)
open QD.Lib.TruncatedPartExposed (boxIncl norm_boxIncl_le)

namespace QD.M8Insert

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The weight of one box -/

/-- The projection at a site of a box. -/
lemma boxSiteProj_facts (Q : Finset (Fin 3 → ℤ)) (w : M8.BoxSites Λ Q) :
    (siteProj M w : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)ᴴ = siteProj M w ∧
      ‖(siteProj M w : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)‖ ≤ 1 := by
  refine ⟨Matrix.isHermitian_diagonal_iff.2 fun p => ?_, norm_diagonal_le_of zero_le_one fun p => ?_⟩
  · split_ifs
    exacts [IsSelfAdjoint.one ℂ, IsSelfAdjoint.zero ℂ]
  · split_ifs <;> simp

/-- The bounds of `Ψ_Q = Id + ∑ S^* ι^*Ψ̂ι S` from those of `Ψ̂` (proof of Lemma 13.6). -/
lemma boxWeight_facts {Q : Finset (Fin 3 → ℤ)} {xQ : Fin 3 → ℤ} {γ : ℕ → ℝ} {q : ℕ}
    {Ψh : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨh : Ψh.PosSemidef) {a : ℝ} (ha : ‖Ψh‖ ≤ a) {b : ℝ}
    (hb : ∀ x : Λ, ‖siteProj M x * Ψh * siteProj M x‖ ≤ b)
    (hS : ∀ k, ‖(M8.boxMultiplier Q xQ γ k : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)‖ ≤ 1) :
    let W := M8.boxWeight (M := M) (Λ := Λ) Q xQ γ q Ψh
    W.PosDef ∧
      (∀ k ∈ M8.ordersUpTo q,
        (W - (M8.boxMultiplier Q xQ γ k)ᴴ * ((boxIncl M Λ Q)ᴴ * Ψh * boxIncl M Λ Q) *
          M8.boxMultiplier Q xQ γ k).PosSemidef) ∧
      ‖W‖ ≤ 1 + (M8.ordersUpTo q).card * a ∧
      ∀ w : M8.BoxSites Λ Q, ‖siteProj M w * W * siteProj M w‖ ≤ 1 + (M8.ordersUpTo q).card * b := by
  intro W
  set E := boxIncl M Λ Q with hE
  set S : (Fin 3 → ℕ) → Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ :=
    fun k => M8.boxMultiplier Q xQ γ k with hSdef
  have hW : W = 1 + ∑ k ∈ M8.ordersUpTo q, (S k)ᴴ * (Eᴴ * Ψh * E) * S k := by
    simp only [W, M8.boxWeight, boxRestrict_eq, hE, hSdef]
  have hterm : ∀ k, ((S k)ᴴ * (Eᴴ * Ψh * E) * S k).PosSemidef := fun k =>
    (hΨh.conjTranspose_mul_mul_same E).conjTranspose_mul_mul_same (S k)
  have hone : ∀ (m : Type) [Fintype m] [DecidableEq m], ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    intro m _ _
    rw [← Matrix.diagonal_one]
    exact norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have hone' : ‖(1 : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have hE1 : ‖E‖ ≤ 1 := norm_boxIncl_le Q
  have hcomp : ∀ X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖Eᴴ * X * E‖ ≤ ‖X‖ := by
    intro X
    refine (Matrix.l2_opNorm_mul _ _).trans (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg X) hE1))
    refine mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) hE1
  have hsand : ∀ (k) (X : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ), ‖(S k)ᴴ * X * S k‖ ≤ ‖X‖ := by
    intro k X
    refine (norm_mul_le _ _).trans (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg X) (hS k)))
    refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) (hS k)
  have hsum : ∀ (F : (Fin 3 → ℕ) → Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ) (c : ℝ),
      (∀ k, ‖F k‖ ≤ c) → ‖∑ k ∈ M8.ordersUpTo q, F k‖ ≤ (M8.ordersUpTo q).card * c := by
    intro F c hF
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hF k).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, fun k hk => ?_, ?_, fun w => ?_⟩
  · rw [hW]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum _ fun k _ => hterm k)
  · change (W - (S k)ᴴ * (Eᴴ * Ψh * E) * S k).PosSemidef
    have e : W - (S k)ᴴ * (Eᴴ * Ψh * E) * S k =
        1 + ∑ k' ∈ (M8.ordersUpTo q).erase k, (S k')ᴴ * (Eᴴ * Ψh * E) * S k' := by
      rw [hW, ← Finset.sum_erase_add _ _ hk]
      abel
    rw [e]
    exact Matrix.PosSemidef.one.add (Matrix.posSemidef_sum _ fun k' _ => hterm k')
  · rw [hW]
    refine (norm_add_le _ _).trans (add_le_add hone' (hsum _ _ fun k => ?_))
    exact (hsand k _).trans ((hcomp Ψh).trans ha)
  · set P : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ := siteProj M w with hP
    have hP1 : ‖P‖ ≤ 1 := (boxSiteProj_facts Q w).2
    have hPH : Pᴴ = P := (boxSiteProj_facts Q w).1
    have hPS : ∀ k, S k * P = P * S k := by
      intro k
      simp only [hSdef, hP, M8.boxMultiplier, siteProj, Matrix.diagonal_mul_diagonal, mul_comm]
    have hPE : E * P = siteProj M w.1 * E := boxIncl_mul_siteProj Q w
    have hEP : P * Eᴴ = Eᴴ * siteProj M w.1 := by
      have h := congrArg Matrix.conjTranspose hPE
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, conjTranspose_siteProj] at h
    have e : ∀ k, P * ((S k)ᴴ * (Eᴴ * Ψh * E) * S k) * P =
        (S k)ᴴ * (Eᴴ * (siteProj M w.1 * Ψh * siteProj M w.1) * E) * S k := by
      intro k
      have h1 : P * (S k)ᴴ = (S k)ᴴ * P := by
        have h := congrArg Matrix.conjTranspose (hPS k)
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH] at h
      calc P * ((S k)ᴴ * (Eᴴ * Ψh * E) * S k) * P = (P * (S k)ᴴ) * (Eᴴ * Ψh * E) * (S k * P) := by
            simp only [Matrix.mul_assoc]
        _ = (S k)ᴴ * ((P * Eᴴ) * Ψh * (E * P)) * S k := by
            rw [h1, hPS]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hEP, hPE]
            simp only [Matrix.mul_assoc]
    rw [hW, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hsum _ _ fun k => ?_))
    · exact (norm_mul_le _ _).trans ((mul_le_mul hP1 hP1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    · rw [e]
      exact (hsand k _).trans ((hcomp _).trans (hb w.1))

/-- `‖W P‖² ≤ ‖W‖ ‖P W P‖` for `W ≻ 0` and a Hermitian `P`. -/
lemma norm_mul_sq_le {n : Type*} [Fintype n] [DecidableEq n] {W P : Matrix n n ℂ} (hW : W.PosDef) (hP : Pᴴ = P) :
    ‖W * P‖ ^ 2 ≤ ‖W‖ * ‖P * W * P‖ := by
  obtain ⟨-, hQ, hQQ, -, -, -⟩ := cfc_sqrt_facts hW
  set Q := cfc Real.sqrt W
  have h1 : ‖Q‖ ^ 2 = ‖W‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hQ, hQQ]
  have h2 : ‖Q * P‖ ^ 2 = ‖P * W * P‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, hQ, hP, ← hQQ]
    simp only [Matrix.mul_assoc]
  have h3 : ‖W * P‖ ≤ ‖Q‖ * ‖Q * P‖ := by
    rw [← hQQ, Matrix.mul_assoc]
    exact norm_mul_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
  rw [mul_pow, h1, h2]

/-! ### The multipliers of the boxes -/

/-- With `γ` of (7.16) the multipliers `(x - x_Q)^k / γ_{|k|}` of boxes of side `≲ h̃` have norm at most one. -/
lemma norm_boxMultiplier_le_one {N qStar : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)} {xQ : Fin N → Fin 3 → ℤ}
    {c₁ C₁ hT ℓin : ℝ} (hC₁ : 0 ≤ C₁) (hT1 : 1 ≤ hT) (hL1 : 1 ≤ ℓin) (hrpow : C₁ + 1 ≤ ℓin ^ ((2 : ℝ) / 10 ^ 8))
    (hsides : ∀ i, ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ B i = box lo hi ∧
      ∀ k, c₁ * hT ≤ (boxSide lo hi k : ℝ) ∧ (boxSide lo hi k : ℝ) ≤ C₁ * hT)
    (hcorner : ∀ i, ∃ lo hi : Fin 3 → ℤ, M8.layerEnlarge Λ (B i) = box lo hi ∧ ∀ k, xQ i k = lo k ∨ xQ i k = hi k)
    (hγ : ∀ j, 0 < M3.jumpDenominators ℓin hT qStar j) (i : Fin N) (k : Fin 3 → ℕ) :
    ‖(M8.boxMultiplier (M8.layerEnlarge Λ (B i)) (xQ i) (M3.jumpDenominators ℓin hT qStar) k :
      Matrix (M8.BoxSites Λ (M8.layerEnlarge Λ (B i)) × Fin M) (M8.BoxSites Λ (M8.layerEnlarge Λ (B i)) × Fin M) ℂ)‖ ≤ 1 := by
  have hL0 : 0 < ℓin := by linarith
  have hr : ∀ x ∈ M8.layerEnlarge Λ (B i), ∀ c, |((x c - xQ i c : ℤ) : ℝ)| ≤ (C₁ + 1) * hT := by
    intro x hx c
    obtain ⟨lo, hi, -, hBi, hside⟩ := hsides i
    obtain ⟨lo', hi', hbox', hc'⟩ := hcorner i
    have hxQ : xQ i ∈ M8.layerEnlarge Λ (B i) := by
      have hx' : x ∈ box lo' hi' := hbox' ▸ hx
      rw [box, Finset.mem_Icc] at hx'
      rw [hbox', box, Finset.mem_Icc]
      have hle : ∀ d, lo' d ≤ hi' d := fun d => le_trans (hx'.1 d) (hx'.2 d)
      constructor
      · intro d
        rcases hc' d with h | h <;> rw [h]
        exact hle d
      · intro d
        rcases hc' d with h | h <;> rw [h]
        exact hle d
    rw [hBi] at hx hxQ
    have h1 := mem_layerEnlarge_bounds hx c
    have h2 := mem_layerEnlarge_bounds hxQ c
    have h3 : |x c - xQ i c| ≤ boxSide lo hi c + 1 := by
      rw [boxSide, abs_le]
      omega
    have h4 : |((x c - xQ i c : ℤ) : ℝ)| ≤ (boxSide lo hi c : ℝ) + 1 := by exact_mod_cast h3
    have h5 := (hside c).2
    linarith
  have hγr : ∀ n, ((C₁ + 1) * hT) ^ n ≤ M3.jumpDenominators ℓin hT qStar n := by
    intro n
    have h1 : (C₁ + 1) ^ n ≤ ℓin ^ (2 / 10 ^ 8 * (n : ℝ) + 10 * ((n - qStar : ℕ) : ℝ)) := by
      refine (pow_le_pow_left₀ (by linarith) hrpow n).trans ?_
      rw [← Real.rpow_mul_natCast hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (le_add_of_nonneg_right (by positivity))
    have h2 : (1 : ℝ) ≤ (n.factorial : ℝ) ^ (if qStar < n then 2 else 0) :=
      one_le_pow₀ (by exact_mod_cast n.factorial_pos)
    have hT0 : 0 ≤ hT := by linarith
    rw [mul_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hT0 _)).trans
      (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hT0 _) (Real.rpow_nonneg hL0.le _)) h2)
  exact norm_boxMultiplier_le hγ hγr hr k

/-! ### The numbers of parameters and orders -/

lemma orders_bounds {ℓ ℓin Cvol t : ℝ} (qStar : ℕ) (hL1 : 1 ≤ ℓin) (hCvol : 0 ≤ Cvol) (hℓ0 : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol) (hℓC : ℓ ≤ ℓin ^ Cvol) (hlog1 : 1 ≤ Real.log ℓin) :
    (M8.jFin ℓ ℓin : ℝ) + 1 ≤ ((qStar : ℝ) + 10 + 6 * Cvol) * Real.log ℓin ∧
      ((qStar + 3 * M8.correctionsFrom ℓ ℓin t : ℕ) : ℝ) + 1 ≤ ((qStar : ℝ) + 10 + 6 * Cvol) * Real.log ℓin := by
  have h1 := (jFin_facts hL1 hCvol hℓ0 hℓ2).1
  have h2 := correctionsFrom_le (t := t) hL1 hCvol hℓC
  have h3 : ((qStar : ℝ) + 10) * 1 ≤ ((qStar : ℝ) + 10) * Real.log ℓin := mul_le_mul_of_nonneg_left hlog1 (by positivity)
  have h4 : ((qStar : ℝ) + 10 + 6 * Cvol) * Real.log ℓin = ((qStar : ℝ) + 10) * Real.log ℓin + 6 * Cvol * Real.log ℓin := by
    ring
  have h5 := mul_nonneg hCvol (show 0 ≤ Real.log ℓin by linarith)
  have h6 := Nat.cast_nonneg (α := ℝ) qStar
  refine ⟨by linarith, ?_⟩
  push_cast
  linarith

/-- The conditions on the large length `L`. -/
lemma eventually_large (K A E c : ℝ) :
    ∀ᶠ L : ℝ in atTop, 28 ≤ L ∧ c ≤ L ^ ((2 : ℝ) / 10 ^ 8) ∧ 1600 * K ^ 4 ≤ L ∧ 2 * (K * Real.log L) ^ 3 ≤ L ∧
      A ≤ L ∧ E ≤ L := by
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 10 ^ 8 by norm_num)).eventually_ge_atTop c
  have h2 := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (2 * K ^ 3)).def one_pos
  filter_upwards [eventually_ge_atTop (28 : ℝ), h1, eventually_ge_atTop (1600 * K ^ 4), h2, eventually_ge_atTop A,
    eventually_ge_atTop E] with L h28 h1 h3 h2 h4 h5
  refine ⟨h28, h1, h3, ?_, h4, h5⟩
  rw [one_mul, id, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at h2
  have e : 2 * (K * Real.log L) ^ 3 = 2 * K ^ 3 * Real.log L ^ 3 := by ring
  rw [e]
  exact (Real.le_norm_self _).trans h2

end QD.M8Insert
