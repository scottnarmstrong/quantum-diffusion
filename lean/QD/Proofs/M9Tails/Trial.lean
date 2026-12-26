module

public import QD.Proofs.M9Tails.Range
public import QD.Lib.M9RemovalWeighted
public import QD.Lib.M9RemovalProfile

/-!
# Lemma 14.18: the trial series

"In the trial series of Lemma 14.17 truncate the number of terms by its geometric block bound and then each factor `G'` by
these tails. The range is at most `J^{1+γ₄/10}`."

With `A = G⁻¹` and `A' = A + diag(d)` (`d = τ S(g - g̃)`, so `A'` is the matrix of `G'`): the weighted bound `‖G_{xy}‖ ≤ K P(x,y)`
of (14.28) gives `A'` invertible with `‖G'_{xy}‖ ≤ 2K P(x,y)` (the trial inverse from `G` with the insertion `-d`), and
`G = ∑_{k<n} (G' diag d)^k G' + (G' diag d)^n G` with the last term at most `(2ρ₀)^n 4K P`, `ρ₀ = 2 C_p s K`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

open QD.Lib.M9RemovalWeighted

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- (14.31) for the profile: the longer of the two distances is at least half of `|x - y|`. -/
lemma profile_product {Cpr q J : ℝ} (hL : 0 < Cpr * q * J) (hq : 0 ≤ q) (x u y : Fin 3 → ℤ) :
    profile Cpr q J x u * profile Cpr q J u y ≤
      (2 : ℝ) ^ ((q + 1) / 2) * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y) := by
  have hp := QD.Lib.M9RemovalProfile.profile_pos hL
  have htri : (supDist x y : ℝ) ≤ supDist x u + supDist u y := by exact_mod_cast QD.Lib.Walk.supDist_triangle x u y
  have hC : 0 ≤ (2 : ℝ) ^ ((q + 1) / 2) * profile Cpr q J x y := mul_nonneg (by positivity) (hp _ _).le
  rcases le_total (supDist u y : ℝ) (supDist x u) with h | h
  · have h1 := QD.Lib.M9RemovalProfile.profile_le_scale one_le_two hq hL (x := x) (y := y) (u := x) (v := u)
      (by linarith)
    calc profile Cpr q J x u * profile Cpr q J u y ≤ (2 : ℝ) ^ ((q + 1) / 2) * profile Cpr q J x y * profile Cpr q J u y :=
          mul_le_mul_of_nonneg_right h1 (hp _ _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hp x u]) hC
  · have h1 := QD.Lib.M9RemovalProfile.profile_le_scale one_le_two hq hL (x := x) (y := y) (u := u) (v := y)
      (by linarith)
    calc profile Cpr q J x u * profile Cpr q J u y ≤ profile Cpr q J x u * ((2 : ℝ) ^ ((q + 1) / 2) * profile Cpr q J x y) :=
          mul_le_mul_of_nonneg_left h1 (hp _ _).le
      _ = (2 : ℝ) ^ ((q + 1) / 2) * profile Cpr q J x y * profile Cpr q J x u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hp u y]) hC

section Trial

variable {P : Λ → Λ → ℝ} {Cp s K : ℝ} {d : Λ → ℂ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  (hA : IsUnit A) (hP : ∀ x y, 0 < P x y) (hprod : ∀ x u y, P x u * P u y ≤ Cp * P x y * (P x u + P u y))
  (hrow : ∀ x, ∑ u, P x u * ‖d u‖ ≤ s) (hcol : ∀ y, ∑ u, P u y * ‖d u‖ ≤ s) (hK : 0 ≤ K)
  (hG : ProfBound P K A⁻¹) (hρ : 2 * Cp * s * K ≤ 1 / 4) (hCp : 0 ≤ Cp) (hs : 0 ≤ s)

lemma orbDiag_neg : orbDiag (M := M) (fun u => -d u) = -orbDiag d := by
  ext p q
  simp [orbDiag, Matrix.diagonal_apply]
  split_ifs <;> simp

include hA hP hprod hrow hcol hK hG hρ hCp hs in
/-- `G' = (A + diag d)⁻¹` exists, with the weighted bound `2K`. -/
lemma trial_back : IsUnit (A + orbDiag d) ∧ ProfBound P (2 * K) (A + orbDiag d)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hAG : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hGA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hu
  have hrow' : ∀ x, ∑ u, P x u * ‖(fun u => -d u) u‖ ≤ s := fun x => by simpa using hrow x
  have hcol' : ∀ y, ∑ u, P u y * ‖(fun u => -d u) u‖ ≤ s := fun y => by simpa using hcol y
  have e : A - orbDiag (M := M) (fun u => -d u) = A + orbDiag d := by rw [orbDiag_neg, sub_neg_eq_add]
  have hρ1 : 2 * Cp * s * K < 1 := by linarith
  have hρ0 : 0 ≤ 2 * Cp * s * K := by positivity
  refine ⟨e ▸ isUnit_sub hAG hGA hP hprod hrow' hcol' hK hG hρ1, ?_⟩
  rw [← e]
  refine (inv_bound hAG hGA hP hprod hrow' hcol' hK hG hρ1).mono ?_ fun x y => (hP x y).le
  rw [div_le_iff₀ (by linarith)]
  nlinarith

include hA hP hprod hrow hcol hK hG hρ hCp hs in
/-- **The trial series** with `n` terms and the bound of its last term. -/
lemma trial_series (n : ℕ) :
    A⁻¹ = ∑ k ∈ range n, ((A + orbDiag d)⁻¹ * orbDiag d) ^ k * (A + orbDiag d)⁻¹ +
        ((A + orbDiag d)⁻¹ * orbDiag d) ^ n * A⁻¹ ∧
      ProfBound P ((2 * (2 * Cp * s * K)) ^ n * (4 * K)) (((A + orbDiag d)⁻¹ * orbDiag d) ^ n * A⁻¹) := by
  obtain ⟨hU, hG'⟩ := trial_back hA hP hprod hrow hcol hK hG hρ hCp hs
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have hAG : (A + orbDiag d) * (A + orbDiag d)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hGA : (A + orbDiag d)⁻¹ * (A + orbDiag d) = 1 := Matrix.nonsing_inv_mul _ hu
  have e : A + orbDiag d - orbDiag d = A := add_sub_cancel_right A _
  have hA' : IsUnit (A + orbDiag d - orbDiag d) := by rw [e]; exact hA
  have hρ' : 2 * Cp * s * (2 * K) < 1 := by nlinarith
  have hρ0 : 0 ≤ 2 * Cp * s * (2 * K) := by positivity
  constructor
  · have h := inv_eq_series hGA hA' n
    rwa [e] at h
  · have h := series_rem_bound hAG hGA hP hprod hrow hcol (by positivity) hρ0 hG' hρ' n
    rw [e] at h
    refine h.mono ?_ fun x y => (hP x y).le
    have e2 : 2 * Cp * s * (2 * K) = 2 * (2 * Cp * s * K) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith

include hA hP hprod hrow hcol hK hG hρ hCp hs in
/-- **The tails of `G`** from those of `G'`: the trial series with `n` terms has range `n r' + r'`. -/
theorem trial_tails (hP1 : ∀ x y, P x y ≤ 1) {R' r' t' bd U : ℝ} (hG' : Spread R' r' t' (A + orbDiag d)⁻¹)
    (hR0 : 0 ≤ R') (hr' : 0 ≤ r') (ht0 : 0 ≤ t')
    (hd : ∀ u, ‖d u‖ ≤ bd) (hbd : 0 ≤ bd) (hU : 1 ≤ U) (hRU : R' * bd ≤ U) (n : ℕ) :
    BlockTailsAtMost (n * r' + r') (n * (n * U ^ n * (t' * bd) * R' + U ^ n * t') +
      Λ.card * ((2 * (2 * Cp * s * K)) ^ n * (4 * K))) A⁻¹ := by
  obtain ⟨hser, hrem⟩ := trial_series hA hP hprod hrow hcol hK hG hρ hCp hs n
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hD : Spread bd 0 0 (orbDiag (M := M) d) := Spread.orbDiag hd hbd
  have hGD : Spread U r' (t' * bd) ((A + orbDiag d)⁻¹ * orbDiag d) :=
    (hG'.mul hD).mono hRU (by simp) (by simp)
  have hterm : ∀ k ∈ range n, Spread (U ^ n * R') (n * r' + r') (n * U ^ n * (t' * bd) * R' + U ^ n * t')
      (((A + orbDiag d)⁻¹ * orbDiag d) ^ k * (A + orbDiag d)⁻¹) := by
    intro k hk
    have hkn : k ≤ n := (mem_range.1 hk).le
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hp : U ^ k ≤ U ^ n := pow_le_pow_right₀ hU hkn
    refine ((hGD.pow hU (mul_nonneg ht0 hbd) k).mul hG').mono ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right hp hR0
    · have := mul_le_mul_of_nonneg_right hk' hr'
      linarith
    · gcongr
  have hsum := Spread.sum (range n) hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have hc0 : 0 ≤ (2 * (2 * Cp * s * K)) ^ n * (4 * K) :=
    mul_nonneg (pow_nonneg (by positivity) n) (by positivity)
  have hremS : Spread (Λ.card * ((2 * (2 * Cp * s * K)) ^ n * (4 * K))) (n * r' + r')
      (Λ.card * ((2 * (2 * Cp * s * K)) ^ n * (4 * K))) (((A + orbDiag d)⁻¹ * orbDiag d) ^ n * A⁻¹) := by
    have hb : ∀ x y, ‖block (((A + orbDiag d)⁻¹ * orbDiag d) ^ n * A⁻¹) x y‖ ≤ (2 * (2 * Cp * s * K)) ^ n * (4 * K) :=
      fun x y => (hrem x y).trans (mul_le_of_le_one_right hc0 (hP1 x y))
    exact Spread.of_bounds hb (fun x y _ => hb x y) hc0
  have hall := hsum.add hremS
  rw [← hser] at hall
  refine hall.blockTails (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_))
    (mul_nonneg (Nat.cast_nonneg _) hc0))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hU0 n)) (mul_nonneg ht0 hbd)) hR0
  · exact mul_nonneg (pow_nonneg hU0 n) ht0

end Trial

end QD.M9Tails
