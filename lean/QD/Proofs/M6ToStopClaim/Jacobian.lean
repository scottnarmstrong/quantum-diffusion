module

public import QD.Proofs.M6ToStopClaim.Basic
public import QD.Statements.M6.M6Profiles
public import QD.Lib.BranchSolves

/-!
# The Jacobian at the walk kernel ((10.12))
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
open Finset

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The Jacobian -/

@[expose] noncomputable def rhoOf (κ : ℝ) : ℝ := √(1 - 8 * κ ^ 2 / 9)

@[expose] noncomputable def refC (κ : ℝ) : ℝ := 2 * (1 - rhoOf κ)⁻¹

@[expose] noncomputable def decC (κ : ℝ) : ℝ := refC κ * (1 + (rhoOf κ)⁻¹)

lemma rho_facts {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) :
    0 < rhoOf κ ∧ rhoOf κ < 1 ∧ 0 < refC κ ∧ 0 < decC κ := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have h0 : 0 < rhoOf κ := Real.sqrt_pos.2 (by linarith)
  have h2 : rhoOf κ ^ 2 = 1 - 8 * κ ^ 2 / 9 := Real.sq_sqrt (by linarith)
  have h1 : rhoOf κ < 1 := by nlinarith only [h2, hκ2, h0]
  have h3 : 0 < refC κ := mul_pos two_pos (inv_pos.2 (by linarith))
  exact ⟨h0, h1, h3, mul_pos h3 (by have := inv_pos.2 h0; linarith)⟩

lemma jacobian_ref {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hS : WalkData S B) {m : ℂ}
    {κ s : ℝ} (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) (hm : ‖m‖ ≤ 1) (hmim : κ ≤ m.im)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ J₀ : Matrix Λ Λ ℂ, J₀ * (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m m * cplx S)) = 1 ∧
      (∀ x y : Λ, ‖J₀ x y‖ ≤ decC κ * rhoOf κ ^ dist3 x y) ∧ ‖J₀‖ ≤ 2 * refC κ := by
  obtain ⟨hρ0, hρ1, hr0, -⟩ := rho_facts hκ hκ1
  set a : ℂ := m * m with ha
  have hm0 : m ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hmim
    linarith
  have ha0 : a ≠ 0 := mul_ne_zero hm0 hm0
  have han : ‖a‖ ≤ 1 := by
    rw [ha, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hm
  have hare : a.re ≤ 1 - 2 * κ ^ 2 := by
    have h1 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    have h2 : κ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hκ.le hmim 2
    rw [ha, Complex.mul_re]
    nlinarith only [h1, h2]
  have hsa : ‖(s : ℂ) * a‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans han
  have hsare : ((s : ℂ) * a).re ≤ 1 - 2 * κ ^ 2 := by
    rw [Complex.re_ofReal_mul]
    rcases le_total 0 a.re with h | h
    · exact (mul_le_of_le_one_left h hs1).trans hare
    · exact (mul_nonpos_of_nonneg_of_nonpos hs0 h).trans (by linarith)
  obtain ⟨hR, hRn, hRe⟩ := ref_inverse hS.repr hS.Bnorm hS.Brange han hare hκ hκ1
  obtain ⟨hP, -, -⟩ := ref_inverse hS.repr hS.Bnorm hS.Brange hsa hsare hκ hκ1
  set R := (1 - a • cplx S)⁻¹ with hRd
  set P := 1 - ((s : ℂ) * a) • cplx S with hPd
  have hRdet : IsUnit (1 - a • cplx S).det := (Matrix.isUnit_iff_isUnit_det _).1 hR
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hK : walkKernel S s m m = a • P⁻¹ := by
    unfold walkKernel walkLambda
    rw [← ha]
    refine Matrix.inv_eq_right_inv ?_
    have e : a⁻¹ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S = a⁻¹ • P := by
      rw [hPd, smul_sub, smul_smul]
      congr 2
      field_simp
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul,
      Matrix.mul_nonsing_inv _ hPdet]
  refine ⟨R * P, ?_, fun x y => ?_, ?_⟩
  · have e : P * (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m m * cplx S)) = 1 - a • cplx S := by
      rw [hK, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul, smul_smul, hPd]
      push_cast
      module
    rw [Matrix.mul_assoc, e, hRd, Matrix.nonsing_inv_mul _ hRdet]
  · have e : (R * P) x y = R x y - ∑ w, R x w * (((s : ℂ) * a) * (S w y : ℂ)) := by
      rw [hPd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
      rfl
    have h2 : ‖∑ w, R x w * (((s : ℂ) * a) * (S w y : ℂ))‖
        ≤ refC κ * (rhoOf κ)⁻¹ * rhoOf κ ^ dist3 x y := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w, ‖R x w * (((s : ℂ) * a) * (S w y : ℂ))‖
          ≤ ∑ w, refC κ * (rhoOf κ)⁻¹ * rhoOf κ ^ dist3 x y * S y w := by
            refine sum_le_sum fun w _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg w y),
              hS.symm w y]
            rcases eq_or_ne (S y w) 0 with h0 | h0
            · simp [h0]
            have h3 : dist3 x y ≤ dist3 x w + 1 :=
              (dist3_triangle x w y).trans (Nat.add_le_add_left (dist3_comm w y ▸ hS.range y w h0) _)
            have h4 : rhoOf κ ^ dist3 x w ≤ (rhoOf κ)⁻¹ * rhoOf κ ^ dist3 x y := by
              rw [inv_mul_eq_div, le_div_iff₀ hρ0, ← pow_succ]
              exact pow_le_pow_of_le_one hρ0.le hρ1.le h3
            have h5 : ‖R x w‖ ≤ refC κ * rhoOf κ ^ dist3 x w := hRe x w
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (hS.nonneg y w)
            refine (mul_le_of_le_one_right (norm_nonneg _) hsa).trans (h5.trans ?_)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h4 hr0.le
        _ = _ := by rw [← mul_sum, hS.row, mul_one]
    have h1 : ‖R x y‖ ≤ refC κ * rhoOf κ ^ dist3 x y := hRe x y
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    unfold decC
    ring
  · have hPn : ‖P‖ ≤ 2 := by
      rw [hPd]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
      have h2 : ‖((s : ℂ) * a) • cplx S‖ ≤ 1 := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hsa).trans hS.norm
      linarith
    have hRn' : ‖R‖ ≤ refC κ := hRn
    exact (norm_mul_le _ _).trans ((mul_le_mul hRn' hPn (norm_nonneg _) hr0.le).trans_eq
      (mul_comm _ _))

@[expose] noncomputable def nC (κ q E₀ : ℝ) : ℝ := decC κ * 2 ^ (q + 1) * E₀

/-- The Jacobian at a matrix `X` close to the walk kernel on the scale of the profile. -/
lemma jacobian {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hS : WalkData S B) {m : ℂ}
    {κ s η Cpr q ε E₀ Cf Cv : ℝ} (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) (hm : ‖m‖ ≤ 1)
    (hmim : κ ≤ m.im) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hpos : 0 < 1 - s + η) (hC : 1 ≤ Cpr) (hq : 10003 ≤ q) (hε : 0 ≤ ε) (hE₀ : 0 < E₀)
    (hexp : ∀ (T : Finset (Fin 3 → ℤ)) (y : Fin 3 → ℤ),
      ∑ w ∈ T, rhoOf κ ^ supDist w y * (1 + (supDist w y : ℝ)) ^ (q + 1) ≤ E₀)
    (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hprof : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x : Λ,
      ∑ y : Λ, prof Cpr q h x y ≤ Cf * h ^ 2 ∧
      ∀ y : Λ, ∑ u : Λ, prof Cpr q h x u * prof Cpr q h u y ≤ Cv * h ^ 2 * prof Cpr q h x y)
    (hsmall : 2 * nC κ q E₀ * (Cf + Cv) * ε ≤ 1)
    (X : Matrix Λ Λ ℂ) (hX : ∀ x y, ‖(X - walkKernel S s m m) x y‖
      ≤ ε * prof Cpr q (heightLength (1 - s) η) x y) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) ∧
      (∀ x y, ‖(1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))⁻¹ x y‖ ≤ decC κ * rhoOf κ ^ dist3 x y
        + 2 * decC κ * E₀ * nC κ q E₀ * (1 - s) * ε * prof Cpr q (heightLength (1 - s) η) x y) ∧
      ‖(1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))⁻¹‖ ≤ 4 * refC κ := by
  obtain ⟨hρ0, hρ1, hr0, hd0⟩ := rho_facts hκ hκ1
  obtain ⟨hh, h2, -⟩ := height_facts hs0 hs1 hη1 hpos
  obtain ⟨J₀, hJ, hJe, hJn⟩ := jacobian_ref hS hκ hκ1 hm hmim hs0 hs1
  set h := heightLength (1 - s) η with hhd
  have hh2 : (1 : ℝ) / 2 ≤ h := by
    refine le_trans ?_ hh
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hL : 1 ≤ Cpr * q * h := by
    have h1 : 10003 ≤ Cpr * q := by nlinarith only [hC, hq]
    nlinarith only [h1, hh2]
  have hτh : (1 - s) * h ^ 2 ≤ 1 := by
    rw [h2, ← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hsm : ∀ W : ℝ, 0 ≤ W → W ≤ Cf + Cv → nC κ q E₀ * ε * W ≤ 1 / 2 := by
    intro W _ hW
    have h0 : 0 ≤ nC κ q E₀ * ε := by
      unfold nC
      positivity
    have := mul_le_mul_of_nonneg_left hW h0
    linear_combination this + (1 / 2) * hsmall
  obtain ⟨h1, h3, h4⟩ := jacobian_step (Cpr := Cpr) (q := q) (h := h) (X := X)
    (K := walkKernel S s m m) (J₀ := J₀) (τ := 1 - s) (ε := ε) (ρ := rhoOf κ) (C₀ := decC κ)
    (E₀ := E₀) (Cs := Cf) (Cv := Cv) (h2 := h ^ 2) hS.nonneg hS.symm hS.row hS.range hL
    (by linarith) (by linarith) hε hρ0.le hd0.le hτh hCf hCv hJ hJe hX hE₀.le
    (fun x => by
      have := hexp Λ x.1
      rw [← sum_coe_sort Λ] at this
      simp only [fun w : Λ => QD.Lib.SupDist.supDist_comm w.1 x.1] at this
      exact this)
    (fun x => (hprof h hh x).1) (fun x y => (hprof h hh x).2 y)
    (hsm Cf hCf (by linarith)) (hsm Cv hCv (by linarith))
  refine ⟨h1, fun x y => (h3 x y).trans (add_le_add_left (hJe x y) _), h4.trans ?_⟩
  linarith

lemma profile_data (hprof : QD.M6Profiles.Stmt) {Cpr : ℝ} (hC : 1 ≤ Cpr) {q : ℝ}
    (hq : 10003 ≤ q) :
    ∃ Cf Cv : ℝ, 0 < Cf ∧ 0 < Cv ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (h : ℝ), 1 / √2 ≤ h → ∀ x : Λ,
      ∑ y : Λ, prof Cpr q h x y ≤ Cf * h ^ 2 ∧
      ∀ y : Λ, ∑ u : Λ, prof Cpr q h x u * prof Cpr q h u y ≤ Cv * h ^ 2 * prof Cpr q h x y := by
  obtain ⟨Cf, hCf, h1⟩ := hprof Cpr hC
  obtain ⟨Cv, hCv, h2, -⟩ := h1 q (by linarith)
  refine ⟨Cf, Cv, hCf, hCv, fun Λ h hh x => ?_⟩
  obtain ⟨hs, hc, -⟩ := h2 Λ h hh
  refine ⟨?_, fun y => ?_⟩
  · unfold prof
    rw [sum_coe_sort Λ (fun y => M6.sqProfile Cpr q h x.1 y)]
    exact (hs x.1).1
  · unfold prof
    rw [sum_coe_sort Λ (fun u => M6.sqProfile Cpr q h x.1 u * M6.sqProfile Cpr q h u y.1)]
    refine (hc x.1 y.1).1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hCv.le

lemma threshold {κ q E₀ Cf Cv : ℝ} (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) (hE₀ : 0 < E₀)
    (hCf : 0 < Cf) (hCv : 0 < Cv) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ κ / 2 ∧
      2 * nC κ q E₀ * (Cf + Cv) * (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := by
  obtain ⟨-, -, -, hd0⟩ := rho_facts hκ hκ1
  have hK : 0 < 2 * nC κ q E₀ * (Cf + Cv) := by
    unfold nC
    positivity
  obtain ⟨M₀, hM⟩ := eventually_small (lt_min (half_pos hκ) (inv_pos.2 hK))
  refine ⟨M₀, fun M h => ⟨(hM M h).1, (hM M h).2.trans (min_le_left _ _), ?_⟩⟩
  have := mul_le_mul_of_nonneg_left ((hM M h).2.trans (min_le_right _ _)) hK.le
  rwa [mul_inv_cancel₀ hK.ne'] at this

end QD.M6ToStopClaim
