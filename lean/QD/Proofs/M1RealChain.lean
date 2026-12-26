module

public import QD.Statements.M1.M1RealChain
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.Continuation
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M1.FormsCompareClaim
public import QD.Lib.MatrixBasics
public import QD.Lib.Transforms
public import QD.Lib.RealTransform

/-!
# Proof of Corollary 5.12

At each step the continuation of the previous pair does not increase the relative error (Proposition 5.9 (E)), and (5.48)
(`FormsCompareClaim`) compares it with the new pair. The two steps are summed.
-/

public section

open scoped Matrix ENNReal

namespace QD.M1RealChain

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- One step: `ε_j ≤ ε_j⁻ + 2C δ_j` when `ε_j⁻ ≤ 1`. -/
theorem step_bound {e e' n : ℝ≥0∞} {C d : ℝ} (hC : 0 < C) (hd : 0 ≤ d) (he : e ≤ 1)
    (h : e' ≤ ENNReal.ofReal (1 + C * d) * e + ENNReal.ofReal C * n + ENNReal.ofReal (C * d)) :
    e' ≤ e + ENNReal.ofReal (2 * C) * (n + ENNReal.ofReal d) := by
  have hCd : 0 ≤ C * d := mul_nonneg hC.le hd
  have h1 : ENNReal.ofReal (1 + C * d) * e ≤ e + ENNReal.ofReal (C * d) := by
    rw [ENNReal.ofReal_add zero_le_one hCd, ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right' he)
  refine h.trans ((add_le_add (add_le_add h1 le_rfl) le_rfl).trans ?_)
  have h2 : ENNReal.ofReal (2 * C) = ENNReal.ofReal C + ENNReal.ofReal C := by
    rw [two_mul, ENNReal.ofReal_add hC.le hC.le]
  rw [h2, ENNReal.ofReal_mul hC.le, mul_add, add_mul, add_mul]
  refine le_trans (le_self_add : _ ≤ _ + ENNReal.ofReal C * n) (le_of_eq ?_)
  ring

/-- **Corollary 5.12**. -/
theorem proof : QD.M1Variational.Stmt → QD.Continuation.Stmt → QD.M1ContinuationClaim.Stmt → QD.FormsCompareClaim.Stmt →
    QD.M1RealChain.Stmt := by
  intro _ hCont _ hForms cstar hcs hcs'
  obtain ⟨C, hC, hcmp⟩ := hForms cstar hcs hcs'
  refine ⟨1 / 4, 2 * C, by norm_num, mul_pos two_pos hC, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E hE hE' k ss v X h0 hmono hk S 𝒬 vs vc τ T Y Good hpair hgood0 hgood
  have hle : ∀ i j, i ≤ j → j ≤ k → ss i ≤ ss j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hmono j (by omega))
  have hlt : ∀ j ≤ k, ss j < 1 := fun j hj => (hle j k hj le_rfl).trans_lt hk
  have hτ : ∀ j ≤ k, 0 < τ j := fun j hj => sub_pos.2 (hlt j hj)
  have hgood' : ∀ j ≤ k, Good j (vc j) (cplx (X j)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact hgood0
    · exact (hgood j hpos hj).1
  have hstep : ∀ j, j + 1 ≤ k →
      relError S (τ (j + 1)) (T (j + 1) (vc (j + 1))) (cplx (X (j + 1))) ≤
        relError S (τ j) (T j (vc j)) (cplx (X j)) + ENNReal.ofReal (2 * C) *
          (relNorm (energyForm S (τ (j + 1)) 0)
              (comparisonC (T (j + 1) (vc (j + 1))) (transfer S (τ (j + 1)) (cplx (X (j + 1)))) -
                comparisonC (T (j + 1) (vc j)) (transfer S (τ (j + 1)) (Y (j + 1)))) +
            ENNReal.ofReal (matOpNorm (T (j + 1) (vc (j + 1)) - T (j + 1) (vc j)))) := by
    intro j hj
    have hj' : j ≤ k := by omega
    have hg := hgood' j hj'
    have hn := hgood (j + 1) (by omega) hj
    have hquarter : ENNReal.ofReal (1 / 4) ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
    have herr : relError S (τ j) (T j (vc j)) (cplx (X j)) ≤ 1 := (le_self_add.trans hg.2).trans hquarter
    have hE4 := hCont.2 cstar hcs hcs' Λ hΛ c hc hdeg 𝒢 E hE hE' (ss j) (ss (j + 1))
      (h0.trans (hle 0 j (Nat.zero_le _) hj')) (hmono j (by omega)) (hlt (j + 1) hj) (v j) (X j)
      (hpair j hj').1 (hpair j hj').2.1 (hpair j hj').2.2 hg.1 herr
    obtain ⟨_, hunitY, _, _, hmon⟩ := hE4
    have hY : Y (j + 1) = continuation S (ss (j + 1) - ss j) (cplx (X j)) := by
      simp only [Y, Nat.add_sub_cancel]
    have hTt : T (j + 1) (vc j) = T j (vc j) :=
      QD.Lib.transformT_time 𝒬 (hτ (j + 1) hj).ne' (hτ j hj').ne' vs (vc j)
    have hminus : relError S (τ (j + 1)) (T (j + 1) (vc j)) (Y (j + 1)) ≤
        relError S (τ j) (T j (vc j)) (cplx (X j)) := by
      rw [hY]
      exact hmon
    have hsmall : ∀ (w : Λ → ℂ) (Z : Matrix Λ Λ ℂ), Good (j + 1) w Z →
        matOpNorm (T (j + 1) w - 1) ≤ 1 / 4 := fun w Z h =>
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (le_add_self.trans h.2)
    have him : ∀ i, ∀ x y, (T (j + 1) (vc i) x y).im = 0 := fun i =>
      QD.Lib.Transforms.transformT_im 𝒢 (τ (j + 1)) (vStarReal E) (v i)
    have h := (hcmp Λ hΛ c hc hdeg (τ (j + 1)) (hτ (j + 1) hj) (T (j + 1) (vc j)) (T (j + 1) (vc (j + 1)))
      (him j) (him (j + 1)) (hsmall _ _ hn.2) (hsmall _ _ hn.1)).2.2.2 (Y (j + 1)) (cplx (X (j + 1)))
      (by rw [hY]; exact hunitY) hn.1.1
    rw [← QD.Lib.MatrixBasics.relNorm_neg, neg_sub, QD.Lib.matOpNorm_sub_rev (T (j + 1) (vc j))] at h
    refine (step_bound hC (norm_nonneg _) (hminus.trans herr) h).trans ?_
    exact add_le_add hminus le_rfl
  have hind : ∀ n ≤ k, relError S (τ n) (T n (vc n)) (cplx (X n)) ≤
      relError S (τ 0) (T 0 (vc 0)) (cplx (X 0)) + ENNReal.ofReal (2 * C) * ∑ j ∈ Finset.Icc 1 n,
        (relNorm (energyForm S (τ j) 0)
            (comparisonC (T j (vc j)) (transfer S (τ j) (cplx (X j))) -
              comparisonC (T j (vc (j - 1))) (transfer S (τ j) (Y j))) +
          ENNReal.ofReal (matOpNorm (T j (vc j) - T j (vc (j - 1))))) := by
    intro n
    induction n with
    | zero => intro _; exact le_self_add
    | succ n ih =>
      intro hn
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ← add_assoc]
      simp only [Nat.add_sub_cancel]
      exact (hstep n hn).trans (add_le_add (ih (by omega)) le_rfl)
  exact hind k le_rfl

end QD.M1RealChain
