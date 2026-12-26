module

public import QD.Proofs.M8Square.JumpClaim
public import QD.Proofs.M8Square.InitLeft
public import QD.Proofs.M8Square.GridSides

/-!
# Lemma 13.10, item (6): the stopped value at a side, and the right value before `i₀`

proof of Lemma 13.10. Pathwise facts for `path_claim`:
* `fval_eq_sel`: at a sample whose last reached side is `(t, sd)`, the statement's `f` is `b + Q_f` of the input there with the
  selected branch (the upper solution `gst` is the branch: `branchSel_eq`); `sel_le_inv_mul`: `b + Q_f ≤ (1 + C_f⁻¹)φ`.
* The left masses at a grid point `a_m`: from the operator bound along stretch `m - 1` (`GridIdent.left_sel_le`, `m ≥ 1`) or from
  the initial estimate at `s₀` (`left_sel_le_start`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.M8SquareShared

variable {d : Det} {X : Setting d} {Kc : DriftConsts}

/-- `b + q ≤ (1 + C⁻¹)(b + Cq)`. -/
lemma sel_le_inv_mul {b q Cf : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hCf : 0 < Cf) : b + q ≤ (1 + Cf⁻¹) * (b + Cf * q) := by
  have hinv : Cf⁻¹ * Cf = 1 := inv_mul_cancel₀ hCf.ne'
  have e : (1 + Cf⁻¹) * (b + Cf * q) = b + q + (Cf * q + Cf⁻¹ * b) := by linear_combination q * hinv
  rw [e]
  have : 0 ≤ Cf * q + Cf⁻¹ * b := by positivity
  linarith

/-- `h_i ≤ h_j` for `j ≤ i` (`η` increasing). -/
lemma height_anti {ℓ t : ℝ} (hℓ : 0 < ℓ) {i j : ℕ} (hji : j ≤ i) (ht : 0 < 1 - t + M8.eta ℓ j) :
    heightLength (1 - t) (M8.eta ℓ i) ≤ heightLength (1 - t) (M8.eta ℓ j) := by
  have hη : M8.eta ℓ j ≤ M8.eta ℓ i := by
    unfold M8.eta
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hji) (Real.rpow_nonneg hℓ.le _)
  unfold heightLength
  exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)

lemma Setting.isHermitian_Hside (hL : 1 ≤ d.ℓin) (ω : X.Ω) (t : ℝ) (sd : Bool) : (X.Hside ω t sd).IsHermitian := by
  unfold Setting.Hside
  split_ifs
  · exact isHermitian_comparisonPath hL (fun _ => isHermitian_hermitianBM _ X.What _ ω) (X.hYH ω) _
  · exact QD.Lib.M8Path.isHermitian_comparisonPathLeft hL (fun _ => isHermitian_hermitianBM _ X.What _ ω) (X.hYH ω) _

/-- **The statement's `f` at a sample whose last reached side is `(t, sd)`.** -/
lemma fval_eq_sel (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {j : ℕ} {pst : X.Ω → ℝ × Bool}
    {gst : X.Ω → d.Λ → ℂ} {ω : X.Ω} (hRL : X.RL ω d.s₀) {t : ℝ≥0} {sd : Bool} (hp : pst ω = ((t : ℝ), sd))
    (ht1 : (t : ℝ) ≤ 1) (hg : IsUpperSolution (X.Hside ω t sd) d.S t (M8.param d.E d.ℓ j) (gst ω)) :
    X.fval j pst gst ω = selMass d.c d.Λobs d.E d.ℓ t (X.Hside ω t sd) j + selQf d.c d.Λobs d.E d.ℓ t (X.Hside ω t sd) j := by
  have hb := branchSel_eq hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM (X.isHermitian_Hside hn.one_le_ℓin ω t sd)
    t.2 ht1 (Or.inl hg)
  unfold Setting.fval selMass selQf
  rw [Set.indicator_of_mem (show ω ∈ {ω | X.RL ω (M8.startTime (M8.ellIn d.M d.Θ))} from hRL), hp]
  dsimp only
  rw [← hb]
  rfl

lemma sel_nonneg (j : ℕ) (t : ℝ) (H : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) :
    0 ≤ selMass d.c d.Λobs d.E d.ℓ t H j ∧ 0 ≤ selQf d.c d.Λobs d.E d.ℓ t H j :=
  ⟨boxdataMass_nonneg _ _, zero_le_boxdataQf _ _ _⟩

/-- `b + Q_f ≤ (1 + C_f⁻¹)φ_j` at any input. -/
lemma sel_le_val (hn : NumHyp d Kc) (j : ℕ) {t : ℝ≥0} (ht : (t : ℝ) < 1) (H : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) :
    selMass d.c d.Λobs d.E d.ℓ t H j + selQf d.c d.Λobs d.E d.ℓ t H j ≤ (1 + Kc.Cf⁻¹) * d.val Kc.Cf j t H := by
  rw [Det.val, stretchVal_eq d.c d.Λobs Kc.Cf d.E d.ℓ j (by linarith [hn.hη j])]
  exact sel_le_inv_mul (sel_nonneg j t H).1 (sel_nonneg j t H).2 hn.hCf

/-- `b + Q_f = φ_j` with `C_f = 1`. -/
lemma sel_eq_val_one (hn : NumHyp d Kc) (j : ℕ) {t : ℝ≥0} (ht : (t : ℝ) < 1)
    (H : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) :
    selMass d.c d.Λobs d.E d.ℓ t H j + selQf d.c d.Λobs d.E d.ℓ t H j = d.val 1 j t H := by
  rw [Det.val, stretchVal_eq d.c d.Λobs 1 d.E d.ℓ j (by linarith [hn.hη j]), one_mul]

/-- The numbers of `sel_right_le`: the jump coefficient times the left masses is at most `36n_obs⁵`. -/
lemma jump_le_36 (hn : NumHyp d Kc) {j : ℕ} {S Q : ℝ}
    (hS : S ≤ (Finset.Icc j d.jfin).card * (36 * d.nobs ^ 5)) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 36 * d.nobs ^ 5) :
    (2 + 4 * Kc.Cf) * d.ℓin ^ (-900 : ℝ) * (2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 *
      (Finset.Icc j d.jfin).card * S + Q) ≤ 36 * d.nobs ^ 5 := by
  have hL2 : 2 ≤ d.ℓin := hn.hL₀.trans hn.hL
  have hn1 := hn.hn1
  have hR0 : 0 ≤ 2 * M8.radius d.ℓin := by linarith [hn.hR]
  have hk : ((Finset.Icc j d.jfin).card : ℝ) ≤ d.ℓin ^ 2 := by
    refine le_trans ?_ hn.hjL
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : d.jfin + 1 - j ≤ d.jfin + 1)
  have hB : 0 ≤ 36 * d.nobs ^ 5 := by positivity
  have hc := jump_coeff_le hL2 hn.hCfL hR0 hn.hRL (Nat.cast_nonneg _) hk hn1 hB
  have hκ : 0 ≤ (2 + 4 * Kc.Cf) * d.ℓin ^ (-900 : ℝ) :=
    mul_nonneg (by linarith [hn.hCf]) (Real.rpow_nonneg (by linarith) _)
  have hmono : 2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 * (Finset.Icc j d.jfin).card * S + Q ≤
      2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 * (Finset.Icc j d.jfin).card *
        ((Finset.Icc j d.jfin).card * (36 * d.nobs ^ 5)) + 36 * d.nobs ^ 5 := by
    have : 0 ≤ 8 * (2 * M8.radius d.ℓin) ^ 2 * ((Finset.Icc j d.jfin).card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hS this
    linarith
  have hl : d.ℓin ^ (-800 : ℝ) ≤ 1 / 2 := by
    have h1 : d.ℓin ^ (-800 : ℝ) ≤ d.ℓin ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hn5 : 0 ≤ d.nobs ^ 5 := by positivity
  calc _ ≤ (2 + 4 * Kc.Cf) * d.ℓin ^ (-900 : ℝ) * (2 * d.ℓin ^ 24 * d.nobs ^ 3 + 8 * (2 * M8.radius d.ℓin) ^ 2 *
        (Finset.Icc j d.jfin).card * ((Finset.Icc j d.jfin).card * (36 * d.nobs ^ 5)) + 36 * d.nobs ^ 5) :=
        mul_le_mul_of_nonneg_left hmono hκ
    _ ≤ d.ℓin ^ (-800 : ℝ) * (d.nobs ^ 5 + 36 * d.nobs ^ 5) := hc
    _ ≤ 36 * d.nobs ^ 5 := by nlinarith


lemma sel_right_le (hn : NumHyp d Kc) (hJH : JumpHyp d) {ω : X.Ω} {j : ℕ} (hj : j ≤ d.jfin) {t : ℝ≥0}
    (ht0 : d.s₀ ≤ t) (ht1 : (t : ℝ) ≤ d.sFin)
    (hl : ∀ i ∈ Finset.Icc j d.jfin,
      selMass d.c d.Λobs d.E d.ℓ t (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) i +
        selQf d.c d.Λobs d.E d.ℓ t (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) i ≤ 36 * d.nobs ^ 5)
    (hgr : ∃ g, IsUpperSolution (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) d.S t (M8.param d.E d.ℓ j) g) :
    selMass d.c d.Λobs d.E d.ℓ t (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) j +
      selQf d.c d.Λobs d.E d.ℓ t (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) j ≤
      (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by
  have hCf := hn.hCf
  have hL1 := hn.one_le_ℓin
  have hR0 : 0 ≤ M8.radius d.ℓin := zero_le_one.trans hn.hR
  have hn0 : 0 ≤ d.nobs := Nat.cast_nonneg _
  have htη : 0 < 1 - (t : ℝ) + M8.eta d.ℓ j := by linarith [hn.hη j, hn.hsF1]
  set Hl := M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t with hHl
  set Hr := M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t with hHr
  have hJ := abs_jump_le (S := walkMatrix d.c d.Λ) rfl (X.hrule ω) hL1 hn0 hR0 hCf.le hj htη hn.hη
    (fun _ => hgr) (fun hct hRR gl gr hgl hgr => hJH (X.Hhat ω) (fun u => X.Hdot u ω) (X.Ytilde ω) (X.g₀ ω)
      (fun u => ⟨isHermitian_hermitianBM _ _ _ ω,
        QD.Lib.RangeOne.isRangeOne_sum_direction _ fun ι => X.What ι.toLattice _ ω⟩)
      (fun u => X.hLaw.2.2.2.1 u ω) (X.hrule ω) t hct ht0 ht1 hRR j hj gl gr hgl hgr)
  rw [stretchVal_eq d.c d.Λobs Kc.Cf d.E d.ℓ j htη, stretchVal_eq d.c d.Λobs Kc.Cf d.E d.ℓ j htη] at hJ
  have hm0 : ∀ i, 0 ≤ selMass d.c d.Λobs d.E d.ℓ t Hl i := fun i => (sel_nonneg i _ Hl).1
  have hq0 : ∀ i, 0 ≤ selQf d.c d.Λobs d.E d.ℓ t Hl i := fun i => (sel_nonneg i _ Hl).2
  have hjm : j ∈ Finset.Icc j d.jfin := Finset.mem_Icc.2 ⟨le_rfl, hj⟩
  have hS : ∑ i ∈ Finset.Icc j d.jfin, selMass d.c d.Λobs d.E d.ℓ t Hl i ≤
      (Finset.Icc j d.jfin).card * (36 * d.nobs ^ 5) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => by linarith [hl i hi, hq0 i]
  have hJ36 := jump_le_36 hn hS (add_nonneg (hm0 j) (hq0 j)) (hl j hjm)
  have hφl : selMass d.c d.Λobs d.E d.ℓ t Hl j + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl j ≤ Kc.Cf * (36 * d.nobs ^ 5) := by
    have := mul_le_mul_of_nonneg_left (hl j hjm) hCf.le
    nlinarith [hm0 j, hn.hCf1]
  have hr := (sel_nonneg j (t : ℝ) Hr).2
  have hrr : selMass d.c d.Λobs d.E d.ℓ t Hr j + selQf d.c d.Λobs d.E d.ℓ t Hr j ≤
      selMass d.c d.Λobs d.E d.ℓ t Hr j + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hr j := by nlinarith [hn.hCf1]
  have hab := le_abs_self (selMass d.c d.Λobs d.E d.ℓ t Hr j + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hr j -
    (selMass d.c d.Λobs d.E d.ℓ t Hl j + Kc.Cf * selQf d.c d.Λobs d.E d.ℓ t Hl j))
  linarith

/-- The left masses at the start `s₀`: the initial estimate. -/
lemma left_sel_le_start (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {ω : X.Ω} (hRL : X.RL ω d.s₀)
    {i : ℕ} (hi : i ≤ d.jfin) :
    selMass d.c d.Λobs d.E d.ℓ d.s₀ (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) d.s₀) i +
      selQf d.c d.Λobs d.E d.ℓ d.s₀ (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) d.s₀) i ≤ 36 * d.nobs ^ 5 := by
  have hL := hn.one_le_ℓin
  have hs0 : 0 ≤ d.s₀ := startTime_nonneg hL
  have hs1 : d.s₀ ≤ 1 := by linarith [hn.hs₀F, hn.hsF1]
  have hcard : (d.Λobs.card : ℝ) ≤ d.nobs ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube hD.hΛobs]
    push_cast
    exact le_rfl
  have e : M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) d.s₀ = hatPath d.S X.What ω d.s₀ :=
    QD.Lib.M8Path.comparisonPathLeft_startTime hL hn.hLℓ
  unfold selMass selQf
  rw [e, branchSel_start_eq hstab hD hn hRL hi]
  exact boxdata_le_initial hn.hM (fun x j => hD.hc0.le.trans (hD.hcond x j)) hD.hdeg
    (isHermitian_hermitianBM _ X.What _ ω) hRL.1 hi (hRL.2.1 i hi) (by linarith [hD.hμ₀μ, hD.hμ16]) hn.hA' hn.hre
    (hn.hη i) (hn.hη1 i hi) hs0 hs1 (hn.hh0 i hi).le hcard

namespace GridIdent

variable {G : GridPart X.P'} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω} (hI : GridIdent X G Kc ρ N₀)
include hI

lemma a_eq (i : ℕ) : G.a i = gridA d i :=
  NNReal.coe_injective ((hI.aT i).trans (gridA_coe hI.num i).symm)

lemma K_eq : G.K = gridK d := hI.Kdef

/-- The left masses at a grid point `a_m`, `m ≥ 1`: the operator bound at the end of stretch `m - 1`. -/
lemma left_sel_le {m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ G.K) {ω : X.Ω} (hE : ω ∈ G.E m) (hN : ω ∉ N₀) {i : ℕ}
    (hi : i ≤ d.jfin) (hh : heightLength (1 - (G.a m : ℝ)) (M8.eta d.ℓ i) ≤ d.nobs) :
    selMass d.c d.Λobs d.E d.ℓ (G.a m) (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) i +
      selQf d.c d.Λobs d.E d.ℓ (G.a m) (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) i ≤
      36 * d.nobs ^ 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hn := hI.num
  have hρ := hI.ρE k ω hE hN
  have hlive := hI.live i hi k (by omega) ω hN (G.hnext k hE) (G.a (k + 1)) (hI.mono (Nat.le_succ k)) hρ.ge hh
  have hlt : G.a k < G.a (k + 1) := by
    rw [hI.a_eq, hI.a_eq]
    exact gridA_lt_succ hn (by rw [← hI.K_eq]; omega)
  have hc : ∀ s', M8.IsCorrectionTime d.ℓ d.ℓin s' → ¬ ((G.a k : ℝ) < s' ∧ s' < G.a (k + 1)) := by
    rw [hI.a_eq, hI.a_eq]
    exact gridA_hcons hn k
  rw [freePath_eq_left d.S hn.one_le_ℓin X.What X.Ytilde hc hlt le_rfl ω,
    ← sel_eq_val_one hn i (hI.a_lt_one (k + 1))] at hlive
  exact hlive

end GridIdent

end QD.M8Square
