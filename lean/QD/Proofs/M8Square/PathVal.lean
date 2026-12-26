module

public import QD.Proofs.M8Square.PathSide

/-!
# Lemma 13.10, item (6): the bound of the stopped value by its kind of last side

For a grid of the statement's objects (`GridIdent`), a target stretch `k`, `u ∈ [a_k, a_{k+1}]` and one sample off `N₀`, the
majorant `T = (1 + C_f)36n_obs⁵ + (1 + C_f⁻¹)(chainTerm + jumpK)` of `PathClaim` bounds `b + Q_f` at the last reached side:
* `right_val`: the right side of a grid point `a_m` (stopped by a correction): the chain (`x_m`), or before `i₀` the right
  value after the correction (`sel_right_le`, left masses at `s₀` or at the end of stretch `m - 1`);
* `run_val`: a side inside a running stretch `m`: the chain (`z`/`y` at `m`), or before `i₀` the operator bound (`live`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

variable {d : Det} {X : Setting d} {Kc : DriftConsts}

namespace GridIdent

variable {G : GridPart X.P'} {ρ : ℕ → X.Ω → ℝ≥0} {N₀ : Set X.Ω} (hI : GridIdent X G Kc ρ N₀)
include hI

omit hI in
lemma chainTerm_nonneg (j k : ℕ) (u : ℝ≥0) (ω : X.Ω) : 0 ≤ G.chainTerm j k u ω := by
  unfold GridPart.chainTerm
  split_ifs with h
  · exact G.chainAt_nonneg u h ω
  · exact le_rfl

omit hI in
lemma jumpK_nonneg (j : ℕ) (ω : X.Ω) : 0 ≤ G.jumpK j ω :=
  Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω

lemma le_rhs_of_le_c₀ {j k : ℕ} {u : ℝ≥0} {ω : X.Ω} {v : ℝ} (hv : v ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5) :
    v ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have := hI.num.hCf
  have := chainTerm_nonneg (G := G) j k u ω
  have := jumpK_nonneg (G := G) j ω
  have : 0 ≤ (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by positivity
  linarith

lemma le_rhs_of_le_chain {j k : ℕ} {u : ℝ≥0} {ω : X.Ω} {v : ℝ}
    (hv : v ≤ (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω)) :
    v ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have := hI.num.hCf
  have : 0 ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by positivity
  linarith

lemma height_lt_of_lt_i0 {j m : ℕ} (hm : m < G.K) (hi : ¬ G.i₀ j ≤ m) :
    heightLength (1 - (gridA d m : ℝ)) (M8.eta d.ℓ j) < d.nobs := by
  rw [← hI.a_eq]
  exact not_le.1 ((hI.i0 j m hm).not.1 hi)

/-- **The right side of a grid point.** -/
lemma right_val (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hJH : JumpHyp d) {j : ℕ} (hj : j ≤ d.jfin) {k m : ℕ}
    {u : ℝ≥0} (hmK : m ≤ G.K) {ω : X.Ω} (hN : ω ∉ N₀) (hRL : X.RL ω d.s₀) (hE : ω ∈ G.E m) {g : d.Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) d.S (G.a m) (M8.param d.E d.ℓ j) g)
    (hcase : G.x j m ω ≤ G.chainTerm j k u ω + G.jumpK j ω ∨
      heightLength (1 - (G.a m : ℝ)) (M8.eta d.ℓ j) ≤ d.nobs) :
    selMass d.c d.Λobs d.E d.ℓ (G.a m) (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) j +
      selQf d.c d.Λobs d.E d.ℓ (G.a m) (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) j ≤
      (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have hn := hI.num
  rcases hcase with hc | hh
  · refine hI.le_rhs_of_le_chain ((sel_le_val hn j (hI.a_lt_one m) _).trans ?_)
    have hx : G.x j m ω = d.val Kc.Cf j (G.a m) (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) := by
      rw [hI.x j hj, Setting.xval]
      simp only [show ∃ g, IsUpperSolution (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a m)) d.S (G.a m)
        (M8.param d.E d.ℓ j) g from ⟨g, hg⟩, ↓reduceIte]
    rw [← hx]
    exact mul_le_mul_of_nonneg_left hc (by have := hn.hCf; positivity)
  · refine hI.le_rhs_of_le_c₀ (sel_right_le hn hJH hj (hI.s₀_le_a m) (hI.a_le_sFin hmK) (fun i hi' => ?_) ⟨g, hg⟩)
    obtain ⟨hji, hi⟩ := Finset.mem_Icc.1 hi'
    have hℓ : 0 < d.ℓ := by linarith [hn.one_le_ℓin, hn.hLℓ]
    have hhi : heightLength (1 - (G.a m : ℝ)) (M8.eta d.ℓ i) ≤ d.nobs :=
      (height_anti hℓ hji (by linarith [hI.a_lt_one m, hn.hη j])).trans hh
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e0 : ((G.a 0 : ℝ≥0) : ℝ) = d.s₀ := hI.a0
      rw [e0]
      exact left_sel_le_start hstab hD hn hRL hi
    · exact hI.left_sel_le hm hmK hE hN hi hhi

/-- **A side inside a running stretch.** -/
lemma run_val {j : ℕ} (hj : j ≤ d.jfin) {k m : ℕ} {u : ℝ≥0} (hmk : m ≤ k) (hkK : k < G.K) {ω : X.Ω} (hN : ω ∉ N₀)
    (hE' : ω ∈ G.E' m) (hreach : ∀ i ≤ m, ω ∈ G.E i) (hstop : ∀ i, m < i → i ≤ k → ω ∉ G.E i) {T : ℝ≥0}
    (hT1 : G.a m ≤ T) (hT2 : T ≤ ρ m ω)
    (hval : d.val Kc.Cf j T (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a m) T ω) =
      Function.update (G.y j) k (G.z j k u) m ω) :
    selMass d.c d.Λobs d.E d.ℓ T (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a m) T ω) j +
      selQf d.c d.Λobs d.E d.ℓ T (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a m) T ω) j ≤
      (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω) := by
  have hn := hI.num
  have hmK : m < G.K := hmk.trans_lt hkK
  have hTb : T ≤ G.a (m + 1) := hT2.trans (hI.hρ m ω).2
  have hT1' : (T : ℝ) < 1 := (NNReal.coe_le_coe.2 hTb).trans_lt (hI.a_lt_one (m + 1))
  by_cases hi : G.i₀ j ≤ m
  · refine hI.le_rhs_of_le_chain ((sel_le_val hn j hT1' _).trans ?_)
    rw [hval]
    have := GridIdent.chain_le_y (G := G) (u := u) hi hmk hreach hstop hE'
    have := jumpK_nonneg (G := G) j ω
    exact mul_le_mul_of_nonneg_left (by linarith) (by have := hn.hCf; positivity)
  · refine hI.le_rhs_of_le_c₀ ?_
    have hh : heightLength (1 - (T : ℝ)) (M8.eta d.ℓ j) ≤ d.nobs := by
      refine height_le_nobs hn hj (hI.height_lt_of_lt_i0 hmK hi) ?_
      rw [← hI.a_eq]
      exact NNReal.coe_le_coe.2 hTb
    rw [sel_eq_val_one hn j hT1']
    have := hI.live j hj m hmK ω hN hE' T hT1 hT2 hh
    have := hn.hCf
    have : 0 ≤ Kc.Cf * 36 * d.nobs ^ 5 := by positivity
    linarith

end GridIdent

end QD.M8Square
