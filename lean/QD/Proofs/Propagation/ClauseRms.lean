module

public import QD.Proofs.Propagation.ClauseOppDist
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Proposition 11.1, Step 1: the cell root mean squares at a real parameter

Source: ("Summation of Proposition 11.5 (a) from `s_J` gives a bound
`CJ^{0.00003}h(s_J)^{-1/2}` on the change of each block, hence also on the change of the trace at every site"). The trace at a
site is the normalized trace of the diagonal block, so its change is at most the change of the block; and the root mean square of
`g - m` on a cell changes by at most the largest change of `g` (Minkowski on the cell, with the Cauchy–Schwarz inequality).
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized trace at a site is bounded by the norm of the diagonal block. -/
lemma norm_siteTrace_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteTrace Z x‖ ≤ matOpNorm (block Z x x) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp [siteTrace]
    exact norm_nonneg _
  have he : ∀ a : Fin M, ‖Z (x, a) (x, a)‖ ≤ matOpNorm (block Z x x) := fun a =>
    QD.Lib.Walk.norm_entry_le_norm (block Z x x) a a
  have hMp : (0 : ℝ) < M := Nat.cast_pos.2 hM
  unfold siteTrace
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖∑ a : Fin M, Z (x, a) (x, a)‖ ≤ (M : ℝ)⁻¹ * ∑ a : Fin M, ‖Z (x, a) (x, a)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hMp.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _a : Fin M, matOpNorm (block Z x x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => he a) (inv_nonneg.2 hMp.le)
    _ = matOpNorm (block Z x x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The root mean square on a cell changes by at most the largest change of the field.** -/
lemma rmsDeviation_le_add (Q : Finset (Fin 3 → ℤ)) {a b : Λ → ℂ} (m : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖a x - b x‖ ≤ δ) : rmsDeviation Q a m ≤ rmsDeviation Q b m + δ := by
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q)
  set N : ℝ := (Q.card : ℝ)
  set P := ∑ x ∈ F, ‖b x - m‖ ^ 2
  set S1 := ∑ x ∈ F, ‖b x - m‖
  have hA : rmsDeviation Q b m = √(P / N) := rfl
  have hA0 : 0 ≤ rmsDeviation Q b m := Real.sqrt_nonneg _
  rw [rmsDeviation, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  change (∑ x ∈ F, ‖a x - m‖ ^ 2) / N ≤ _
  rcases (show (0 : ℝ) ≤ N from Nat.cast_nonneg _).eq_or_lt with hN | hN
  · rw [← hN, div_zero]
    positivity
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => by positivity
  have hS0 : 0 ≤ S1 := Finset.sum_nonneg fun x _ => norm_nonneg _
  have hA2 : rmsDeviation Q b m ^ 2 = P / N := by rw [hA, Real.sq_sqrt (div_nonneg hP0 hN.le)]
  -- `|F| ≤ |Q|`
  have hF : (F.card : ℝ) ≤ N := by
    have : F.card ≤ Q.card := Finset.card_le_card_of_injOn (fun x => x.1)
      (fun x hx => (Finset.mem_filter.1 hx).2) (fun x _ y _ hxy => Subtype.ext hxy)
    exact Nat.cast_le.2 this
  -- Cauchy–Schwarz: `S1 ≤ N · rms`
  have hCS : S1 ^ 2 ≤ (F.card : ℝ) * P := sq_sum_le_card_mul_sum_sq
  have hS1 : S1 ≤ N * rmsDeviation Q b m := by
    have e : (N * rmsDeviation Q b m) ^ 2 = N * P := by
      rw [mul_pow, hA2]
      field_simp
    have : S1 ^ 2 ≤ (N * rmsDeviation Q b m) ^ 2 := by
      rw [e]
      exact hCS.trans (mul_le_mul_of_nonneg_right hF hP0)
    nlinarith [mul_nonneg hN.le hA0]
  -- pointwise `‖a - m‖² ≤ ‖b - m‖² + 2δ‖b - m‖ + δ²`
  have hpt : ∀ x, ‖a x - m‖ ^ 2 ≤ ‖b x - m‖ ^ 2 + 2 * δ * ‖b x - m‖ + δ ^ 2 := by
    intro x
    have h1 : ‖a x - m‖ ≤ ‖b x - m‖ + δ := by
      have := norm_add_le (a x - b x) (b x - m)
      rw [sub_add_sub_cancel] at this
      linarith [h x]
    have h0 := norm_nonneg (a x - m)
    nlinarith
  have hsum : ∑ x ∈ F, ‖a x - m‖ ^ 2 ≤ P + 2 * δ * S1 + (F.card : ℝ) * δ ^ 2 := by
    calc ∑ x ∈ F, ‖a x - m‖ ^ 2 ≤ ∑ x ∈ F, (‖b x - m‖ ^ 2 + 2 * δ * ‖b x - m‖ + δ ^ 2) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = P + 2 * δ * S1 + (F.card : ℝ) * δ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hN]
  have e2 : (rmsDeviation Q b m + δ) ^ 2 * N = P + 2 * δ * (N * rmsDeviation Q b m) + N * δ ^ 2 := by
    have : rmsDeviation Q b m ^ 2 * N = P := by rw [hA2, div_mul_cancel₀ P hN.ne']
    linear_combination this
  rw [e2]
  have t1 : 2 * δ * S1 ≤ 2 * δ * (N * rmsDeviation Q b m) := mul_le_mul_of_nonneg_left hS1 (by positivity)
  have t2 : (F.card : ℝ) * δ ^ 2 ≤ N * δ ^ 2 := mul_le_mul_of_nonneg_right hF (by positivity)
  linarith

variable {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **The cell root mean squares at a real parameter** along a tracked path: at most `μ` at `s_J` (item (iii) of
Definition 10.2), and the trace changes by at most the block change `J^{-1/4}` of the stop. -/
theorem rms_real (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ} {C : ℝ}
    (hC : cBig hy B qStar Cd ν₀ ≤ C) (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) {s : ℝ≥0} (h1 : sJ ≤ s) (h2T : s ≤ T) :
    ∀ Q ∈ 𝒢.parts, rmsDeviation Q (branchOf (walkMatrix c Λ) (H s) s E) (mscBoundary E) ≤ C * μ + C * J ^ (-0.1 : ℝ) := by
  intro Q hQ'
  have h2 : s ≤ sF := h2T.trans hTF
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hst.two_le
  have hsJ1 : (sJ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 (h1.trans h2)).trans hst.sF_le_one
  -- the initial estimate at `s_J`
  unfold initAt at hI
  rw [ite_eq_left h0] at hI
  obtain ⟨E', hU', hH, -, g', hg, -, -, -, -, -, hrms, -⟩ := hI
  have hEE : E = E' := by
    rw [hU] at hU'
    exact Complex.ofReal_inj.1 (List.singleton_inj.1 hU')
  subst hEE
  have hg' : M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ (E : ℂ) g' := by
    refine Or.inr ⟨Complex.ofReal_im E, ?_⟩
    rw [Complex.ofReal_re, hst.timeJ]
    exact hg
  have eg' := branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1 hg'
  -- the stop at `s`
  obtain ⟨-, -, g, g₀, eg, eg₀, hcore, hcore₀, hQ⟩ := mem_stopSet_branchOf hy hst hM h2 (hT.1 s h1 h2T)
  have hblk := hQ.2.2.2.2.2.2.2.2.2.1 (E : ℂ) hE
  have hs₁ := solves_of_branch (hcore (E : ℂ) hE).1
  have hs₀ := solves_of_branch (hcore₀ (E : ℂ) hE).1
  rw [eg _ hE] at hblk hs₁
  rw [eg₀ _ hE] at hblk hs₀
  erw [eg'] at hblk hs₀
  have hδ : ∀ x, ‖branchOf (walkMatrix c Λ) (H s) s E x - g' x‖ ≤ J ^ (-(1 / 4 : ℝ)) := by
    intro x
    rw [hs₁.2 x, hs₀.2 x]
    have e : siteTrace (shiftedResolvent (H s) (walkMatrix c Λ) s E (branchOf (walkMatrix c Λ) (H s) s E)) x -
        siteTrace (shiftedResolvent (H sJ) (walkMatrix c Λ) sJ E g') x =
        siteTrace (shiftedResolvent (H s) (walkMatrix c Λ) s E (branchOf (walkMatrix c Λ) (H s) s E) -
          shiftedResolvent (H sJ) (walkMatrix c Λ) sJ E g') x := by
      simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    rw [e]
    exact (norm_siteTrace_le _ x).trans (hblk x x)
  have hJ0 : 0 ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have key := (rmsDeviation_le_add Q (mscBoundary E) hJ0 hδ).trans (add_le_add (hrms Q hQ') le_rfl)
  have hμ : 0 ≤ μ := (Real.sqrt_nonneg _).trans (hrms Q hQ')
  have hp : J ^ (-(1 / 4 : ℝ)) ≤ J ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have h7 := (seven_le_cBig hy B qStar Cd ν₀).trans hC
  have t1 : μ ≤ C * μ := le_mul_of_one_le_left hμ (by linarith)
  have t2 : J ^ (-0.1 : ℝ) ≤ C * J ^ (-0.1 : ℝ) := le_mul_of_one_le_left (hJ0.trans hp) (by linarith)
  linarith

end QD.Propagation
