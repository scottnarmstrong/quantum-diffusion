module

public import QD.Proofs.PCut.Gauss
public import QD.Lib.CubeEntries
public import QD.Defs.Model.Semicircle
public import QD.Lib.SphereNet
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 15.1, Step 1: the Gaussian tail of a block

Paper : a `1/4`-net of the unit sphere with at most `9^{2M}` points bounds the norm of a block
by twice the maximum over the net; the Gaussian tail and a union bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.Lib.CubeLaw
open scoped NNReal

namespace QD.PCut

open QD.Lib.CubeEntries

variable {M : ℕ}

/-- The block `H_{xy}` of a lattice matrix. -/
def blk (H : Mat M) (x y : Site) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => H (x, o) (y, o')

/-- A net of mesh `1/4` bounds the operator norm by twice the forms on it. -/
lemma opNorm_le_of_net {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M (1 / 4) N)
    (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ v ∈ N, ∀ w ∈ N, ‖inner ℂ v (L w)‖ ≤ T) : ‖L‖ ≤ 2 * T := by
  have unit : ∀ u u' : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖u'‖ = 1 → ‖inner ℂ u (L u')‖ ≤ 2 * T := by
    intro u u' hu hu'
    refine (QD.Lib.SphereNet.form_le_net (by norm_num) hN L u u' hu hu').trans ?_
    rw [show (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact Real.iSup_le (fun v => Real.iSup_le (fun w => h v.1 v.2 w.1 w.2) hT) hT
  refine L.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  rcases eq_or_ne (L v) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have hpos : 0 < ‖L v‖ := norm_pos_iff.2 h0
  have := unit (((‖L v‖⁻¹ : ℝ) : ℂ) • L v) v (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']) hv
  rwa [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq, inv_mul_cancel_left₀ hpos.ne'] at this

variable {cstar : ℝ} {cf : Cond} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- **The Gaussian tail of a block.** -/
lemma tail_blk (hW : IsBrownianFamily P ℱ W) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (x y : Site) {u : ℝ} (hu : 24 ≤ u) :
    P {ω | u < matOpNorm (blk (latticeBM cf W 1 ω) x y)} ≤ ENNReal.ofReal (8 * Real.exp (-(M * u ^ 2 / 64))) := by
  set Λ : Finset Site := {x, y} with hΛ
  set x' : Λ := ⟨x, by simp [hΛ]⟩ with hx'
  set y' : Λ := ⟨y, by simp [hΛ]⟩ with hy'
  set sd : Λ × Fin M → Λ × Fin M → ℝ := fun a b => √(walk cf a.1.1 b.1.1 / M) with hsd
  set f : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM (walkOn cf Λ) W 1 ω with hf
  have hlaw : Measurable f ∧ P.map f = gaussMatLaw sd := by
    have h := map_hermitianBM hW (walkOn cf Λ) (walkOn_symm cf Λ) (walkOn_far cf hc hdeg) 1
    refine ⟨h.1, h.2.trans ?_⟩
    refine congrArg gaussMatLaw (funext fun a => funext fun b => ?_)
    rw [NNReal.coe_one, one_mul]
    rfl
  obtain ⟨N, hN, hNc⟩ := QD.Lib.SphereNet.exists_net M (show (0 : ℝ) < 1 / 4 by norm_num)
  set F : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ :=
    fun v w Z => ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (block Z x' y') w)‖ with hF
  have hsub : {ω | u < matOpNorm (blk (latticeBM cf W 1 ω) x y)} ⊆ ⋃ v ∈ N, ⋃ w ∈ N, f ⁻¹' {Z | u / 2 ≤ F v w Z} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have h1 : blk (latticeBM cf W 1 ω) x y = block (f ω) x' y' := by
      ext o o'
      exact latticeBM_eq_hermitianBM cf W 1 ω hc hdeg Λ (x', o) (y', o')
    have h2 := opNorm_le_of_net hN (Matrix.toEuclideanCLM (𝕜 := ℂ) (block (f ω) x' y'))
      (show (0 : ℝ) ≤ u / 2 by linarith) fun v hv w hw => (hcon v hv w hw).le
    change u < matOpNorm (blk (latticeBM cf W 1 ω) x y) at hω
    rw [h1] at hω
    unfold matOpNorm at hω
    linarith
  have hone : ∀ v ∈ N, ∀ w ∈ N,
      P (f ⁻¹' {Z | u / 2 ≤ F v w Z}) ≤ ENNReal.ofReal (8 * Real.exp (-(M * (u / 2) ^ 2 / 8))) := by
    intro v hv w hw
    have hFc : Continuous (F v w) := by
      have h1 : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => block Z x' y' :=
        continuous_pi fun a => continuous_pi fun b => continuous_id.matrix_elem _ _
      have h2 : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
          Matrix.toEuclideanCLM (𝕜 := ℂ) (block Z x' y') w :=
        (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec continuous_const)
      exact (continuous_const.inner h2).norm
    have hA : MeasurableSet {Z | u / 2 ≤ F v w Z} := (isClosed_le continuous_const hFc).measurableSet
    rw [← Measure.map_apply hlaw.1 hA, hlaw.2, gaussMatLaw,
      Measure.map_apply (QD.Lib.GaussMatrix.continuous_gauss sd).measurable hA]
    refine tail_block (by omega) sd (fun a b => ?_) x' y' v w (hN.1 v hv) (hN.1 w hw) (by linarith)
    simp only [hsd]
    rw [Real.sq_sqrt (div_nonneg (QD.Lib.WalkNonneg.walk_nonneg hc hdeg _ _) (Nat.cast_nonneg M))]
    exact div_le_div_of_nonneg_right (walk_le_one hc hdeg _ _) (Nat.cast_nonneg M)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun v hv => (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun w hw => hone v hv w hw)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast N.card,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : (9 : ℝ) ≤ Real.exp (9 / 4) := by
    have h1 : Real.exp (9 / 4) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have h2 := Real.exp_one_gt_d9
    have h3 := Real.add_one_le_exp (1 / 4 : ℝ)
    have h4 : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [show (2.7 : ℝ) ≤ 2.7182818283 by norm_num]
      exact mul_le_mul this this (by norm_num) (Real.exp_pos 1).le
    rw [h1]
    have := mul_le_mul h4 h3 (by norm_num) (by positivity)
    linarith [show (9 : ℝ) ≤ 2.7 * 2.7 * (1 / 4 + 1) by norm_num]
  have hcard : (N.card : ℝ) * N.card ≤ Real.exp (9 * M) := by
    have h1 : (N.card : ℝ) ≤ 9 ^ (2 * M) := by
      refine hNc.trans (le_of_eq ?_)
      norm_num
    have h2 : (9 : ℝ) ^ (4 * M) ≤ Real.exp (9 * M) := by
      refine (pow_le_pow_left₀ (by norm_num) h9 (4 * M)).trans_eq ?_
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    refine le_trans (mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)) (le_trans (le_of_eq ?_) h2)
    rw [← pow_add]
    congr 1
    omega
  have h576 : (576 : ℝ) ≤ u ^ 2 := by nlinarith
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_left h576 (Nat.cast_nonneg (α := ℝ) M)
  nlinarith

/-- The union of the tails over a finite family of blocks. -/
lemma tail_union (hW : IsBrownianFamily P ℱ W) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) (s : Finset (Site × Site)) {u : ℝ} (hu : 24 ≤ u) :
    P (⋃ p ∈ s, {ω | u < matOpNorm (blk (latticeBM cf W 1 ω) p.1 p.2)}) ≤
      ENNReal.ofReal (s.card * (8 * Real.exp (-(M * u ^ 2 / 64)))) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => tail_blk hW hc hdeg hM p.1 p.2 hu).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QD.PCut
