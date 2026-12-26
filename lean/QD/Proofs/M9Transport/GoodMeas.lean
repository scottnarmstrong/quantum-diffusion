module

public import QD.Proofs.M9Transport.GoodClosed
public import QD.Proofs.M9Transport.Law
public import QD.Lib.MatImPart
public import QD.Lib.M6Path

/-!
# Lemma 14.8: the conclusion is measurable, and transfers to the normalized matrix

On Hermitian matrices `H` the conclusion `QD.M9Transport.TransportGood` is closed: the inverse
`(H - z)⁻¹` is continuous there, and the witness `Y` lies in the compact ball of radius `L (Im z)⁻¹ + ε`. Hence the
probability of its failure is the same for `s^{-1/2} H^Λ_s` and `H^Λ_1` (§14.3).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder NNReal

namespace QD.M9Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Orbital matrices on `Λ`. -/
abbrev OrbMat (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type := Matrix (Λ × Fin M) (Λ × Fin M) ℂ

lemma continuous_matImPart : Continuous fun A : OrbMat Λ M => matImPart A := by
  change Continuous fun A : OrbMat Λ M => (2 * Complex.I)⁻¹ • (A - A.conjTranspose)
  have h : Continuous fun A : OrbMat Λ M => A.conjTranspose := continuous_id.matrix_conjTranspose
  exact (continuous_id.sub h).const_smul ((2 * Complex.I)⁻¹)

lemma continuousAt_matResolvent {H : OrbMat Λ M} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun A : OrbMat Λ M => matResolvent A z) H := by
  have hu : IsUnit (H - z • (1 : OrbMat Λ M)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have hinv : ContinuousAt Ring.inverse (H - z • (1 : OrbMat Λ M)).det := by
    have := NormedRing.inverse_continuousAt hu.unit
    rwa [IsUnit.unit_spec] at this
  exact (continuousAt_matrix_inv _ hinv).comp (f := fun A : OrbMat Λ M => A - z • (1 : OrbMat Λ M))
    (continuous_id.sub continuous_const).continuousAt

/-- The witness of the conclusion is bounded by `L (Im z)⁻¹ + ε`. -/
lemma norm_witness_le {H : OrbMat Λ M} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (Q : Finset (Fin 3 → ℤ)) {Y : OrbMat Λ M} (hY : Y.PosSemidef)
    (hle : ((L : ℂ) • (orbProjSet M Q * matImPart (matResolvent H z) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - Y).PosSemidef) :
    ‖Y‖ ≤ L * z.im⁻¹ + ε := by
  set A : OrbMat Λ M := (L : ℂ) • (orbProjSet M Q * matImPart (matResolvent H z) * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q
  have h0 : (0 : OrbMat Λ M) ≤ Y := Matrix.nonneg_iff_posSemidef.2 hY
  have h1 : Y ≤ A := Matrix.le_iff.2 hle
  have hP := norm_orbProjSet_le (Λ := Λ) (M := M) Q
  have hI : ‖matImPart (matResolvent H z)‖ ≤ z.im⁻¹ :=
    (QD.Lib.MatImPart.norm_matImPart_le _).trans (norm_matResolvent_le hH hz)
  have hPIP : ‖orbProjSet M Q * matImPart (matResolvent H z) * orbProjSet M Q‖ ≤ z.im⁻¹ := by
    calc _ ≤ ‖orbProjSet (Λ := Λ) M Q‖ * ‖matImPart (matResolvent H z)‖ * ‖orbProjSet (Λ := Λ) M Q‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * z.im⁻¹ * 1 := by gcongr
      _ = z.im⁻¹ := by ring
  have hA : ‖A‖ ≤ L * z.im⁻¹ + ε := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left hPIP hL
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left hP hε).trans (mul_one ε).le
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans hA

/-- The triples `(H, Y, G)` with `Y` a witness for the inverse `G`. -/
def witnessSet (L ε ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) : Set (OrbMat Λ M × OrbMat Λ M × OrbMat Λ M) :=
  {q | YClauses L ctr Ctr Cdiag nobs Q small q.2.1 ∧
    ((L : ℂ) • (orbProjSet M Q * matImPart q.2.2 * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - q.2.1).PosSemidef}

lemma isClosed_witnessSet (L ε ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) :
    IsClosed (witnessSet (Λ := Λ) (M := M) L ε ctr Ctr Cdiag nobs Q small) := by
  refine (isClosed_yClauses L ctr Ctr Cdiag nobs Q small).preimage
    (continuous_fst.comp continuous_snd : Continuous fun q : OrbMat Λ M × OrbMat Λ M × OrbMat Λ M => q.2.1) |>.inter ?_
  refine Matrix.posSemidef_is_closed.preimage ?_
  have hG : Continuous fun q : OrbMat Λ M × OrbMat Λ M × OrbMat Λ M => matImPart q.2.2 :=
    continuous_matImPart.comp (continuous_snd.comp continuous_snd)
  have hY : Continuous fun q : OrbMat Λ M × OrbMat Λ M × OrbMat Λ M => q.2.1 := continuous_fst.comp continuous_snd
  exact ((((continuous_const.matrix_mul hG).matrix_mul continuous_const).const_smul (L : ℂ)).add
      continuous_const).sub hY

lemma isClosed_hermitian : IsClosed {H : OrbMat Λ M | H.IsHermitian} := by
  have h : Continuous fun A : OrbMat Λ M => A.conjTranspose := continuous_id.matrix_conjTranspose
  exact isClosed_eq h continuous_id

lemma transportGood_iff (L ε ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) (z : ℂ) (H : OrbMat Λ M) :
    TransportGood L ε ctr Ctr Cdiag nobs Q small z H ↔
      ∃ Y, (H, Y, matResolvent H z) ∈ witnessSet L ε ctr Ctr Cdiag nobs Q small := by
  constructor
  · rintro ⟨Y, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨Y, ⟨h1, h2, h4, h5, h6, h7⟩, h3⟩
  · rintro ⟨Y, ⟨h1, h2, h4, h5, h6, h7⟩, h3⟩
    exact ⟨Y, h1, h2, h3, h4, h5, h6, h7⟩

/-- On Hermitian matrices the conclusion is a closed condition. -/
lemma isClosed_good {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ))
    (small : Prop) {z : ℂ} (hz : 0 < z.im) :
    IsClosed {H : OrbMat Λ M | H.IsHermitian ∧ TransportGood L ε ctr Ctr Cdiag nobs Q small z H} := by
  set R := L * z.im⁻¹ + ε
  set K : Set (OrbMat Λ M) := Metric.closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  set S : Set (OrbMat Λ M × K) := {p | p.1.IsHermitian ∧
    (p.1, (p.2 : OrbMat Λ M), matResolvent p.1 z) ∈ witnessSet L ε ctr Ctr Cdiag nobs Q small}
  have hS : IsClosed S := by
    have hc : ContinuousOn (fun p : OrbMat Λ M × K => (p.1, (p.2 : OrbMat Λ M), matResolvent p.1 z)) {p | p.1.IsHermitian} := by
      refine ContinuousOn.prodMk continuous_fst.continuousOn (ContinuousOn.prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn ?_)
      intro p hp
      exact ((continuousAt_matResolvent hp hz).comp continuous_fst.continuousAt).continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed (isClosed_hermitian.preimage continuous_fst)
      (isClosed_witnessSet L ε ctr Ctr Cdiag nobs Q small)
  have he : {H : OrbMat Λ M | H.IsHermitian ∧ TransportGood L ε ctr Ctr Cdiag nobs Q small z H} = Prod.fst '' S := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_image, transportGood_iff]
    constructor
    · rintro ⟨hH, Y, hY⟩
      have hn : ‖Y‖ ≤ R := norm_witness_le hH hz hL hε Q hY.1.2.1 hY.2
      refine ⟨(H, ⟨Y, by simpa [K] using hn⟩), ⟨hH, hY⟩, rfl⟩
    · rintro ⟨⟨H', Y⟩, ⟨hH, hY⟩, rfl⟩
      exact ⟨hH, Y, hY⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hS

/-- The probability that the conclusion fails is the same for `s^{-1/2} H^Λ_s` and for `H^Λ_1`. -/
lemma prob_not_good_scaled {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ≥0} (hs : 0 < s) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (ctr Ctr Cdiag : ℝ) (nobs : ℕ) (Q : Finset (Fin 3 → ℤ)) (small : Prop) {z : ℂ} (hz : 0 < z.im) :
    P {ω | ¬ TransportGood L ε ctr Ctr Cdiag nobs Q small z
        ((((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω)} =
      P {ω | ¬ TransportGood L ε ctr Ctr Cdiag nobs Q small z (hermitianBM (walkMatrix c Λ) W 1 ω)} := by
  set B : Set (OrbMat Λ M) := {H | H.IsHermitian ∧ TransportGood L ε ctr Ctr Cdiag nobs Q small z H}ᶜ
  have hB : MeasurableSet B := (isClosed_good hL hε ctr Ctr Cdiag nobs Q small hz).measurableSet.compl
  have hherm : ∀ t ω, (hermitianBM (walkMatrix c Λ) W t ω).IsHermitian := fun t ω =>
    QD.Lib.M6Path.isHermitian_input _ _
  have e1 : {ω | ¬ TransportGood L ε ctr Ctr Cdiag nobs Q small z
      ((((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω)} =
      {ω | (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω ∈ B} := by
    ext ω
    have : ((((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, (hherm s ω).eq, Complex.star_def, Complex.conj_ofReal]
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, this, true_and]
  have e2 : {ω | ¬ TransportGood L ε ctr Ctr Cdiag nobs Q small z (hermitianBM (walkMatrix c Λ) W 1 ω)} =
      {ω | hermitianBM (walkMatrix c Λ) W 1 ω ∈ B} := by
    ext ω
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, hherm 1 ω, true_and]
  rw [e1, e2]
  exact prob_scaled_eq hW c hc hdeg hs hB

end QD.M9Transport
