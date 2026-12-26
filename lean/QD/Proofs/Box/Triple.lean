module

public import QD.Proofs.Box.Final
public import QD.Statements.Exist.AugmentBrownian
public import QD.Statements.M8.M8InitlawClaim
public import QD.Defs.M8.Law
public import QD.Lib.ClauseSetOpen
public import QD.Lib.CoordLaw
public import QD.Lib.PersistShared
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.M8Stretch.Stop

/-!
# Proposition 13.2: measurability, scaling of the law and the regularized triple

The failure event is measurable and, by Brownian scaling, may be read at the time `s_fin`; the bound of the diagonal blocks
passes to the law `P'`; the triple of `M8LawClaim` is replaced by one with continuous paths and adapted drift integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal ENNReal

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The event of the box estimate is measurable -/

/-- The conclusion of Proposition 13.2 for one time-one matrix. -/
def Good (cB CB E ℓ ℓin : ℝ) (nobs : ℕ) (Λobs : Finset (Fin 3 → ℤ)) (small : Prop)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    M8.BoxBounds cB CB E ℓ ℓin nobs Λobs H Y ∧ (¬ small → M8.BoxDiagBound CB Λobs Y)

lemma norm_matResolvent_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖matResolvent H z‖ ≤ z.im⁻¹ :=
  norm_le_inv_of_ward hz (W := (z.im : ℂ) • 1) le_rfl (by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact im_resolvent hH hz)

lemma continuous_matResolvent_herm {z : ℂ} (hz : 0 < z.im) :
    Continuous fun H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} => matResolvent H.1 z := by
  refine continuous_iff_continuousAt.2 fun H => ?_
  have hdet : (H.1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sub_smul H.2 hz)).ne_zero
  have h1 : ContinuousAt (Inv.inv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (H.1 - z • 1) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  unfold matResolvent
  exact h1.comp (f := fun H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} => H.1 - z • 1)
    (continuous_subtype_val.sub continuous_const).continuousAt

/-- The event of the box estimate, on Hermitian matrices, is closed. -/
lemma isClosed_good {cB CB E ℓ ℓin : ℝ} {nobs : ℕ} {Λobs : Finset (Fin 3 → ℤ)} {small : Prop} (hℓ : 0 < ℓ)
    (hℓin : 0 ≤ ℓin) : IsClosed {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good cB CB E ℓ ℓin nobs Λobs small H.1} := by
  set z : ℂ := (E : ℂ) + Complex.I * ((ℓ ^ (-2 : ℝ) : ℝ) : ℂ) with hz
  have hzim : z.im = ℓ ^ (-2 : ℝ) := by rw [hz, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
    Complex.ofReal_re, zero_add]
  have hz0 : 0 < z.im := hzim ▸ Real.rpow_pos_of_pos hℓ _
  set r : ℝ := ℓin * z.im⁻¹ with hr
  set K := Metric.closedBall (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) r with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set C : Set ({H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K) :=
    {p | M8.BoxBounds cB CB E ℓ ℓin nobs Λobs p.1.1 p.2.1 ∧ (¬ small → M8.BoxDiagBound CB Λobs p.2.1)} with hC
  have hCc : IsClosed C := by
    have hY : Continuous fun p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hG : Continuous fun p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K =>
        matResolvent p.1.1 z := (continuous_matResolvent_herm hz0).comp continuous_fst
    have hbl : ∀ x : Λ, Continuous fun p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K =>
        block p.2.1 x x := fun x =>
      continuous_matrix fun a b => hY.matrix_elem (x, a) (x, b)
    have h1 : IsClosed {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
        orbProjSet M Λobs * p.2.1 * orbProjSet M Λobs = p.2.1} :=
      isClosed_eq ((continuous_const.mul hY).mul continuous_const) hY
    have h2 := (QD.Lib.BranchRegularity.isClosed_posSemidef (n := Λ × Fin M)).preimage hY
    have h3 := (QD.Lib.BranchRegularity.isClosed_posSemidef (n := Λ × Fin M)).preimage
      (show Continuous fun p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K =>
        (ℓin : ℂ) • (orbProjSet M Λobs * matImPart (matResolvent p.1.1 z) * orbProjSet M Λobs) - p.2.1 by
        have hIm : Continuous fun p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K =>
            matImPart (matResolvent p.1.1 z) :=
          Continuous.const_smul (hG.sub hG.matrix_conjTranspose) ((2 * Complex.I)⁻¹ : ℂ)
        exact (Continuous.const_smul ((continuous_const.mul hIm).mul continuous_const) (ℓin : ℂ)).sub hY)
    have h4 : IsClosed {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
        cB * M * (nobs : ℝ) ^ 3 ≤ (p.2.1.trace).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp hY.matrix_trace)
    have h5 : IsClosed {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
        ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Λobs), ((block p.2.1 x x).trace.re) ^ 2 ≤
          CB * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3} :=
      isClosed_le (continuous_finsetSum _ fun x _ => (Complex.continuous_re.comp (hbl x).matrix_trace).pow 2)
        continuous_const
    have h6 : IsClosed {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
        ((p.2.1 * p.2.1).trace).re ≤ ℓin ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5} :=
      isClosed_le (Complex.continuous_re.comp (hY.mul hY).matrix_trace) continuous_const
    have h7 : IsClosed {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
        ¬ small → M8.BoxDiagBound CB Λobs p.2.1} := by
      by_cases hs : small
      · simp [hs]
      · have e : {p : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} × K |
            ¬ small → M8.BoxDiagBound CB Λobs p.2.1} =
            ⋂ x : Λ, ⋂ _ : x.1 ∈ Λobs, {p | ‖block p.2.1 x x‖ ≤ CB} := by
          ext p
          simp only [mem_ofPred_eq, mem_iInter]
          exact ⟨fun h => h hs, fun h _ => h⟩
        rw [e]
        exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (hbl x).norm continuous_const
    exact (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))).inter h7
  have e : {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good cB CB E ℓ ℓin nobs Λobs small H.1} = Prod.fst '' C := by
    ext H
    constructor
    · rintro ⟨Y, hB, hD⟩
      have hYK : Y ∈ K := by
        rw [hK, mem_closedBall_zero_iff]
        refine (norm_le_of_psd_le hB.2.1 hB.2.2.1).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓin, hr]
        refine mul_le_mul_of_nonneg_left ?_ hℓin
        refine (norm_mul_le _ _).trans ?_
        have h1 := QD.Lib.PersistShared.norm_orbProjSet_le (Λ := Λ) (M := M) Λobs
        have h2 : ‖matImPart (matResolvent H.1 z)‖ ≤ z.im⁻¹ :=
          (QD.Lib.MatImPart.norm_matImPart_le _).trans (norm_matResolvent_le H.2 hz0)
        have h3 := (norm_mul_le (orbProjSet M Λobs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
          (matImPart (matResolvent H.1 z))).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
        rw [one_mul] at h3
        refine (mul_le_mul h3 h1 (norm_nonneg _) (inv_nonneg.2 hz0.le)).trans_eq (mul_one _)
      exact ⟨(H, ⟨Y, hYK⟩), ⟨hB, hD⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.1, hp.1, hp.2⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hCc

/-- The Hermitian matrices satisfying the box estimate form a measurable set of matrices. -/
lemma measurableSet_goodSet {cB CB E ℓ ℓin : ℝ} {nobs : ℕ} {Λobs : Finset (Fin 3 → ℤ)} {small : Prop} (hℓ : 0 < ℓ)
    (hℓin : 0 ≤ ℓin) : MeasurableSet (Subtype.val '' {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good cB CB E ℓ ℓin nobs Λobs small H.1}) := by
  set T : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    Subtype.val '' {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good cB CB E ℓ ℓin nobs Λobs small H.1} with hT
  have hTc : IsClosed T := by
    refine IsClosed.isClosedMap_subtype_val ?_ _ (isClosed_good hℓ hℓin)
    exact isClosed_eq (by fun_prop : Continuous fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => Hᴴ) continuous_id
  have hof : Continuous fun A : Λ × Fin M → Λ × Fin M → ℂ => (Matrix.of A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hm : MeasurableSet ((fun A : Λ × Fin M → Λ × Fin M → ℂ =>
      (Matrix.of A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ⁻¹' T) := (hTc.preimage hof).measurableSet
  exact hm

lemma mem_goodSet {cB CB E ℓ ℓin : ℝ} {nobs : ℕ} {Λobs : Finset (Fin 3 → ℤ)} {small : Prop}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) :
    H ∈ Subtype.val '' {H : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} |
      Good cB CB E ℓ ℓin nobs Λobs small H.1} ↔ Good cB CB E ℓ ℓin nobs Λobs small H := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact hK
  · exact fun h => ⟨⟨H, hH⟩, h, rfl⟩

/-! ### Brownian scaling of the input at one time -/

/-- `(√s)⁻¹ H_s` has the law of `H_1`. -/
lemma measure_scaled {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) {s : ℝ≥0} (hs : 0 < s)
    {B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)} (hB : MeasurableSet B) :
    P {ω | ((√s)⁻¹ : ℝ) • hermitianBM S W s ω ∈ B} = P {ω | hermitianBM S W 1 ω ∈ B} := by
  set Φ : (CubeDirection Λ M → ℝ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun v => ∑ ι : CubeDirection Λ M, ((v ι : ℝ) : ℂ) • direction S ι with hΦ
  have hΦm : Measurable Φ := by
    refine Continuous.measurable ?_
    exact continuous_finsetSum _ fun ι _ =>
      (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const
  have hH : ∀ t ω, hermitianBM S W t ω = Φ fun ι => W ι.toLattice t ω := fun _ _ => rfl
  set c : ℝ := (√s)⁻¹ with hc
  have hlin : ∀ v : CubeDirection Λ M → ℝ, c • Φ v = Φ fun ι => c * v ι := by
    intro v
    simp only [hΦ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
  set sc : (CubeDirection Λ M → ℝ) → (CubeDirection Λ M → ℝ) := fun v ι => c * v ι with hsc
  have hscm : Measurable sc := by
    refine Measurable.of_eval fun ι => ?_
    simp only [hsc]
    exact measurable_const.mul (measurable_pi_apply ι)
  obtain ⟨h1m, h1⟩ := QD.Lib.CoordLaw.map_coords (Λ := Λ) hW 1
  obtain ⟨hsm, h2⟩ := QD.Lib.CoordLaw.map_coords (Λ := Λ) hW s
  have hlaw : (QD.Lib.CoordLaw.coordLaw Λ M s).map sc = QD.Lib.CoordLaw.coordLaw Λ M 1 := by
    have hg : (gaussianReal 0 s).map (c * ·) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      refine NNReal.eq ?_
      change c ^ 2 * (s : ℝ) = 1
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      rw [hc, inv_pow, Real.sq_sqrt hs'.le, inv_mul_cancel₀ hs'.ne']
    unfold QD.Lib.CoordLaw.coordLaw
    have : ∀ _ : CubeDirection Λ M, SigmaFinite ((gaussianReal 0 s).map (c * ·)) := fun _ => by
      rw [hg]; infer_instance
    rw [hsc, Measure.pi_map_pi (f := fun _ x => c * x) fun _ => (measurable_const_mul c).aemeasurable, hg]
  have hBm : MeasurableSet (Φ ⁻¹' B) := hB.preimage hΦm
  have e1 : {ω | c • hermitianBM S W s ω ∈ B} = (fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω) ⁻¹'
      (sc ⁻¹' (Φ ⁻¹' B)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, hH, hlin, hsc]
  have e2 : {ω | hermitianBM S W 1 ω ∈ B} = (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω) ⁻¹' (Φ ⁻¹' B) := rfl
  rw [e1, e2, ← Measure.map_apply hsm (hBm.preimage hscm), h2, ← Measure.map_apply hscm hBm, hlaw, ← h1,
    Measure.map_apply h1m hBm]

/-! ### The bound of the diagonal blocks under `P'` -/

/-- The bound of the diagonal blocks of the initial resolvent holds with the same probability for every Brownian family. -/
lemma diag_transfer (hstab : QD.Stability.Stmt) (hlaw : QD.M8InitlawClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {Ω Ω' : Type} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {What : LatticeDirection M → ℝ≥0 → Ω' → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hW' : IsBrownianFamily P' ℱ' What) {s₀ : ℝ≥0} (hs₀ : (s₀ : ℝ) ≤ 1) {z : ℂ} (hz : 0 < z.im) (C : ℝ) :
    let S := walkMatrix c Λ
    let Bd : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H => ∀ g : Λ → ℂ, IsUpperSolution H S s₀ z g →
      ∀ x : Λ, ‖block (shiftedResolvent H S s₀ z g) x x‖ ≤ C
    P' {ω | ¬ Bd (hermitianBM S What s₀ ω)} = P {ω | ¬ Bd (hermitianBM S W s₀ ω)} := by
  intro S Bd
  set X := {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ // H.IsHermitian} with hX
  obtain ⟨u, huc, hu, huniq⟩ := QD.Lib.ClauseSetOpen.exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM hz
    (X := X) (H := fun H => H.1) (u := fun _ => (s₀ : ℝ)) continuous_subtype_val continuous_const (fun H => H.2)
    (fun _ => s₀.2) (fun _ => hs₀)
  have hGm : Measurable fun H : X => shiftedResolvent H.1 S s₀ z (u H) :=
    QD.Lib.BranchMeasurable.measurable_shiftedResolvent measurable_subtype_coe huc.measurable
  set B : Set X := {H | ∀ x : Λ, ‖block (shiftedResolvent H.1 S s₀ z (u H)) x x‖ ≤ C}ᶜ with hB
  have hBm : MeasurableSet B := by
    refine MeasurableSet.compl ?_
    have e : {H : X | ∀ x : Λ, ‖block (shiftedResolvent H.1 S s₀ z (u H)) x x‖ ≤ C} =
        ⋂ x : Λ, {H : X | ‖block (shiftedResolvent H.1 S s₀ z (u H)) x x‖ ≤ C} := by
      ext H
      simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun x => measurableSet_le (Measurable.norm ?_) measurable_const
    have hbl : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => block G x x :=
      continuous_matrix fun a b => continuous_id.matrix_elem (x, a) (x, b)
    exact hbl.measurable.comp hGm
  have hBm' : MeasurableSet (Subtype.val '' B) := by
    refine MeasurableSet.subtype_image ?_ hBm
    exact (isClosed_eq (by fun_prop : Continuous fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => Hᴴ)
      continuous_id).measurableSet
  have key : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → (¬ Bd H ↔ H ∈ Subtype.val '' B) := by
    intro H hH
    have h1 : Bd H ↔ ∀ x : Λ, ‖block (shiftedResolvent H S s₀ z (u ⟨H, hH⟩)) x x‖ ≤ C := by
      constructor
      · exact fun h => h _ (hu ⟨H, hH⟩)
      · intro h g hg
        rw [huniq ⟨H, hH⟩ g hg]
        exact h
    rw [h1]
    constructor
    · exact fun h => ⟨⟨H, hH⟩, h, rfl⟩
    · rintro ⟨K, hK, rfl⟩
      exact hK
  have e1 : {ω | ¬ Bd (hermitianBM S What s₀ ω)} = {ω | hermitianBM S What s₀ ω ∈ Subtype.val '' B} :=
    Set.ext fun ω => key _ (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _)
  have e2 : {ω | ¬ Bd (hermitianBM S W s₀ ω)} = {ω | hermitianBM S W s₀ ω ∈ Subtype.val '' B} :=
    Set.ext fun ω => key _ (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _)
  rw [e1, e2]
  exact (hlaw n Λ hΛ c M Ω Ω' mΩ mΩ' P P' ℱ ℱ' W What hW hW' s₀).1 _ hBm'

/-! ### The regularized triple -/

/-- The integral of a drift which vanishes after `s_F` stops at `s_F`. -/
lemma integral_min_eq {f : ℝ → ℂ} {sF a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hsF : 0 ≤ sF)
    (hf : ∀ u, sF < u → f u = 0) (hint : IntervalIntegrable f volume 0 sF) :
    ∫ u in a..b, f u = ∫ u in (min a sF)..(min b sF), f u := by
  have hzero : ∀ c d : ℝ, sF ≤ c → c ≤ d → IntervalIntegrable f volume c d ∧ ∫ u in c..d, f u = 0 := by
    intro c d hc hcd
    have h : ∀ u ∈ uIoc c d, f u = 0 := by
      intro u hu
      rw [uIoc_of_le hcd] at hu
      exact hf u (hc.trans_lt hu.1)
    refine ⟨(intervalIntegrable_const (c := (0 : ℂ))).congr fun u hu => (h u hu).symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ)) (ae_of_all _ h),
      intervalIntegral.integral_zero]
  rcases le_or_gt b sF with hb | hb
  · rw [min_eq_left (hab.trans hb), min_eq_left hb]
  rw [min_eq_right hb.le]
  rcases le_or_gt a sF with ha' | ha'
  · rw [min_eq_left ha']
    have h1 : IntervalIntegrable f volume a sF := by
      refine hint.mono_set ?_
      rw [uIcc_of_le ha', uIcc_of_le hsF]
      exact Icc_subset_Icc_left ha
    obtain ⟨h2, h3⟩ := hzero sF b le_rfl hb.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, h3, add_zero]
  · rw [min_eq_right ha'.le, intervalIntegral.integral_same]
    exact (hzero a b ha'.le hab).2

/-- **The regularized triple** (the completion of (13.8)): every path of the driving motions is continuous and the drift
integrals are adapted. -/
lemma regularize (haug : QD.AugmentBrownian.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω}
    {ℱ ℱ' : Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ} {W What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sF : ℝ≥0} (hWm : ∀ i t, Measurable[ℱ t] (W i t))
    (h : M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF) :
    ∃ (ℱ'' : Filtration ℝ≥0 mΩ) (What' : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot' : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P' ℱ ℱ'' S W What' Hdot' sF ∧ (∀ ι ω, Continuous fun t => What' ι t ω) ∧
      (∀ a b : ℝ≥0, a ≤ b → Measurable[ℱ'' b] fun ω => M8.driftIncrement (fun u => Hdot' u ω) a b) ∧
      M8.lawEnergy P' Hdot' sF = M8.lawEnergy P' Hdot sF := by
  classical
  obtain ⟨hinc, hBr, hDm, hDH, hDi, hid⟩ := h
  set A : Ω → Prop := fun ω => (∀ i, Continuous fun t => What i t ω) ∧
    (∀ p q, IntervalIntegrable (fun u => Hdot u ω p q) volume 0 sF) ∧
    ∀ s : ℝ≥0, s ≤ sF → hermitianBM S W s ω = hermitianBM S What s ω + M8.driftIncrement (fun u => Hdot u ω) 0 s
    with hA
  have hAae : ∀ᵐ ω ∂P', A ω := by
    have h1 : ∀ᵐ ω ∂P', ∀ i, Continuous fun t => What i t ω := ae_all_iff.2 fun i => (hBr.2.1 i).cont
    filter_upwards [h1, hDi, hid] with ω a b c
    exact ⟨a, b, c⟩
  set N : Set Ω := toMeasurable P' {ω | ¬ A ω} with hN
  have hNm : MeasurableSet[mΩ] N := measurableSet_toMeasurable _ _
  have hN0 : P' N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hAae
  have hNA : ∀ ω, ω ∉ N → A ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have haeN : ∀ᵐ ω ∂P', ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  set G : MeasurableSpace Ω := MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P' N = 0} with hG
  set ℱ'' : Filtration ℝ≥0 mΩ :=
    ⟨fun t => ℱ' t ⊔ G, fun _ _ h => sup_le_sup_right (ℱ'.mono h) _,
      fun t => sup_le (ℱ'.le t) (MeasurableSpace.generateFrom_le fun _ h => h.1)⟩ with hℱ''
  have hNF : ∀ t, MeasurableSet[ℱ'' t] N := fun t =>
    (le_sup_right : G ≤ ℱ' t ⊔ G) _ (MeasurableSpace.measurableSet_generateFrom ⟨hNm, hN0⟩)
  set What' : LatticeDirection M → ℝ≥0 → Ω → ℝ := fun i t => Nᶜ.indicator (What i t) with hWhat'
  set Hdot' : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω =>
    if u ≤ (sF : ℝ) then (if ω ∈ N then 0 else Hdot u ω) else 0 with hHdot'
  have hBr' : IsBrownianFamily P' ℱ'' What' :=
    (haug Ω mΩ P' ℱ' ℱ'' (LatticeDirection M) What hBr fun _ => rfl).2 N hNm hN0
  have hinc' : ∀ t : ℝ≥0, ℱ t ≤ ℱ'' t := fun t => le_trans (fun A hA => hinc t A hA) le_sup_left
  have hW' : ∀ ω, ω ∉ N → ∀ s, hermitianBM S What' s ω = hermitianBM S What s ω := by
    intro ω hω s
    unfold hermitianBM
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [hWhat', indicator_of_mem (mem_compl hω)]
  have hD' : ∀ ω, ω ∉ N → ∀ u, u ≤ (sF : ℝ) → Hdot' u ω = Hdot u ω := by
    intro ω hω u hu
    simp only [hHdot', ite_eq_left hu, ite_eq_right hω]
  have hsF0 : (0 : ℝ) ≤ sF := sF.2
  have hint : ∀ ω p q, IntervalIntegrable (fun u => Hdot' u ω p q) volume 0 sF := by
    intro ω p q
    by_cases hω : ω ∈ N
    · have e : (fun u => Hdot' u ω p q) = fun _ => (0 : ℂ) := by
        funext u
        simp only [hHdot', ite_eq_left hω]
        split_ifs <;> rfl
      rw [e]
      exact intervalIntegrable_const
    · refine ((hNA ω hω).2.1 p q).congr fun u hu => ?_
      rw [uIoc_of_le hsF0] at hu
      simp only [hD' ω hω u hu.2]
  have hdi : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, s ≤ sF →
      M8.driftIncrement (fun u => Hdot' u ω) 0 s = M8.driftIncrement (fun u => Hdot u ω) 0 s := by
    intro ω hω s hs
    ext p q
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg s)] at hu
    change Hdot' u ω p q = Hdot u ω p q
    rw [hD' ω hω u (hu.2.trans (NNReal.coe_le_coe.2 hs))]
  have hid' : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, s ≤ sF →
      hermitianBM S W s ω = hermitianBM S What' s ω + M8.driftIncrement (fun u => Hdot' u ω) 0 s := by
    intro ω hω s hs
    rw [hW' ω hω, hdi ω hω s hs]
    exact (hNA ω hω).2.2 s hs
  refine ⟨ℱ'', What', Hdot', ⟨fun t A hA => hinc' t A hA, hBr', ?_, ?_, ae_of_all _ hint, ?_⟩, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : (u : ℝ) ≤ sF
    · have e : Hdot' u = fun ω => if ω ∈ N then 0 else Hdot u ω := by
        funext ω
        simp only [hHdot', ite_eq_left hu]
      rw [e]
      exact Measurable.ite (hNF u) measurable_const ((hDm u).mono le_sup_left le_rfl)
    · have e : Hdot' u = fun _ => 0 := by
        funext ω
        simp only [hHdot', ite_eq_right hu]
      rw [e]
      exact measurable_const
  · intro u ω
    have h0 : (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian ∧
        IsRangeOne (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      refine ⟨Matrix.isHermitian_zero, ?_⟩
      unfold IsRangeOne
      intros
      rfl
    simp only [hHdot']
    split_ifs
    exacts [h0, hDH u ω, h0]
  · filter_upwards [haeN] with ω hω s hs
    exact hid' ω hω s hs
  · intro ι ω
    by_cases hω : ω ∈ N
    · have e : (fun t => What' ι t ω) = fun _ => 0 := by
        funext t
        simp only [hWhat', indicator_of_notMem (notMem_compl_iff.2 hω)]
      rw [e]
      exact continuous_const
    · simpa only [hWhat', indicator_of_mem (mem_compl hω)] using (hNA ω hω).1 ι
  · intro a b hab
    set a' := min a sF with ha'
    set b' := min b sF with hb'
    have hab' : a' ≤ b' := min_le_min_right _ hab
    set F : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω =>
      (hermitianBM S W b' ω - hermitianBM S What' b' ω) - (hermitianBM S W a' ω - hermitianBM S What' a' ω) with hF
    have e : (fun ω => M8.driftIncrement (fun u => Hdot' u ω) a b) = fun ω => if ω ∈ N then 0 else F ω := by
      funext ω
      have h1 : M8.driftIncrement (fun u => Hdot' u ω) a b = M8.driftIncrement (fun u => Hdot' u ω) a' b' := by
        ext p q
        change ∫ u in (a : ℝ)..b, Hdot' u ω p q = ∫ u in (a' : ℝ)..b', Hdot' u ω p q
        rw [ha', hb', NNReal.coe_min, NNReal.coe_min]
        refine integral_min_eq a.2 (NNReal.coe_le_coe.2 hab) hsF0 (fun u hu => ?_) (hint ω p q)
        simp only [hHdot', ite_eq_right (not_le.2 hu), Matrix.zero_apply]
      rw [h1]
      split_ifs with hω
      · ext p q
        change ∫ u in (a' : ℝ)..b', Hdot' u ω p q = 0
        have e0 : (fun u => Hdot' u ω p q) = fun _ => (0 : ℂ) := by
          funext u
          simp only [hHdot', ite_eq_left hω]
          split_ifs <;> rfl
        rw [e0, intervalIntegral.integral_zero]
      · have ha2 : a' ≤ sF := min_le_right _ _
        have hb2 : b' ≤ sF := min_le_right _ _
        have h2 : M8.driftIncrement (fun u => Hdot' u ω) a' b' =
            M8.driftIncrement (fun u => Hdot' u ω) 0 b' - M8.driftIncrement (fun u => Hdot' u ω) 0 a' := by
          ext p q
          have hsub : ∀ t : ℝ≥0, t ≤ sF → IntervalIntegrable (fun u => Hdot' u ω p q) volume 0 t := by
            intro t ht
            refine (hint ω p q).mono_set ?_
            rw [uIcc_of_le (NNReal.coe_nonneg t), uIcc_of_le hsF0]
            exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
          exact (intervalIntegral.integral_interval_sub_left (hsub b' hb2) (hsub a' ha2)).symm
        have h3 : ∀ t : ℝ≥0, t ≤ sF → M8.driftIncrement (fun u => Hdot' u ω) 0 t =
            hermitianBM S W t ω - hermitianBM S What' t ω := by
          intro t ht
          rw [hid' ω hω t ht, add_sub_cancel_left]
        rw [h2, h3 b' hb2, h3 a' ha2]
    rw [e]
    have hWb : ∀ t : ℝ≥0, t ≤ b → Measurable[ℱ'' b] fun ω => hermitianBM S W t ω := fun t ht =>
      QD.Lib.M8Stretch.measurable_hermitianBM S fun i => (hWm i t).mono ((hinc' t).trans (ℱ''.mono ht)) le_rfl
    have hWb' : ∀ t : ℝ≥0, t ≤ b → Measurable[ℱ'' b] fun ω => hermitianBM S What' t ω := fun t ht =>
      QD.Lib.M8Stretch.measurable_hermitianBM S fun i => (hBr'.2.2.2.1 i t).mono (ℱ''.mono ht) le_rfl
    have hb'b : b' ≤ b := min_le_left _ _
    have ha'b : a' ≤ b := (min_le_left _ _).trans hab
    refine Measurable.ite (hNF b) measurable_const ?_
    refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ'' b) _ fun p q => ?_
    have hent : ∀ {f : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Measurable[ℱ'' b] f →
        Measurable[ℱ'' b] fun ω => f ω p q := fun hf => (measurable_pi_apply q).comp ((measurable_pi_apply p).comp hf)
    exact ((hent (hWb b' hb'b)).sub (hent (hWb' b' hb'b))).sub ((hent (hWb a' ha'b)).sub (hent (hWb' a' ha'b)))
  · unfold M8.lawEnergy
    refine lintegral_congr_ae ?_
    filter_upwards [haeN] with ω hω
    exact setLIntegral_congr_fun measurableSet_Icc fun u hu => by simp only [hD' ω hω u hu.2]

end QD.Box
