module

public import QD.Lib.ResolventLimit
public import QD.Lib.CoordSymmetry
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Proposition 1.1: the two suprema of (1.8) as measurable functions of the matrix

  and the proof of Proposition 3.4. The supremum over `E` and `η > 0` is read on a countable
dense set; the value at `η = 0` is dominated by it, since `Im G_xx(E+i0)` is invertible when the supremum is finite. The traces at
`η = 0` are read on the matrices on which the blocks are uniformly Cauchy as `η ↓ 0` (proof of Proposition 15.2).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal

namespace QD.Moments

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The point `E + iη`. -/
noncomputable def pt (E η : ℝ) : ℂ :=
  (E : ℂ) + (η : ℂ) * Complex.I

lemma pt_im (E η : ℝ) : (pt E η).im = η := by
  simp [pt]

lemma norm_pt_le {E η : ℝ} (hE : |E| ≤ 2) (hη : 0 < η) (hη1 : η ≤ 1) : ‖pt E η‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hη]
  linarith only [hE, hη1]

/-- `‖A‖ + ‖(Im A)⁻¹‖`. -/
noncomputable def sizeOf' (A : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  matOpNorm A + matOpNorm (matImPart A)⁻¹

lemma sizeOf'_nonneg (A : Matrix (Fin M) (Fin M) ℂ) : 0 ≤ sizeOf' A :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The supremum of the first line of (1.8) over the set `t` of pairs `(E, η)`. -/
noncomputable def supSize (t : Set (ℝ × ℝ)) (x : Site) (h : Mat M) : ℝ≥0∞ :=
  ⨆ p ∈ t, ENNReal.ofReal (sizeOf' (resBlock (pt p.1 p.2) x h))

lemma measurable_supSize {t : Set (ℝ × ℝ)} (htc : t.Countable) (ht : ∀ p ∈ t, 0 < p.2) (x : Site) :
    Measurable (supSize (M := M) t x) := by
  refine Measurable.biSup t htc fun p hp => ?_
  have hz : (pt p.1 p.2).im ≠ 0 := (pt_im p.1 p.2).trans_ne (ht p hp).ne'
  have hB : QD.Lib.PairIncrement.MeasM fun h : Mat M => resBlock (pt p.1 p.2) x h := fun o o' =>
    measurable_res hz (x, o) (x, o')
  have hIm : Measurable fun h : Mat M => matImPart (resBlock (pt p.1 p.2) x h) := by
    refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
    simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact ((hB i j).sub (Complex.continuous_conj.measurable.comp (hB j i))).const_mul _
  have hinv : QD.Lib.PairIncrement.MeasM fun h : Mat M => (matImPart (resBlock (pt p.1 p.2) x h))⁻¹ := fun i j =>
    QD.Lib.MeasurableFrame.measurable_entry (QD.Lib.MeasurableFrame.measurable_inv hIm) i j
  exact ((QD.Lib.CoordSymmetry.measurable_matOpNorm hB).add
    (QD.Lib.CoordSymmetry.measurable_matOpNorm hinv)).ennreal_ofReal

section Good

variable {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- `Im G_xx(E+iη) ≻ 0` (the Ward identity, proof of Proposition 15.3). -/
lemma posDef_block (g : QD.Lib.ResolventLimit.Good h) (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x : Site) {E η : ℝ} (hE : |E| ≤ 2)
    (hη : 0 < η) (hη1 : η ≤ 1) : (matImPart (latticeResolventBlock Φ (pt E η) x x)).PosDef := by
  have hz : 0 < (pt E η).im := by rwa [pt_im]
  refine QD.Lib.DiagonalResolvent.posDef_of_sub ?_ (QD.Lib.DiagonalResolvent.posSemidef_block_lower
    SelfAdjointResolvent.proof h g.star hΦ x hz (norm_pt_le hE hη hη1))
  exact div_pos hz (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- On a good matrix the supremum over a dense set is the supremum over all `E` and `η > 0`. -/
lemma supSize_eq (g : QD.Lib.ResolventLimit.Good h) (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x : Site) {a b η0 : ℝ} (ha : -2 ≤ a)
    (hb : b ≤ 2) (hη0 : η0 ≤ 1) {t : Set (ℝ × ℝ)} (hts : t ⊆ Set.Icc a b ×ˢ Set.Ioc 0 η0)
    (htd : Set.Icc a b ×ˢ Set.Ioc 0 η0 ⊆ closure t) :
    supSize t x h = ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Ioc (0 : ℝ) η0,
      ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt E η) x x)) := by
  set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt p.1 p.2) x x)) with hf
  have hE : ∀ E ∈ Set.Icc a b, |E| ≤ 2 := fun E hE => abs_le.2 ⟨ha.trans hE.1, hE.2.trans hb⟩
  have hcont : ContinuousOn f (Set.Icc a b ×ˢ Set.Ioc 0 η0) :=
    QD.Lib.DiagonalResolvent.continuousOn_size SelfAdjointResolvent.proof hΦ x (fun p hp => hp.2.1) fun p hp =>
      posDef_block g hΦ x (hE p.1 hp.1) hp.2.1 (hp.2.2.trans hη0)
  have h1 : supSize t x h = ⨆ p ∈ t, f p := by
    refine iSup_congr fun p => iSup_congr fun hp => ?_
    have hz : (pt p.1 p.2).im ≠ 0 := (pt_im p.1 p.2).trans_ne (hts hp).2.1.ne'
    rw [resBlock_eq g hΦ hz]
  rw [h1, ← QD.Lib.DiagonalResolvent.biSup_eq_of_dense hcont hts htd, biSup_prod]

end Good

/-- A limit of invertible matrices with bounded inverses is invertible. -/
lemma isUnit_of_tendsto_of_norm_inv_le {α : Type*} {l : Filter α} [l.NeBot] {A : α → Matrix (Fin M) (Fin M) ℂ}
    {B : Matrix (Fin M) (Fin M) ℂ} (hA : Tendsto A l (𝓝 B)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, IsUnit (A i) ∧ ‖(A i)⁻¹‖ ≤ C) : IsUnit B := by
  have h1 : ∀ᶠ i in l, ‖A i - B‖ < (C + 1)⁻¹ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hA).eventually_lt_const (inv_pos.2 (by linarith only [hC]))
  obtain ⟨i, ⟨hu, hn⟩, hd⟩ := (h.and h1).exists
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hsmall : ‖(A i)⁻¹ * (A i - B)‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    refine (mul_le_mul hn hd.le (norm_nonneg _) hC).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by linarith only [hC])]
    exact lt_add_one C
  have e : (A i)⁻¹ * B = 1 - (A i)⁻¹ * (A i - B) := by
    rw [mul_sub, Matrix.nonsing_inv_mul _ hdet, sub_sub_cancel]
  have e2 : B = A i * ((A i)⁻¹ * B) := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]
  rw [e2, e]
  exact hu.mul (isUnit_one_sub_of_norm_lt_one hsmall)

/-- The value at `η = 0` is dominated by the supremum over `η > 0`, when that is finite. -/
lemma size_boundary_le {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x : Site} {E η0 : ℝ} (hη0 : 0 < η0)
    {B : Matrix (Fin M) (Fin M) ℂ} (hB : IsBoundaryBlock Φ E x x B) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hle : ∀ η ∈ Set.Ioc (0 : ℝ) η0, ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt E η) x x)) ≤ S)
    (hpos : ∀ η ∈ Set.Ioc (0 : ℝ) η0, (matImPart (latticeResolventBlock Φ (pt E η) x x)).PosDef) :
    ENNReal.ofReal (sizeOf' B) ≤ S := by
  set G : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η => latticeResolventBlock Φ (pt E η) x x with hG
  have hGB : Tendsto G (𝓝[>] 0) (𝓝 B) := hB
  have hIm : Continuous fun A : Matrix (Fin M) (Fin M) ℂ => matImPart A := by
    unfold matImPart
    fun_prop
  have hGI : Tendsto (fun η => matImPart (G η)) (𝓝[>] 0) (𝓝 (matImPart B)) := (hIm.tendsto B).comp hGB
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioc 0 η0 := Ioc_mem_nhdsGT hη0
  have hu : IsUnit (matImPart B) := by
    refine isUnit_of_tendsto_of_norm_inv_le hGI (ENNReal.toReal_nonneg (a := S)) ?_
    filter_upwards [hev] with η hη
    refine ⟨(hpos η hη).isUnit, ?_⟩
    have h := (ENNReal.ofReal_le_iff_le_toReal hS).1 (hle η hη)
    exact le_trans (le_add_of_nonneg_left (α := ℝ) (norm_nonneg _ : 0 ≤ matOpNorm (G η))) h
  have hinv : Tendsto (fun η => (matImPart (G η))⁻¹) (𝓝[>] 0) (𝓝 (matImPart B)⁻¹) := by
    have h : ContinuousAt Inv.inv (matImPart B) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    exact Filter.Tendsto.comp h hGI
  have hsz : Tendsto (fun η => ENNReal.ofReal (sizeOf' (G η))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (sizeOf' B))) :=
    ENNReal.tendsto_ofReal (hGB.norm.add hinv.norm)
  refine le_of_tendsto hsz ?_
  filter_upwards [hev] with η hη
  exact hle η hη

/-! ### The boundary values -/

/-- The diagonal blocks at the site `x` are uniformly Cauchy as `η ↓ 0`, read on the set `t` of triples `(E, η, η')`. -/
def CauchyOn (t : Set (ℝ × ℝ × ℝ)) (x : Site) (h : Mat M) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ q ∈ t, q.2.1 < 1 / ((m : ℝ) + 1) → q.2.2 < 1 / ((m : ℝ) + 1) →
    matOpNorm (resBlock (pt q.1 q.2.1) x h - resBlock (pt q.1 q.2.2) x h) ≤ 1 / ((n : ℝ) + 1)

lemma measurableSet_cauchyOn {t : Set (ℝ × ℝ × ℝ)} (htc : t.Countable) (ht : ∀ q ∈ t, 0 < q.2.1 ∧ 0 < q.2.2)
    (x : Site) : MeasurableSet {h : Mat M | CauchyOn t x h} := by
  have e : {h : Mat M | CauchyOn t x h} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q ∈ t,
      {h : Mat M | q.2.1 < 1 / ((m : ℝ) + 1) → q.2.2 < 1 / ((m : ℝ) + 1) →
        matOpNorm (resBlock (pt q.1 q.2.1) x h - resBlock (pt q.1 q.2.2) x h) ≤ 1 / ((n : ℝ) + 1)} := by
    ext h
    simp only [CauchyOn, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.biInter htc fun q hq => ?_
  have hm : QD.Lib.PairIncrement.MeasM fun h : Mat M =>
      resBlock (pt q.1 q.2.1) x h - resBlock (pt q.1 q.2.2) x h := fun o o' =>
    (measurable_res ((pt_im q.1 q.2.1).trans_ne (ht q hq).1.ne') (x, o) (x, o')).sub
      (measurable_res ((pt_im q.1 q.2.2).trans_ne (ht q hq).2.ne') (x, o) (x, o'))
  have hs : MeasurableSet {h : Mat M | matOpNorm (resBlock (pt q.1 q.2.1) x h - resBlock (pt q.1 q.2.2) x h) ≤
      1 / ((n : ℝ) + 1)} := measurableSet_le (QD.Lib.CoordSymmetry.measurable_matOpNorm hm) measurable_const
  by_cases h1 : q.2.1 < 1 / ((m : ℝ) + 1) ∧ q.2.2 < 1 / ((m : ℝ) + 1)
  · simpa only [h1.1, h1.2, true_implies] using hs
  · have e1 : {h : Mat M | q.2.1 < 1 / ((m : ℝ) + 1) → q.2.2 < 1 / ((m : ℝ) + 1) →
        matOpNorm (resBlock (pt q.1 q.2.1) x h - resBlock (pt q.1 q.2.2) x h) ≤ 1 / ((n : ℝ) + 1)} = Set.univ :=
      Set.eq_univ_of_forall fun h h2 h3 => absurd ⟨h2, h3⟩ h1
    rw [e1]
    exact MeasurableSet.univ

section Boundary

variable {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {a b : ℝ} {t : Set (ℝ × ℝ × ℝ)} {x : Site}

/-- The set of the triples `(E, η, η')`. -/
def triples (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc a b ×ˢ (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)

lemma cauchyOn_of_tendstoUniformlyOn (g : QD.Lib.ResolventLimit.Good h) (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (hts : t ⊆ triples a b) {Bf : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hU : TendstoUniformlyOn (fun η E => latticeResolventBlock Φ (pt E η) x x) Bf (𝓝[>] 0) (Set.Icc a b)) :
    CauchyOn t x h := by
  intro n
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
  have h1 := Metric.tendstoUniformlyOn_iff.1 hU _ hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine ⟨m, fun q hq h2 h3 => ?_⟩
  obtain ⟨hE, hη, hη'⟩ := hts hq
  have k1 := hsub ⟨hη.1, h2.trans hm⟩ q.1 hE
  have k2 := hsub ⟨hη'.1, h3.trans hm⟩ q.1 hE
  rw [resBlock_eq g hΦ ((pt_im _ _).trans_ne hη.1.ne'), resBlock_eq g hΦ ((pt_im _ _).trans_ne hη'.1.ne')]
  change ‖latticeResolventBlock Φ (pt q.1 q.2.1) x x - latticeResolventBlock Φ (pt q.1 q.2.2) x x‖ ≤ _
  rw [← dist_eq_norm]
  refine (dist_triangle_left _ _ (Bf q.1)).trans ?_
  exact (add_le_add k1.le k2.le).trans_eq (add_halves _)

lemma continuousOn_block_pt (hΦ : IsBorelCalculus (hamOp h).closure Φ) (x : Site) {α : Type*} [TopologicalSpace α]
    {s : Set α} {E η : α → ℝ} (hE : Continuous E) (hη : Continuous η) (hpos : ∀ q ∈ s, 0 < η q) :
    ContinuousOn (fun q => latticeResolventBlock Φ (pt (E q) (η q)) x x) s := by
  have hz : Continuous fun q => pt (E q) (η q) :=
    (Complex.continuous_ofReal.comp hE).add ((Complex.continuous_ofReal.comp hη).mul continuous_const)
  refine (QD.Lib.DiagonalResolvent.continuousOn_block SelfAdjointResolvent.proof hΦ x).comp hz.continuousOn
    fun q hq => ?_
  change 0 < (pt (E q) (η q)).im
  rw [pt_im]
  exact hpos q hq

/-- Uniformly Cauchy blocks converge uniformly, to a continuous limit. -/
lemma tendstoUniformlyOn_of_cauchyOn (g : QD.Lib.ResolventLimit.Good h) (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (hts : t ⊆ triples a b) (htd : triples a b ⊆ closure t) (hC : CauchyOn t x h) :
    ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a b) ∧
      TendstoUniformlyOn (fun η E => latticeResolventBlock Φ (pt E η) x x) Bf (𝓝[>] 0) (Set.Icc a b) := by
  set G : ℝ → ℝ → Matrix (Fin M) (Fin M) ℂ := fun E η => latticeResolventBlock Φ (pt E η) x x with hG
  set D : ℝ × ℝ × ℝ → ℝ := fun q => ‖G q.1 q.2.1 - G q.1 q.2.2‖ with hD
  have hDc : ContinuousOn D (triples a b) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · exact continuousOn_block_pt hΦ x continuous_fst (continuous_fst.comp continuous_snd) fun q hq => hq.2.1.1
    · exact continuousOn_block_pt hΦ x continuous_fst (continuous_snd.comp continuous_snd) fun q hq => hq.2.2.1
  -- the Cauchy bound at all points
  have hall : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Ioo 0 δ, ∀ η' ∈ Set.Ioo 0 δ,
      ‖G E η - G E η'‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨m, hm⟩ := hC n
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun E hE η hη η' hη' => ?_⟩
    set U : Set (ℝ × ℝ × ℝ) := {q | q.2.1 < 1 / ((m : ℝ) + 1) ∧ q.2.2 < 1 / ((m : ℝ) + 1)} with hU
    have hUo : IsOpen U :=
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hq : (E, η, η') ∈ triples a b := ⟨hE, ⟨hη.1, hη.2.le.trans hm1⟩, ⟨hη'.1, hη'.2.le.trans hm1⟩⟩
    have hcl : (E, η, η') ∈ closure (t ∩ U) := by
      rw [Set.inter_comm]
      exact hUo.inter_closure ⟨⟨hη.2, hη'.2⟩, htd hq⟩
    have himg : D (E, η, η') ∈ closure (D '' (t ∩ U)) :=
      ((hDc _ hq).mono (Set.inter_subset_left.trans hts)).mem_closure_image hcl
    refine closure_minimal ?_ isClosed_Iic himg
    rintro _ ⟨q, ⟨hqt, hqU⟩, rfl⟩
    obtain ⟨-, h2, h3⟩ := hts hqt
    have k := hm q hqt hqU.1 hqU.2
    rw [resBlock_eq g hΦ ((pt_im _ _).trans_ne h2.1.ne'), resBlock_eq g hΦ ((pt_im _ _).trans_ne h3.1.ne')] at k
    exact k
  have hlim : ∀ E ∈ Set.Icc a b, ∃ L, Tendsto (G E) (𝓝[>] 0) (𝓝 L) := by
    intro E hE
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hb⟩ := hall n
    refine ⟨G E '' Set.Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT hδ), ?_⟩
    rintro _ ⟨η, hη, rfl⟩ _ ⟨η', hη', rfl⟩
    rw [dist_eq_norm]
    exact (hb E hE η hη η' hη').trans_lt hn
  set Bf : ℝ → Matrix (Fin M) (Fin M) ℂ := fun E => limUnder (𝓝[>] 0) (G E) with hBf
  have hBl : ∀ E ∈ Set.Icc a b, Tendsto (G E) (𝓝[>] 0) (𝓝 (Bf E)) := fun E hE => tendsto_nhds_limUnder (hlim E hE)
  have hU : TendstoUniformlyOn (fun η E => G E η) Bf (𝓝[>] 0) (Set.Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hb⟩ := hall n
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη E hE
    refine lt_of_le_of_lt ?_ hn
    rw [dist_comm, dist_eq_norm]
    refine le_of_tendsto (tendsto_const_nhds.sub (hBl E hE)).norm ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with η' hη'
    exact hb E hE η hη η' hη'
  refine ⟨Bf, hU.continuousOn (Eventually.frequently ?_), hU⟩
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact continuousOn_block_pt hΦ x continuous_id continuous_const fun _ _ => hη

end Boundary

/-- The height `1/(n+1)`. -/
noncomputable def ht (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

lemma ht_pos (n : ℕ) : 0 < ht n := by
  unfold ht
  positivity

lemma tendsto_ht : Tendsto ht atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht_pos⟩

open Classical in
/-- The boundary block `G_xx(E+i0)` as a function of the matrix, on the set `S`; `0` elsewhere. -/
noncomputable def bdry (S : Set (Mat M)) (x : Site) (E : ℝ) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => limUnder atTop fun n => if h ∈ S then res (pt E (ht n)) (x, o) (x, o') h else 0

lemma tendsto_bdry {S : Set (Mat M)} {h : Mat M} (hS : h ∈ S) (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {x : Site} {E : ℝ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : IsBoundaryBlock Φ E x x B) : bdry S x E h = B := by
  classical
  ext o o'
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun n => latticeResolventBlock Φ (pt E (ht n)) x x) atTop (𝓝 B) := hB.comp tendsto_ht
  have h2 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 o) o'
  refine h2.congr fun n => ?_
  have hz : (pt E (ht n)).im ≠ 0 := (pt_im _ _).trans_ne (ht_pos n).ne'
  rw [ite_eq_left hS, ← resBlock_eq g hΦ hz]
  rfl

lemma measurable_bdry {S : Set (Mat M)} (hSm : MeasurableSet S) (x : Site) (E : ℝ)
    (hS : ∀ h ∈ S, ∀ o o' : Fin M, ∃ L, Tendsto (fun n => res (pt E (ht n)) (x, o) (x, o') h) atTop (𝓝 L))
    (o o' : Fin M) : Measurable fun h => bdry S x E h o o' := by
  classical
  set f : ℕ → Mat M → ℂ := fun n h => if h ∈ S then res (pt E (ht n)) (x, o) (x, o') h else 0 with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    Measurable.ite hSm (measurable_res ((pt_im _ _).trans_ne (ht_pos n).ne') _ _) measurable_const
  have key : ∀ h, Tendsto (fun n => f n h) atTop (𝓝 (bdry S x E h o o')) := by
    intro h
    change Tendsto (fun n => f n h) atTop (𝓝 (limUnder atTop fun n => f n h))
    refine tendsto_nhds_limUnder ?_
    by_cases c : h ∈ S
    · obtain ⟨L, hL⟩ := hS h c o o'
      exact ⟨L, hL.congr fun n => (ite_eq_left c).symm⟩
    · exact ⟨0, tendsto_const_nhds.congr fun n => (ite_eq_right c).symm⟩
  exact measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.2 key)

/-- The supremum of the second line of (1.8) over the set `t` of energies. -/
noncomputable def supTrace (S : Set (Mat M)) (t : Set ℝ) (x : Site) (h : Mat M) : ℝ≥0∞ :=
  ⨆ E ∈ t, ENNReal.ofReal ‖(M : ℂ)⁻¹ * (bdry S x E h).trace - mscBoundary E‖

lemma measurable_supTrace {S : Set (Mat M)} (hSm : MeasurableSet S) {t : Set ℝ} (htc : t.Countable) (x : Site)
    (hS : ∀ E ∈ t, ∀ h ∈ S, ∀ o o' : Fin M, ∃ L, Tendsto (fun n => res (pt E (ht n)) (x, o) (x, o') h) atTop (𝓝 L)) :
    Measurable (supTrace S t x) := by
  refine Measurable.biSup t htc fun E hE => ?_
  have htr : Measurable fun h => (bdry S x E h).trace :=
    Finset.measurable_sum _ fun o _ => measurable_bdry hSm x E (hS E hE) o o
  exact ((htr.const_mul _).sub_const _).norm.ennreal_ofReal

/-- The supremum over a dense set of energies is the supremum over the interval, for a continuous family of boundary blocks. -/
lemma supTrace_eq {S : Set (Mat M)} {h : Mat M} {x : Site} {a b : ℝ} {t : Set ℝ} (hts : t ⊆ Set.Icc a b)
    (htd : Set.Icc a b ⊆ closure t) {B : ℝ → Matrix (Fin M) (Fin M) ℂ} (hBc : ContinuousOn B (Set.Icc a b))
    (hB : ∀ E ∈ Set.Icc a b, bdry S x E h = B E) :
    supTrace S t x h = ⨆ E ∈ Set.Icc a b, ENNReal.ofReal ‖(M : ℂ)⁻¹ * (B E).trace - mscBoundary E‖ := by
  set f : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal ‖(M : ℂ)⁻¹ * (B E).trace - mscBoundary E‖ with hf
  have hmsc : Continuous mscBoundary := by
    unfold mscBoundary
    fun_prop
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have htr : Continuous fun A : Matrix (Fin M) (Fin M) ℂ => A.trace := Continuous.matrix_trace continuous_id
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul (htr.comp_continuousOn hBc)).sub hmsc.continuousOn).norm
  have h1 : supTrace S t x h = ⨆ E ∈ t, f E := by
    refine iSup_congr fun E => iSup_congr fun hE => ?_
    rw [hB E (hts hE)]
  rw [h1, QD.Lib.DiagonalResolvent.biSup_eq_of_dense hcont hts htd]

end QD.Moments
