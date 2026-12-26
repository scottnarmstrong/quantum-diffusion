module

public import QD.Defs.Setting.Boundary
public import QD.Lib.BrownianExists
public import QD.Lib.ResolventLimit
public import QD.Lib.HermitianResolvent
public import QD.Lib.Walk
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Basic
public import QD.Lib.BrownianProd

/-!
# Proposition 17.2: the probability spaces

§17, Proposition 17.1. (a) A Brownian family with an independent `ℱ₀`-measurable field of law `μ` (for
Proposition 17.1). (b) A realization `(c, H)` with the conditional law (H) on which the boundary block `G_00(E+i0)` exists almost
surely
(for the rate `J^{-1/4}` of Lemma 17.5): the set of matrices on which it exists is measurable, since the resolvent is locally
Lipschitz in the height, uniformly in the truncation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace QD.PLimit

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

variable {M : ℕ}

/-- The resolvent of the truncation is Lipschitz in the height, uniformly in the truncation. -/
lemma norm_truncRes_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (E : ℝ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    (a b : Site × Fin M) (k : ℕ) :
    ‖truncRes ((E : ℂ) + (η : ℂ) * Complex.I) a b k h - truncRes ((E : ℂ) + (η' : ℂ) * Complex.I) a b k h‖ ≤
      |η - η'| * (η⁻¹ * η'⁻¹) := by
  classical
  have hR : (0 : ℝ) ≤ |η - η'| * (η⁻¹ * η'⁻¹) := by positivity
  by_cases hk : a ∈ ball M k ∧ b ∈ ball M k
  swap
  · rw [truncRes, truncRes, dite_eq_right fun c => hk c.2, dite_eq_right fun c => hk c.2, sub_zero, norm_zero]
    exact hR
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I with hz
  set z' : ℂ := (E : ℂ) + (η' : ℂ) * Complex.I with hz'
  have him : z.im = η := by simp [hz]
  have him' : z'.im = η' := by simp [hz']
  have hz0 : z.im ≠ 0 := him ▸ hη.ne'
  have hz0' : z'.im ≠ 0 := him' ▸ hη'.ne'
  set T := trunc h k with hT
  have hherm : T.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change starRingEnd ℂ (h j.1 i.1) = h i.1 j.1
    rw [g.herm i.1 j.1, Complex.conj_conj]
  set X := (T - z • (1 : Matrix (ball M k) (ball M k) ℂ))⁻¹ with hX
  set Y := (T - z' • (1 : Matrix (ball M k) (ball M k) ℂ))⁻¹ with hY
  have hXi : X * (T - z • 1) = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hherm hz0))
  have hYi : (T - z' • 1) * Y = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hherm hz0'))
  have hid : X - Y = (z - z') • (X * Y) := by
    have e : (T - z' • (1 : Matrix (ball M k) (ball M k) ℂ)) - (T - z • 1) = (z - z') • 1 := by
      rw [sub_sub_sub_cancel_left, sub_smul]
    calc X - Y = X * ((T - z' • 1) * Y) - (X * (T - z • 1)) * Y := by rw [hXi, hYi, mul_one, one_mul]
      _ = X * ((T - z' • 1) - (T - z • 1)) * Y := by noncomm_ring
      _ = (z - z') • (X * Y) := by rw [e, mul_smul_comm, mul_one, smul_mul_assoc]
  have hnX : ‖X‖ ≤ η⁻¹ := by
    have := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hherm hz0
    rwa [him, abs_of_pos hη] at this
  have hnY : ‖Y‖ ≤ η'⁻¹ := by
    have := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hherm hz0'
    rwa [him', abs_of_pos hη'] at this
  have hzz : ‖z - z'‖ = |η - η'| := by
    have e : z - z' = ((η - η' : ℝ) : ℂ) * Complex.I := by
      rw [hz, hz']
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [truncRes, truncRes, dite_eq_left ⟨g, hk⟩, dite_eq_left ⟨g, hk⟩]
  change ‖(X - Y) ⟨a, hk.1⟩ ⟨b, hk.2⟩‖ ≤ _
  refine (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans ?_
  rw [hid, norm_smul, hzz]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hnX hnY (norm_nonneg _) (inv_nonneg.2 hη.le)))
    (abs_nonneg _)

lemma norm_res_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (E : ℝ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') (a b : Site × Fin M) :
    ‖res ((E : ℂ) + (η : ℂ) * Complex.I) a b h - res ((E : ℂ) + (η' : ℂ) * Complex.I) a b h‖ ≤
      |η - η'| * (η⁻¹ * η'⁻¹) := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have key : ∀ t : ℝ, 0 < t → Tendsto (fun k => truncRes ((E : ℂ) + (t : ℂ) * Complex.I) a b k h) atTop
      (𝓝 (res ((E : ℂ) + (t : ℂ) * Complex.I) a b h)) := by
    intro t ht
    have h0 : ((E : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simpa using ht.ne'
    rw [res_eq g hΦ h0]
    exact tendsto_truncRes g hΦ h0 a b
  exact le_of_tendsto ((key η hη).sub (key η' hη')).norm
    (Eventually.of_forall fun k => norm_truncRes_sub_le g E hη hη' a b k)

/-- The positive rationals approaching `0`. -/
def ratZero : Filter {q : ℚ // 0 < q} :=
  comap (fun q => ((q.1 : ℚ) : ℝ)) (𝓝[>] 0)

instance : ratZero.IsCountablyGenerated := by
  unfold ratZero
  infer_instance

/-- A limit along the positive rationals of an entry of the resolvent is the limit along all positive heights. -/
lemma tendsto_res_of_rat {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (E : ℝ) (a b : Site × Fin M) {l : ℂ}
    (hl : Tendsto (fun q : {q : ℚ // 0 < q} => res ((E : ℂ) + (((q.1 : ℚ) : ℝ) : ℂ) * Complex.I) a b h) ratZero (𝓝 l)) :
    Tendsto (fun η : ℝ => res ((E : ℂ) + (η : ℂ) * Complex.I) a b h) (𝓝[>] 0) (𝓝 l) := by
  set f : ℝ → ℂ := fun η => res ((E : ℂ) + (η : ℂ) * Complex.I) a b h with hf
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 hl (ε / 2) (half_pos hε)
  rw [ratZero, eventually_comap] at h1
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ0 : (0 : ℝ) < δ := hδ
  refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨δ, hδ, fun η hη => ?_⟩
  have hη0 : 0 < η := hη.1
  have hlt : η < min δ (η + ε / 4 * η ^ 2) := lt_min hη.2 (lt_add_of_pos_right _ (by positivity))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqR : (0 : ℝ) < (q : ℝ) := hη0.trans hq1
  have hq0 : 0 < q := by exact_mod_cast hqR
  have hqδ : (q : ℝ) < δ := hq2.trans_le (min_le_left _ _)
  have hfq : dist (f q) l < ε / 2 := hsub ⟨hqR, hqδ⟩ ⟨q, hq0⟩ rfl
  have hstep : dist (f η) (f q) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (norm_res_sub_le g E hη0 hqR a b).trans ?_
    have hd : |η - q| ≤ ε / 4 * η ^ 2 := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hq1)]
      have := hq2.trans_le (min_le_right _ _)
      linarith
    have hi : (q : ℝ)⁻¹ ≤ η⁻¹ := inv_anti₀ hη0 hq1.le
    refine (mul_le_mul hd (mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hη0.le)) (by positivity) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
  change dist (f η) l < ε
  exact (dist_triangle _ (f q) _).trans_lt (by linarith)

/-- The good matrices on which the entries of `G_00(E + iη)` have limits along the rational heights. -/
def boundarySet (M : ℕ) (E : ℝ) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h ∧ ∀ o o' : Fin M, ∃ l : ℂ, Tendsto (fun q : {q : ℚ // 0 < q} =>
    res ((E : ℂ) + (((q.1 : ℚ) : ℝ) : ℂ) * Complex.I) ((0 : Site), o) ((0 : Site), o') h) ratZero (𝓝 l)}

lemma measurableSet_boundarySet (E : ℝ) : MeasurableSet (boundarySet M E) := by
  have e : boundarySet M E = {h : Mat M | QD.Lib.ResolventLimit.Good h} ∩ ⋂ o : Fin M, ⋂ o' : Fin M, {h : Mat M | ∃ l : ℂ,
      Tendsto (fun q : {q : ℚ // 0 < q} =>
        res ((E : ℂ) + (((q.1 : ℚ) : ℝ) : ℂ) * Complex.I) ((0 : Site), o) ((0 : Site), o') h) ratZero (𝓝 l)} := by
    ext h
    simp only [boundarySet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine measurableSet_good.inter (MeasurableSet.iInter fun o => MeasurableSet.iInter fun o' => ?_)
  refine measurableSet_exists_tendsto fun q => measurable_res (z := (E : ℂ) + (((q.1 : ℚ) : ℝ) : ℂ) * Complex.I) ?_ _ _
  have hq : (0 : ℝ) < ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2
  simpa using hq.ne'

/-- On the good matrices the boundary block at the origin exists exactly when the rational limits do; one direction. -/
lemma mem_boundarySet {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {E : ℝ} {B : Matrix (Fin M) (Fin M) ℂ} (hB : IsBoundaryBlock Φ E 0 0 B) :
    h ∈ boundarySet M E := by
  refine ⟨g, fun o o' => ⟨B o o', ?_⟩⟩
  have h1 : Tendsto (fun η : ℝ => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) 0 0 o o') (𝓝[>] 0)
      (𝓝 (B o o')) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hB o) o'
  have h2 := h1.comp (show Tendsto (fun q : {q : ℚ // 0 < q} => ((q.1 : ℚ) : ℝ)) ratZero (𝓝[>] 0) from
    tendsto_comap)
  refine h2.congr fun q => ?_
  have hq : (0 : ℝ) < ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2
  exact (res_eq g hΦ (z := (E : ℂ) + (((q.1 : ℚ) : ℝ) : ℂ) * Complex.I) (by simpa using hq.ne') ((0 : Site), o) ((0 : Site), o')).symm

lemma exists_boundaryBlock {h : Mat M} {E : ℝ} (hh : h ∈ boundarySet M E) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) : ∃ B, IsBoundaryBlock Φ E 0 0 B := by
  obtain ⟨g, hl⟩ := hh
  choose l hl using hl
  refine ⟨Matrix.of l, ?_⟩
  refine tendsto_pi_nhds.2 fun o => tendsto_pi_nhds.2 fun o' => ?_
  refine (tendsto_res_of_rat g E _ _ (hl o o')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη0 : (0 : ℝ) < η := hη
  exact res_eq g hΦ (z := (E : ℂ) + (η : ℂ) * Complex.I) (by simpa using hη0.ne') ((0 : Site), o) ((0 : Site), o')

/-- **A realization of `(c, H)`** with the conditional law (H) on which a calculus and the boundary block at the origin exist
almost surely, provided they do for almost every conductance field. -/
lemma exists_mass_setup {μ : Measure Cond} [IsProbabilityMeasure μ] {E : ℝ}
    (hae : ∀ᵐ cf ∂μ, ∀ᵐ h ∂(hamLaw M cf), h ∈ boundarySet M E) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (c : Ω → Cond) (H : Ω → Mat M)
      (Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (Bf : Ω → Matrix (Fin M) (Fin M) ℂ),
      P.map c = μ ∧ IsConditionalHamiltonian M P c H ∧ (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (H ω)).closure (Φ ω)) ∧
        ∀ᵐ ω ∂P, IsBoundaryBlock (Φ ω) E 0 0 (Bf ω) := by
  classical
  set γ : Measure (LatticeDirection M → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1 with hγ
  set P : Measure (Cond × (LatticeDirection M → ℝ)) := μ.prod γ with hP
  set H : Cond × (LatticeDirection M → ℝ) → Mat M := fun p => QD.Lib.LatticeNoise.noiseMatrix p.1 p.2 with hH
  have hHm : Measurable H := QD.Lib.LatticeNoise.measurable_noiseMatrix
  have hPc : P.map Prod.fst = μ := by rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hcond : IsConditionalHamiltonian M P Prod.fst H := by
    refine ⟨measurable_fst, hHm, fun A B hA hB => ?_⟩
    rw [hPc, hP, Measure.prod_apply ((measurable_fst hA).inter (hHm hB)), ← lintegral_indicator hA]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ A
    · rw [Set.indicator_of_mem hc, QD.Lib.LatticeNoise.hamLaw_eq_map_noise,
        Measure.map_apply (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c) hB]
      congr 1
      ext w
      exact and_iff_right hc
    · rw [Set.indicator_of_notMem hc]
      have e : Prod.mk c ⁻¹' (Prod.fst ⁻¹' A ∩ H ⁻¹' B) = (∅ : Set (LatticeDirection M → ℝ)) :=
        Set.eq_empty_of_forall_notMem fun w hw => hc hw.1
      rw [e, measure_empty]
  have hmem : ∀ᵐ ω ∂P, H ω ∈ boundarySet M E :=
    ae_mem_of_mixture hcond (measurableSet_boundarySet E) (by rwa [hPc])
  set Φ : Cond × (LatticeDirection M → ℝ) → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun ω =>
    if h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H ω)).closure Φ then h.choose else 0 with hΦ
  set Bf : Cond × (LatticeDirection M → ℝ) → Matrix (Fin M) (Fin M) ℂ := fun ω =>
    if h : ∃ B, IsBoundaryBlock (Φ ω) E 0 0 B then h.choose else 0 with hBf
  have hcalc : ∀ ω, H ω ∈ boundarySet M E → IsBorelCalculus (hamOp (H ω)).closure (Φ ω) := by
    intro ω hω
    have h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H ω)).closure Φ := hω.1.exists_calculus
    rw [hΦ]
    simp only [dite_eq_left h]
    exact h.choose_spec
  refine ⟨_, inferInstance, P, inferInstance, Prod.fst, H, Φ, Bf, hPc, hcond, hmem.mono hcalc, hmem.mono fun ω hω => ?_⟩
  have h : ∃ B, IsBoundaryBlock (Φ ω) E 0 0 B := exists_boundaryBlock hω (hcalc ω hω)
  rw [hBf]
  simp only [dite_eq_left h]
  exact h.choose_spec

end QD.PLimit
