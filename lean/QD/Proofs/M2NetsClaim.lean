module

public import QD.Statements.M2.M2NetsClaim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Proof of the claim `M2NetsClaim`: `ε`-nets of the complex unit sphere

A maximal separated subset of the sphere is a net, and comparing volumes of balls bounds its cardinality.
The volume comparison follows `Besicovitch.card_le_of_separated` of Mathlib
(`Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace`, Sébastien Gouëzel), with general radii.
The remaining clauses are the usual successive approximation inequalities.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory Measure Metric Module

namespace QD.M2NetsClaim

/-- An `ε`-separated finite subset of the unit sphere has at most `(1 + 2/ε)^d` points. -/
lemma card_le_of_separated_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε)
    (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ = 1)
    (h : (s : Set E).Pairwise fun c d => ε < ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E := by
  let μ : Measure E := Measure.addHaar
  have hδ : (0 : ℝ) < ε / 2 := by positivity
  have hρ : (0 : ℝ) < 1 + ε / 2 := by positivity
  set A := ⋃ c ∈ s, ball c (ε / 2) with hA
  have D : Set.Pairwise (s : Set E) (Function.onFun Disjoint fun c => ball c (ε / 2)) := by
    intro c hc d hd hcd
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [h hc hd hcd]
  have A_subset : A ⊆ ball (0 : E) (1 + ε / 2) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    refine ball_subset_ball' ?_
    rw [dist_zero_right, hs x hx, add_comm]
  have I : (s.card : ENNReal) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc
      (s.card : ENNReal) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) (1 + ε / 2)) := measure_mono A_subset
      _ = ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ hρ]
  have J : (s.card : ENNReal) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * (ε / 2) ^ finrank ℝ E ≤ (1 + ε / 2) ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) J
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using this
  have e : 1 + 2 / ε = (1 + ε / 2) / (ε / 2) := by
    field_simp
    ring
  rw [e, div_pow, le_div_iff₀ (pow_pos hδ _)]
  exact K

/-- Existence of a small net: take a separated set of maximal cardinality. -/
lemma exists_net (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin M)), IsSphereNet M ε N ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * M) := by
  classical
  have hd : finrank ℝ (EuclideanSpace ℂ (Fin M)) = 2 * M := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let good : Finset (EuclideanSpace ℂ (Fin M)) → Prop := fun s =>
    (∀ c ∈ s, ‖c‖ = 1) ∧ (s : Set (EuclideanSpace ℂ (Fin M))).Pairwise fun c d => ε < ‖c - d‖
  have bound : ∀ s, good s → (s.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * M) := fun s hs =>
    hd ▸ card_le_of_separated_sphere hε s hs.1 hs.2
  let K : Set ℕ := {k | ∃ s, good s ∧ s.card = k}
  have hK : K.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hb : BddAbove K := by
    refine ⟨⌊(1 + 2 / ε) ^ (2 * M)⌋₊, ?_⟩
    rintro k ⟨s, hs, rfl⟩
    exact Nat.le_floor (bound s hs)
  obtain ⟨N, hN, hcard⟩ := Nat.sSup_mem hK hb
  refine ⟨N, ⟨hN.1, fun u hu => ?_⟩, bound N hN⟩
  by_contra hcon
  push Not at hcon
  have huN : u ∉ N := fun h => by
    have := hcon u h
    rw [sub_self, norm_zero] at this
    exact lt_asymm hε this
  have hgood : good (insert u N) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hc with rfl | hc
      exacts [hu, hN.1 c hc]
    · rw [Finset.coe_insert]
      refine hN.2.insert fun w hw _ => ⟨hcon w hw, ?_⟩
      rw [norm_sub_rev]
      exact hcon w hw
  have := le_csSup hb (show (insert u N).card ∈ K from ⟨_, hgood, rfl⟩)
  rw [Finset.card_insert_of_notMem huN, ← hcard] at this
  omega

/-- A seminorm on `ℂ^M` is bounded on the unit sphere. -/
lemma bddAbove_seminorm_sphere {M : ℕ} (p : Seminorm ℂ (EuclideanSpace ℂ (Fin M))) :
    BddAbove (Set.range fun v : {v : EuclideanSpace ℂ (Fin M) // ‖v‖ = 1} => p v) := by
  let b := EuclideanSpace.basisFun (Fin M) ℂ
  refine ⟨∑ i, p (b i), ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  calc p v = p (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, p (b.repr v i • b i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ ≤ ∑ i, p (b i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul_eq_mul]
      refine mul_le_of_le_one_left (apply_nonneg p _) ?_
      rw [b.repr_apply_apply]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, hv, one_mul])

/-- Clause (b): the supremum of a seminorm is controlled by its values on a net. -/
lemma seminorm_le_net {M : ℕ} {ε : ℝ} (hε1 : ε < 1) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hN : IsSphereNet M ε N) (p : Seminorm ℂ (EuclideanSpace ℂ (Fin M)))
    (u : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) :
    p u ≤ (1 - ε)⁻¹ * ⨆ w : N, p w := by
  set S := ⨆ w : N, p w with hS
  set T := ⨆ v : {v : EuclideanSpace ℂ (Fin M) // ‖v‖ = 1}, p v with hT
  have hT0 : 0 ≤ T := Real.iSup_nonneg fun _ => apply_nonneg p _
  have le_T : ∀ v : EuclideanSpace ℂ (Fin M), ‖v‖ = 1 → p v ≤ T := fun v hv =>
    le_ciSup (bddAbove_seminorm_sphere p) ⟨v, hv⟩
  have hom : ∀ v, p v ≤ T * ‖v‖ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have := le_T (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
    rw [map_smul_eq_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hv'] at this
    rwa [mul_comm]
  have : Nonempty {v : EuclideanSpace ℂ (Fin M) // ‖v‖ = 1} := ⟨⟨u, hu⟩⟩
  have key : T ≤ S + T * ε := by
    refine ciSup_le fun ⟨v, hv⟩ => ?_
    obtain ⟨w, hw, hd⟩ := hN.2 v hv
    have hwS : p w ≤ S :=
      le_ciSup (f := fun w : N => p w) (Set.finite_range _).bddAbove ⟨w, hw⟩
    calc p v = p (w + (v - w)) := by rw [add_sub_cancel]
      _ ≤ p w + p (v - w) := map_add_le_add p _ _
      _ ≤ S + T * ε := add_le_add hwS ((hom _).trans (mul_le_mul_of_nonneg_left hd hT0))
  refine (le_T u hu).trans ?_
  rw [le_inv_mul_iff₀ (by linarith)]
  linarith

/-- Clause (c): testing a sesquilinear form on the net. -/
lemma form_le_net {M : ℕ} {ε : ℝ} (hε2 : ε < 1 / 2) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hN : IsSphereNet M ε N) (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (u u' : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    ‖inner ℂ u (L u')‖ ≤ (1 - 2 * ε)⁻¹ * ⨆ w : N, ⨆ w' : N, ‖inner ℂ w.1 (L w'.1)‖ := by
  set S := ⨆ w : N, ⨆ w' : N, ‖inner ℂ w.1 (L w'.1)‖ with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have le_S : ∀ w ∈ N, ∀ w' ∈ N, ‖inner ℂ w (L w')‖ ≤ S := fun w hw w' hw' =>
    (le_ciSup (f := fun x' : N => ‖inner ℂ w (L x'.1)‖) (Set.finite_range _).bddAbove
        ⟨w', hw'⟩).trans
      (le_ciSup (f := fun x : N => ⨆ x' : N, ‖inner ℂ x.1 (L x'.1)‖)
        (Set.finite_range _).bddAbove ⟨w, hw⟩)
  have hε0 : 0 ≤ ε := by
    obtain ⟨w, _, hd⟩ := hN.2 u hu
    exact (norm_nonneg _).trans hd
  have form : ∀ v v', ‖inner ℂ v (L v')‖ ≤ ‖L‖ * ‖v‖ * ‖v'‖ := fun v v' =>
    calc ‖inner ℂ v (L v')‖ ≤ ‖v‖ * ‖L v'‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖L‖ * ‖v'‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
      _ = ‖L‖ * ‖v‖ * ‖v'‖ := by ring
  have unit : ∀ v v' : EuclideanSpace ℂ (Fin M), ‖v‖ = 1 → ‖v'‖ = 1 →
      ‖inner ℂ v (L v')‖ ≤ S + 2 * ε * ‖L‖ := by
    intro v v' hv hv'
    obtain ⟨w, hw, hd⟩ := hN.2 v hv
    obtain ⟨w', hw', hd'⟩ := hN.2 v' hv'
    have split : inner ℂ v (L v') =
        inner ℂ w (L w') + inner ℂ (v - w) (L v') + inner ℂ w (L (v' - w')) := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have h1 : ‖inner ℂ (v - w) (L v')‖ ≤ ‖L‖ * ε := by
      refine (form _ _).trans ?_
      rw [hv', mul_one]
      exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    have h2 : ‖inner ℂ w (L (v' - w'))‖ ≤ ‖L‖ * ε := by
      refine (form _ _).trans ?_
      rw [hN.1 w hw, mul_one]
      exact mul_le_mul_of_nonneg_left hd' (norm_nonneg _)
    rw [split]
    refine (norm_add₃_le).trans ?_
    linarith [le_S w hw w' hw']
  have hC : 0 ≤ S + 2 * ε * ‖L‖ :=
    add_nonneg hS0 (mul_nonneg (mul_nonneg zero_le_two hε0) (norm_nonneg _))
  have op : ‖L‖ ≤ S + 2 * ε * ‖L‖ := by
    refine L.opNorm_le_of_unit_norm hC fun v' hv' => ?_
    rcases eq_or_ne (L v') 0 with h0 | h0
    · rwa [h0, norm_zero]
    have hpos : 0 < ‖L v'‖ := norm_pos_iff.2 h0
    have := unit (((‖L v'‖⁻¹ : ℝ) : ℂ) • L v') v' (by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']) hv'
    rwa [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq,
      inv_mul_cancel_left₀ hpos.ne'] at this
  have hfin : ‖L‖ ≤ (1 - 2 * ε)⁻¹ * S := by
    rw [le_inv_mul_iff₀ (by linarith)]
    linarith
  refine (form u u').trans ?_
  rwa [hu, hu', mul_one, mul_one]

/-- The claim `M2NetsClaim`. -/
theorem proof : QD.M2NetsClaim.Stmt := by
  intro M ε hε hε1
  refine ⟨exists_net M hε, fun N hN => ⟨fun p u hu => seminorm_le_net hε1 hN p u hu, ?_, ?_, ?_⟩⟩
  · intro hε2 Z u u' hu hu'
    have e : ∀ x y : EuclideanSpace ℂ (Fin M),
        star (x : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (y : Fin M → ℂ))
          = inner ℂ x ((Matrix.toEuclideanLin Z).toContinuousLinearMap y) := by
      intro x y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    simp only [e]
    exact form_le_net hε2 hN _ u u' hu hu'
  · intro A R hR p u hu
    have h1 : R * (Rᴴ * A) = 1 := mul_eq_one_comm.1 hR
    set v : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 ((Rᴴ * A) *ᵥ (u : Fin M → ℂ)) with hv
    have hRv : R *ᵥ (v : Fin M → ℂ) = (u : Fin M → ℂ) := by
      rw [hv, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hsq : star (v : Fin M → ℂ) ⬝ᵥ (v : Fin M → ℂ)
        = star (star (u : Fin M → ℂ) ⬝ᵥ (A *ᵥ (u : Fin M → ℂ))) := by
      conv_lhs => arg 1; rw [hv]
      rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec (u : Fin M → ℂ), h1, Matrix.one_mulVec,
        Matrix.star_dotProduct]
    have hv1 : ‖v‖ = 1 := by
      have h2 : ‖v‖ ^ 2 = 1 := by
        rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hsq]
        exact (Complex.conj_re _).trans hu
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    have := seminorm_le_net hε1 hN (p.comp (Matrix.toEuclideanLin R)) v hv1
    have e : ∀ x : EuclideanSpace ℂ (Fin M),
        (p.comp (Matrix.toEuclideanLin R)) x = p (WithLp.toLp 2 (R *ᵥ (x : Fin M → ℂ))) :=
      fun _ => rfl
    simp only [e] at this
    rwa [hRv] at this
  · intro κ _ F _ _ L
    constructor
    · have : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
      refine ⟨(normSeminorm ℂ (PiLp 4 F)).comp
        ((WithLp.linearEquiv 4 ℂ (∀ i, F i)).symm.toLinearMap ∘ₗ LinearMap.pi L), fun u => ?_⟩
      have h4 : (4 : ENNReal).toReal = 4 := by simp
      rw [Seminorm.comp_apply, coe_normSeminorm, PiLp.norm_eq_sum (by rw [h4]; norm_num), h4]
      simp only [← Real.rpow_natCast, Nat.cast_ofNat]
      rfl
    · refine ⟨(normSeminorm ℂ (PiLp 2 F)).comp
        ((WithLp.linearEquiv 2 ℂ (∀ i, F i)).symm.toLinearMap ∘ₗ LinearMap.pi L), fun u => ?_⟩
      rw [Seminorm.comp_apply, coe_normSeminorm, PiLp.norm_eq_of_L2]
      rfl

end QD.M2NetsClaim
