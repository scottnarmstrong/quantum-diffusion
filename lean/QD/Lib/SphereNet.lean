module

public import QD.Defs.M2.Localization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Library: small nets of the complex unit sphere, and testing a form on a net

 The originals stay until the
final clean-up.
-/

@[expose] public section

open MeasureTheory Measure Metric Module

namespace QD.Lib.SphereNet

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

/-- Testing a sesquilinear form on a net of the unit sphere. -/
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

end QD.Lib.SphereNet
