module

public import QD.Defs.M12.Packets
public import QD.Lib.DecayingSolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Proposition 17.2: the wave packets as tests

§17.3: the packets `f_{ξ,R}` and their conjugates are admissible tests for large `J`, their
samples have `ℓ²` norm `O(r^{3/2})`, and the prediction `ρ ∫ conj(f_{ξ,R}) u` of the first line of (17.4) is the average
`Φ_{R,v}(ρ, a)_ξ` of (17.20).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix FourierTransform ContDiff RealInnerProductSpace ComplexConjugate

namespace QD.PLimit

open QD.Lib.DecayingSolution

lemma quadForm_smul (a : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    quadForm a (t • w) = t ^ 2 * quadForm a w := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

variable {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}

lemma contDiff_wavePacket (hf : ContDiff ℝ ∞ f₀) (ξ : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ContDiff ℝ ∞ (wavePacket f₀ ξ R) := by
  unfold wavePacket
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => R ^ (-(3 / 2 : ℝ)) * f₀ (R⁻¹ • x) :=
    contDiff_const.mul (hf.comp (contDiff_const_smul _))
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ((inner ℝ ξ x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
  exact (Complex.ofRealCLM.contDiff.comp h1).mul (Complex.contDiff_exp.comp (contDiff_const.mul h2))

lemma wavePacket_eq_zero (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) (ξ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) : wavePacket f₀ ξ R x = 0 := by
  have h : f₀ (R⁻¹ • x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hs h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR, mul_one] at this
    exact absurd this (not_le.2 hx)
  simp only [wavePacket, h, mul_zero, Complex.ofReal_zero, zero_mul]

lemma hasCompactSupport_wavePacket (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) (ξ : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) : HasCompactSupport (wavePacket f₀ ξ R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) fun x hx => ?_
  refine wavePacket_eq_zero hs ξ hR ?_
  rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx

/-- A smooth compactly supported function is a test within `K` for all large `K`. -/
lemma eventually_isTestFunctionWithin {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ∀ᶠ K : ℝ in atTop, IsTestFunctionWithin K f := by
  have h1 : ∀ᶠ K : ℝ in atTop, tsupport f ⊆ Metric.closedBall 0 K := by
    obtain ⟨K₀, hK₀⟩ := hs.isCompact.isBounded.subset_closedBall 0
    filter_upwards [eventually_ge_atTop K₀] with K hK
    exact hK₀.trans (Metric.closedBall_subset_closedBall hK)
  have h2 : ∀ᶠ K : ℝ in atTop, ∀ k : Fin 13, ∀ x, ‖iteratedFDeriv ℝ (k : ℕ) f x‖ ≤ K := by
    refine eventually_all.2 fun k => ?_
    have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top (a := ((k : ℕ) : ℕ∞))
    obtain ⟨C, hC⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) (k : ℕ)).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv hk)
    filter_upwards [eventually_ge_atTop C] with K hK x
    exact (hC x).trans hK
  filter_upwards [h1, h2] with K hK1 hK2
  exact ⟨hf, hK1, fun k hk x => hK2 ⟨k, Nat.lt_succ_of_le hk⟩ x⟩

/-- The seven packets and their conjugates are tests within `K` for all large `K`. -/
lemma eventually_tests (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ K : ℝ in atTop, ∀ k : Fin 7, IsTestFunctionWithin K (wavePacket f₀ (packetFrequency k) R) ∧
      IsTestFunctionWithin K (fun x => star (wavePacket f₀ (packetFrequency k) R x)) := by
  refine eventually_all.2 fun k => ?_
  have h1 := contDiff_wavePacket hf (packetFrequency k) R
  have h2 := hasCompactSupport_wavePacket hs (packetFrequency k) hR
  refine (eventually_isTestFunctionWithin h1 h2).and (eventually_isTestFunctionWithin ?_ ?_)
  · exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp h1
  · exact h2.comp_left (g := star) (star_zero ℂ)

/-- The samples of a packet at scale `r` have `ℓ²` norm at most `C r^{3/2}`, on every finite set of sites. -/
lemma exists_sample_bound (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hc : HasCompactSupport f₀ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    (isClosed_tsupport f₀) hs
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B ^ 2 * (3 * R) ^ 3, by positivity, fun ξ r hr Λ => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  set N : ℤ := ⌊r * R⌋ with hN
  set S : Finset Site := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N with hS
  have hrR : 1 ≤ r * R := one_le_mul_of_one_le_of_one_le hr hR
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (zero_le_one.trans hrR)
  have hpt : ∀ x : Site, ‖sampleScaled r (wavePacket f₀ ξ R) x‖ ^ 2 ≤ if x ∈ S then B ^ 2 else 0 := by
    intro x
    split_ifs with hx
    · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h1 : R ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
      have h2 : 0 ≤ R ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hR0.le _
      simp only [sampleScaled, wavePacket, norm_mul, Complex.norm_real, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg h2]
      exact (mul_le_mul h1 (hB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    · have hfar : R < ‖r⁻¹ • Site.toE x‖ := by
        by_contra h
        rw [not_lt, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0] at h
        refine hx (Fintype.mem_piFinset.2 fun i => ?_)
        have hi : |((x i : ℤ) : ℝ)| ≤ r * R := by
          have := PiLp.norm_apply_le (Site.toE x) i
          rw [Real.norm_eq_abs] at this
          exact this.trans h
        obtain ⟨h1, h2⟩ := abs_le.1 hi
        refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h2⟩
        have h3 : -x i ≤ N := Int.le_floor.2 (by push_cast; linarith)
        omega
      rw [sampleScaled, wavePacket_eq_zero hs ξ hR0 hfar, norm_zero, zero_pow two_ne_zero]
  have hcard : (S.card : ℝ) ≤ (3 * (r * R)) ^ 3 := by
    have e : S.card = (2 * N + 1).toNat ^ 3 := by
      rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 2
      omega
    have h1 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      have : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h2 : (N : ℝ) ≤ r * R := Int.floor_le _
    have h3 : (0 : ℝ) ≤ N := by exact_mod_cast hN0
    rw [e, Nat.cast_pow, h1]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2
      = ∑ x ∈ Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x‖ ^ 2 :=
        Finset.sum_coe_sort Λ fun x => ‖sampleScaled r (wavePacket f₀ ξ R) x‖ ^ 2
    _ ≤ ∑ x ∈ Λ, if x ∈ S then B ^ 2 else 0 := Finset.sum_le_sum fun x _ => hpt x
    _ = (Λ.filter fun x => x ∈ S).card * B ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * B ^ 2 := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)) (sq_nonneg B)
        exact (Finset.mem_filter.1 hx).2
    _ ≤ (3 * (r * R)) ^ 3 * B ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B)
    _ = B ^ 2 * (3 * R) ^ 3 * r ^ 3 := by ring

lemma fourierR3_wavePacket (ξ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 3)) :
    fourierR3 (wavePacket f₀ ξ R) k =
      ((R ^ (-(3 / 2 : ℝ)) * R ^ 3 : ℝ) : ℂ) * fourierR3 (fun x => (f₀ x : ℂ)) (R • (k - ξ)) := by
  set H : EuclideanSpace ℝ (Fin 3) → ℂ := fun y =>
    Complex.exp (-(Complex.I * ((⟪R • (k - ξ), y⟫ : ℝ) : ℂ))) * (f₀ y : ℂ) with hH
  have e : ∀ x, Complex.exp (-(Complex.I * ((⟪k, x⟫ : ℝ) : ℂ))) * wavePacket f₀ ξ R x =
      ((R ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * H (R⁻¹ • x) := by
    intro x
    have h : ⟪R • (k - ξ), R⁻¹ • x⟫ = ⟪k, x⟫ - ⟪ξ, x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    have h2 : Complex.exp (-(Complex.I * ((⟪k, x⟫ - ⟪ξ, x⟫ : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((⟪k, x⟫ : ℝ) : ℂ))) * Complex.exp (Complex.I * ((⟪ξ, x⟫ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hH, wavePacket, h, h2, Complex.ofReal_mul]
    ring
  have h3 := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin 3))) H R
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR 3), Complex.real_smul] at h3
  rw [fourierR3, fourierR3]
  simp only [e]
  rw [integral_const_mul, h3, Complex.ofReal_mul, mul_assoc]

/-- The average (17.20) as the pairing on the Fourier side. -/
lemma integral_eq_packetAverage {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ v : ℝ} (ξ : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) :
    ρ * ∫ w, ρ / (4 * Real.pi ^ 2 * quadForm a w + ρ / v) * ‖𝓕 (wavePacket f₀ ξ R) w‖ ^ 2 =
      packetAverage v f₀ R ρ a ξ := by
  set H : EuclideanSpace ℝ (Fin 3) → ℝ := fun w =>
    ρ / (4 * Real.pi ^ 2 * quadForm a w + ρ / v) * ‖𝓕 (wavePacket f₀ ξ R) w‖ ^ 2 with hH
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun k => H ((2 * Real.pi)⁻¹ • k) with hG
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h1 : ∫ w, H w = ((2 * Real.pi) ^ 3)⁻¹ * ∫ k, G k := by
    have h := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin 3))) H (2 * Real.pi)
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos h2π 3), smul_eq_mul] at h
    rw [hG, h, inv_mul_cancel_left₀ (pow_pos h2π 3).ne']
  have hs : (R ^ (-(3 / 2 : ℝ)) * R ^ 3) ^ 2 = R ^ 3 := by
    have e : (R ^ (-(3 / 2 : ℝ))) ^ 2 = (R ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le]
      norm_num
    rw [mul_pow, e, sq (R ^ 3), inv_mul_cancel_left₀ (pow_pos hR 3).ne']
  have h2 : ∀ ξ', G (ξ + R⁻¹ • ξ') =
      R ^ 3 * (ρ / (quadForm a (ξ + R⁻¹ • ξ') + ρ / v) * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2) := by
    intro ξ'
    have e1 : R • (ξ + R⁻¹ • ξ' - ξ) = ξ' := by
      rw [add_sub_cancel_left, smul_inv_smul₀ hR.ne']
    have e2 : 4 * Real.pi ^ 2 * quadForm a ((2 * Real.pi)⁻¹ • (ξ + R⁻¹ • ξ')) = quadForm a (ξ + R⁻¹ • ξ') := by
      rw [quadForm_smul]
      field_simp
      ring
    simp only [hG, hH, e2]
    rw [← fourierR3_eq, fourierR3_wavePacket ξ hR, e1, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hs]
    ring
  have h3 : ∫ k, G k = ∫ ξ', ρ / (quadForm a (ξ + R⁻¹ • ξ') + ρ / v) * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2 := by
    have h := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun y => G (ξ + y)) R
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR 3), smul_eq_mul, integral_add_left_eq_self G ξ] at h
    simp only [h2] at h
    rw [integral_const_mul] at h
    exact (mul_left_cancel₀ (pow_pos hR 3).ne' h).symm
  change ρ * ∫ w, H w = _
  rw [h1, h3, packetAverage, zpow_neg, ← mul_assoc ρ, mul_comm ρ, mul_assoc, ← integral_const_mul ρ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ' => ?_)
  simp only [responseSymbol, quadForm]
  ring

/-- **The pairing** `∫ conj(f) u` on the Fourier side, for the decaying solution `u` of `(-div a∇ + c) u = ρ f` given by
its Fourier multiplier. -/
lemma integral_star_mul_solution {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {c ρ : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    ∫ x, star (f x) * 𝓕 (symb a c ρ f) (-x) =
      ∫ w, ((ρ / (4 * Real.pi ^ 2 * quadForm a w + c) * ‖𝓕 f w‖ ^ 2 : ℝ) : ℂ) := by
  set g := symb a c ρ f with hg
  have hgm : Moments g := moments_symb ha (c := (c : ℂ)) hc ρ (hfs.toSchwartzMap hf)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfs
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      star (f p.1) * (Real.fourierChar (-⟪p.2, -p.1⟫) • g p.2)) (volume.prod volume) := by
    refine (hfi.norm.mul_prod hgm.integrable.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine ((continuous_star.comp (hf.continuous.comp continuous_fst)).mul ?_).aestronglyMeasurable
      refine Continuous.smul ?_ (hgm.1.comp continuous_snd)
      have hk : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => -⟪p.2, -p.1⟫ := by
        fun_prop
      exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp hk)
    rw [norm_mul, norm_star, Circle.norm_smul]
  calc ∫ x, star (f x) * 𝓕 g (-x)
      = ∫ x, ∫ w, star (f x) * (Real.fourierChar (-⟪w, -x⟫) • g w) :=
        integral_congr_ae (Eventually.of_forall fun x => by
          simp only [Real.fourier_eq g, integral_const_mul])
    _ = ∫ w, ∫ x, star (f x) * (Real.fourierChar (-⟪w, -x⟫) • g w) := integral_integral_swap hprod
    _ = _ := integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h1 : ∫ x, star (f x) * (Real.fourierChar (-⟪w, -x⟫) : ℂ) = conj (𝓕 f w) := by
    rw [Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (f x) * (Real.fourierChar (-⟪w, -x⟫) : ℂ) = conj (Real.fourierChar (-⟪x, w⟫) • f x)
    rw [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
      inner_neg_right, neg_neg, real_inner_comm, mul_comm]
  have e : (fun x => star (f x) * (Real.fourierChar (-⟪w, -x⟫) • g w)) =
      fun x => star (f x) * (Real.fourierChar (-⟪w, -x⟫) : ℂ) * g w := by
    funext x
    rw [Circle.smul_def, smul_eq_mul, mul_assoc]
  change ∫ x, star (f x) * (Real.fourierChar (-⟪w, -x⟫) • g w) = _
  rw [e, integral_mul_const, h1, hg, symb, mul_left_comm, Complex.conj_mul']
  push_cast
  ring

/-- **The prediction of a packet**: a decaying solution `ū` for the test `f_{ξ,R}` with `ρ ∫ conj(f_{ξ,R}) ū = Φ_{R,v}(ρ, a)_ξ`. -/
lemma exists_prediction (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {R : ℝ} (hR : 0 < R)
    {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∃ u, IsDecayingSolution a ρ ((v : ℂ)⁻¹) (wavePacket f₀ ξ R) u ∧
      (ρ : ℂ) * ∫ x, star (wavePacket f₀ ξ R x) * u x = (packetAverage v f₀ R ρ a ξ : ℂ) := by
  have e : (v : ℂ)⁻¹ * (ρ : ℂ) = ((ρ / v : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, div_eq_inv_mul]
  have hc : 0 < ((v : ℂ)⁻¹ * (ρ : ℂ)).re := by
    rw [e, Complex.ofReal_re]
    exact div_pos hρ hv
  have hf' := contDiff_wavePacket hf ξ R
  have hs' := hasCompactSupport_wavePacket hs ξ hR
  refine ⟨_, isDecayingSolution_fourier ha hc hf' hs', ?_⟩
  rw [e, integral_star_mul_solution ha (div_pos hρ hv) hf' hs', integral_complex_ofReal, ← Complex.ofReal_mul,
    integral_eq_packetAverage ξ hR]

end QD.PLimit
