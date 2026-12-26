module

public import QD.Proofs.Increments.Setup
public import QD.Defs.M3.Data
public import QD.Proofs.Increments.Prob
public import QD.Statements.M2.M2Ito
public import QD.Lib.ResolventDrift
public import QD.Lib.CoeffContinuity

/-!
# Step 4 of the proof of proposition 7.1: the sizes, the continuity of the drifts and the block changes
(proof of Proposition 7.1)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.Increments

open QD.Lib.TransformLine QD.Lib.ContinuationInverses QD.Lib.CoeffContinuity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Sizes and probabilities -/

lemma size_bnd {C K R υ w : ℝ} (hC : 2 * (K + 1) ≤ C) (hR : 1 ≤ R) (hK : 0 < K) (hυ : 0 ≤ υ) :
    2 * √(w * (K * R ^ 2000 * υ)) + 2 * (K * R ^ 2000 * υ) ≤ M3.incrementBound C R w υ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hP : 1 ≤ R ^ 2000 := one_le_pow₀ hR
  have h1 : √(w * (K * R ^ 2000 * υ)) ≤ (K + 1) * R ^ 2000 * √(w * υ) := by
    have e : w * (K * R ^ 2000 * υ) = (K * R ^ 2000) * (w * υ) := by ring
    rw [e, Real.sqrt_mul (mul_nonneg hK.le (pow_nonneg hR0 _))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h2 : K * R ^ 2000 ≤ (K + 1) * R ^ 2000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR0 _)
    have h3 : 1 ≤ (K + 1) * R ^ 2000 := one_le_mul_of_one_le_of_one_le (by linarith) hP
    rw [sq]
    exact h2.trans (le_mul_of_one_le_left (zero_le_one.trans h3) h3)
  have h4 : K * R ^ 2000 * υ ≤ (K + 1) * R ^ 2000 * υ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR0 _)) hυ
  have h5 : 0 ≤ R ^ 2000 * (√(w * υ) + υ) := mul_nonneg (pow_nonneg hR0 _) (add_nonneg (Real.sqrt_nonneg _) hυ)
  have h6 := mul_le_mul_of_nonneg_right hC h5
  unfold M3.incrementBound
  linear_combination 2 * h1 + 2 * h4 + h6

lemma block_bnd {C CD CT R υ w : ℝ} {M : ℕ} (hC : 16 * (CD + CT + 1) ≤ C) (hCD : 0 < CD) (hCT : 0 < CT) (hR : 1 ≤ R)
    (hυ : 0 ≤ υ) :
    4 * √(w * (4 * CT * υ ^ 2 / M)) + 4 * (4 * CD * R ^ 200 * υ) ≤ C * R ^ 200 * υ * (1 + √(w / M)) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hP : 1 ≤ R ^ 200 := one_le_pow₀ hR
  have h1 : √(w * (4 * CT * υ ^ 2 / M)) ≤ 2 * (CT + 1) * υ * √(w / M) := by
    have e : w * (4 * CT * υ ^ 2 / M) = (CT * (2 * υ) ^ 2) * (w / M) := by ring
    rw [e, Real.sqrt_mul (mul_nonneg hCT.le (sq_nonneg _)), Real.sqrt_mul hCT.le,
      Real.sqrt_sq (mul_nonneg zero_le_two hυ)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h2 : √CT ≤ CT + 1 := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
    refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg zero_le_two hυ)).trans (le_of_eq ?_)
    ring
  set q := √(w / M) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set p := R ^ 200 with hp
  have hp0 : 0 ≤ p := zero_le_one.trans hP
  have h3 : 2 * (CT + 1) * υ * q ≤ 2 * (CT + 1) * υ * q * p :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hυ) hq0) hP
  have h9 : 0 ≤ p * υ := mul_nonneg hp0 hυ
  have h10 : 0 ≤ p * υ * q := mul_nonneg h9 hq0
  have h4 : 0 ≤ p * υ * (1 + q) := mul_nonneg h9 (by linarith)
  have h5 := mul_le_mul_of_nonneg_right hC h4
  have h6 : 0 ≤ CD * (p * υ * q) := mul_nonneg hCD.le h10
  have h7 : 0 ≤ CT * (p * υ) := mul_nonneg hCT.le h9
  have h8 : 0 ≤ CT * (p * υ * q) := mul_nonneg hCT.le h10
  linear_combination 4 * h1 + 4 * h3 + h5 + 16 * h6 + 16 * h7 + 8 * h8 + 16 * h9 + 8 * h10

lemma group_prob {C w : ℝ} {n m : ℕ} (hC : 2 ≤ C) (hm : m = n ^ 3) :
    ENNReal.ofReal ((m + m : ℝ) * Real.exp (-(w / 2))) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(1 / 2 * w))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have e : -(1 / 2 * w) = -(w / 2) := by ring
  rw [e, hm, Nat.cast_pow]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
  linear_combination this

lemma block_prob {C w : ℝ} (hC : 40 ≤ C) (M : ℕ) :
    ENNReal.ofReal ((9 : ℝ) ^ (4 * M) * (2 * Real.exp (-(w / 2)))) ≤
      ENNReal.ofReal (C * Real.exp (C * M - 1 / 2 * w)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : (9 : ℝ) ≤ Real.exp 8 := by
    have := Real.add_one_le_exp (8 : ℝ)
    linarith
  have h1 : (9 : ℝ) ^ (4 * M) ≤ Real.exp (C * M) := by
    refine (pow_le_pow_left₀ (by norm_num) h9 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    push_cast
    linear_combination this + 8 * hM
  have e : Real.exp (C * M - 1 / 2 * w) = Real.exp (C * M) * Real.exp (-(w / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have h2 : (2 : ℝ) ≤ C := le_trans (by norm_num) hC
  have h3 := mul_le_mul h1 (le_refl (2 * Real.exp (-(w / 2)))) (by positivity) (Real.exp_pos _).le
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos (C * M)).le (Real.exp_pos (-(w / 2))).le)
  linear_combination h4

/-! ### The path -/

/-- The input stays Hermitian along a Brownian interval. -/
lemma isHermitian_of_repr {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} (h₀ : H₀.IsHermitian)
    (w : CubeDirection Λ M → ℝ) (h : H = H₀ + ∑ ι, (w ι : ℂ) • direction S ι) : H.IsHermitian := by
  rw [h]
  refine h₀.add ?_
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
    fun ι _ => ?_
  refine Matrix.IsHermitian.smul (Lib.Direction.isHermitian_direction S ι) ?_
  exact Complex.conj_ofReal _

/-- The drifts of the three processes are continuous along a continuous path. -/
lemma drift_continuity (S : Matrix Λ Λ ℝ) (Q : Matrix Λ Λ ℂ) (Δ vStar : ℂ) (s' h₀ : ℝ) (𝒮 : Finset (Root Λ))
    {u : Set ℝ≥0} {G₁ G₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG₁ : ContinuousOn G₁ u)
    (hG₂ : ContinuousOn G₂ u)
    (h₁ : ∀ t ∈ u, IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (G₁ t) (G₁ t) * cplx S)))
    (h₂ : ∀ t ∈ u, IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (G₂ t) (G₂ t) * cplx S)))
    (hl : ∀ t ∈ u, IsUnit (1 - ((s' - (t : ℝ) : ℝ) : ℂ) • (twoRes (G₁ t) (G₂ t) * cplx S)))
    (hr : ∀ t ∈ u, IsUnit (1 - ((s' - (t : ℝ) : ℝ) : ℂ) • (cplx S * twoRes (G₁ t) (G₂ t)))) :
    ContinuousOn (fun t : ℝ≥0 => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) •
        ∑ r ∈ 𝒮, M7.contRootDrift (M := M) S t s' (G₁ t) (G₂ t) r) u ∧
      ContinuousOn (fun t : ℝ≥0 =>
        ∑ r ∈ 𝒮, M7.centredCircRootDrift (M := M) S Q Δ vStar t s' (G₁ t) (G₂ t) r) u ∧
      ((∀ t ∈ u, IsUnit (facM S (1 - s') (M7.contPoint S (t : ℝ) s' (G₁ t) (G₂ t)))) →
        ContinuousOn (fun t : ℝ≥0 =>
          ∑ r ∈ 𝒮, M7.comparisonRootDrift (M := M) S Q Δ vStar t s' (G₁ t) (G₂ t) r) u) := by
  have hs : ContinuousOn (fun t : ℝ≥0 => (t : ℝ)) u := NNReal.continuous_coe.continuousOn
  have hp := continuousOn_contPoint (S := S) (s' := s') hs hG₁ hG₂ hl hr
  have hd := continuousOn_contPointRootDrift (S := S) (s' := s') hs hG₁ hG₂ h₁ h₂ hl hr (M := M)
  have hq := continuousOn_contPointNoise (S := S) (s' := s') hs hG₁ hG₂ h₁ h₂ hl hr (M := M)
  have hY : ContinuousOn (fun t : ℝ≥0 => ∑ r ∈ 𝒮, M7.contRootDrift (M := M) S t s' (G₁ t) (G₂ t) r) u :=
    continuousOn_finsetSum _ fun r _ => continuousOn_contRootDrift hs hG₁ hG₂ h₁ h₂ hl hr r
  refine ⟨(continuous_const_smul (((h₀ ^ 2)⁻¹ : ℝ) : ℂ)).comp_continuousOn hY,
    continuousOn_finsetSum _ fun r _ => ?_, fun hM => continuousOn_finsetSum _ fun r _ => ?_⟩
  · have h := continuousOn_itoRootDrift (Φ := M7.centredCircMap S Q (1 - s') Δ vStar) (M7.directionSet r)
      (fun _ _ => (contDiff_centredCircMap S Q (1 - s') Δ vStar (m := 2)).contDiffAt) hp (hd r) hq
    exact h
  · have h := continuousOn_itoRootDrift (Φ := M7.comparisonMap S Q (1 - s') Δ vStar) (M7.directionSet r)
      (fun t ht => contDiffAt_comparisonMap S Q (1 - s') Δ vStar (m := 2) (hM t ht)) hp (hd r) hq
    exact h

/-! ### The block changes -/

/-- (7.5) (proof of Proposition 7.1), from the representation of the resolvent (Lemma 6.1). -/
lemma block_change (hIto : QD.M2Ito.Stmt) (hmax : QD.M2Maximal.Stmt) (hnets : QD.M2NetsClaim.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {E η : ℝ} (hE : E ∈ Set.Icc a b) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice))
    {sIn s' : ℝ≥0} (hs : sIn ≤ s') (hs1 : (s' : ℝ) ≤ 1) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gf : ℝ≥0 → Ω → Λ → ℂ}
    (hHm : Measurable[ℱ sIn] (H' sIn)) (hHh : ∀ ω, (H' sIn ω).IsHermitian)
    (hrepr : ∀ t ω, sIn ≤ t → H' t ω = H' sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    {υ : Ω → ℝ} (hυm : Measurable[ℱ sIn] υ) (hυ0 : ∀ ω, 0 < υ ω) {h₀ R CD CT C : ℝ} (hk : h₀ ^ 2 * ((s' : ℝ) - sIn) ≤ 1)
    (hR : 1 ≤ R) (hCD : 0 < CD) (hCT : 0 < CT) (hC : 16 * (CD + CT + 1) ≤ C) (hC40 : 40 ≤ C)
    (hpoint : ∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' →
      (if 0 < η then IsUpperSolution (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (gf t ω)
        else IsPositiveBranch (H' t ω) (walkMatrix c Λ) t E (gf t ω)) ∧
      let G := shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (gf t ω)
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) ∧
      (∀ x y : Λ, ∀ u u' : Fin M → ℂ, M3.IsUnitVec u → M3.IsUnitVec u' →
        ∑ ι, ‖star u ⬝ᵥ (block (resolventNoise (walkMatrix c Λ) t G ι) x y *ᵥ u')‖ ^ 2 ≤
          4 * CT * υ ω ^ 2 / M * h₀ ^ 2) ∧
      ∀ x y : Λ, ‖block (M3.resolventDriftOn (walkMatrix c Λ) t G Finset.univ) x y‖ ≤ 4 * CD * R ^ 200 * υ ω * h₀ ^ 2)
    {w : ℝ} (hw : 1 ≤ w) (x y : Λ) (A : Set Ω) (hA : MeasurableSet[ℱ sIn] A) :
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s' ∧ C * R ^ 200 * υ ω * (1 + √(w / M)) <
        matOpNorm (block (shiftedResolvent (H' t₂ ω) (walkMatrix c Λ) t₂ ⟨E, η⟩ (gf t₂ ω) -
          shiftedResolvent (H' t₁ ω) (walkMatrix c Λ) t₁ ⟨E, η⟩ (gf t₁ ω)) x y)}) ≤
      ENNReal.ofReal (C * Real.exp (C * M - 1 / 2 * w)) * P A := by
  set S := walkMatrix c Λ with hS
  set z : ℂ := ⟨E, η⟩ with hz
  have hrep := hIto cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM z hE hη hη1 Ω mΩ P ℱ W hW sIn s'
    (fun ω => (σ ω : WithTop ℝ≥0)) hs hs1 hσ H' (fun _ _ => 0) gf hHm (ae_of_all _ hHh)
    (by
      intro i
      have e : (Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = 0 := rfl
      simp only [e]
      exact stronglyMeasurable_const)
    (fun _ _ => Matrix.isHermitian_zero)
    (ae_of_all _ fun _ _ => intervalIntegrable_const)
    (ae_of_all _ fun ω t ht _ => by
      have e : timeIntegral (fun _ : ℝ≥0 => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) sIn t = 0 := by
        unfold timeIntegral
        exact intervalIntegral.integral_zero
      rw [e]
      have e0 : Matrix.of (0 : Λ × Fin M → Λ × Fin M → ℂ) = 0 := rfl
      rw [e0, add_zero]
      exact hrepr t ω ht)
    (ae_of_all _ fun ω t ht => by
      have h := hpoint t ω ht.1 (le_min (WithTop.coe_le_coe.1 ht.2.2) ht.2.1)
      exact ⟨h.1, h.2.1⟩)
  obtain ⟨H₀, g₀, -, -, hae, NG, _, hNG, -, hrepG⟩ := hrep
  set G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (gf t ω) with hG
  set Gd : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => M3.resolventDriftOn S t (G t ω) Finset.univ with hGd
  have eGd : ∀ (s : ℝ≥0) ω, resolventDrift S s (G s ω) + inputDrift S s (G s ω) 0 = Gd s ω := by
    intro s ω
    have h1 : inputTraceDrift S s (G s ω) 0 = 0 := by
      unfold inputTraceDrift
      have h2 : siteTraces (G s ω * 0 * G s ω) = 0 := by
        rw [Matrix.mul_zero, Matrix.zero_mul]
        funext x
        simp [siteTraces, siteTrace]
      rw [h2, Matrix.mulVec_zero, neg_zero]
    have h3 : inputDrift S s (G s ω) 0 = 0 := by
      unfold inputDrift
      have h4 : (orbDiag (cplx S *ᵥ (0 : Λ → ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
        rw [Matrix.mulVec_zero]
        exact Matrix.diagonal_zero
      rw [h1, h4, smul_zero, sub_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
    rw [h3, add_zero, Lib.resolventDrift_eq]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set v : Ω → ℝ := fun ω => 4 * CT * υ ω ^ 2 / M with hv
  set d : Ω → ℝ := fun ω => 4 * CD * R ^ 200 * υ ω with hd
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hvm : Measurable[ℱ sIn] v := ((hυm.pow_const 2).const_mul (4 * CT)).div_const _
  have hv0 : ∀ ω, 0 < v ω := fun ω => div_pos (mul_pos (mul_pos (by norm_num) hCT) (pow_pos (hυ0 ω) 2)) hM0
  have hd0 : ∀ ω, 0 ≤ d ω := fun ω =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCD.le) (pow_nonneg hR0 _)) (hυ0 ω).le
  have h := block_tail (σ' := fun ω => min (σ ω) s') (v := v) (d := d) (k := h₀ ^ 2) (G := G) hmax hnets hWc hNG hs
    (fun ω => min_le_right _ _) hvm hv0 hd0 (sq_nonneg _) hk x y
    (by
      filter_upwards [hae] with ω hω t ht ht' u u' hu hu'
      by_cases hlive : sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)
      · have e : ∀ ι : CubeDirection Λ M,
            {ω' | sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}.indicator
              (fun ω' => resolventNoise S t (shiftedResolvent (H₀ t ω') S t z (g₀ t ω')) ι) ω =
            resolventNoise S t (G t ω) ι := by
          intro ι
          rw [Set.indicator_of_mem (by exact hlive), (hω t hlive).1, (hω t hlive).2]
        refine (Finset.sum_congr rfl fun ι _ => ?_).trans_le
          ((hpoint t ω ht (le_min (WithTop.coe_le_coe.1 hlive.2.2) ht')).2.2.1 x y u u' hu hu')
        exact congrArg (fun Z => ‖star u ⬝ᵥ (block Z x y *ᵥ u')‖ ^ 2) (e ι)
      · have e : ∀ ι : CubeDirection Λ M,
            {ω' | sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}.indicator
              (fun ω' => resolventNoise S t (shiftedResolvent (H₀ t ω') S t z (g₀ t ω')) ι) ω = 0 := by
          intro ι
          exact Set.indicator_of_notMem (by exact hlive) _
        have h0 : ‖star u ⬝ᵥ (block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y *ᵥ u')‖ ^ 2 = 0 := by
          have e0 : block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := rfl
          rw [e0, Matrix.zero_mulVec, dotProduct_zero, norm_zero, zero_pow two_ne_zero]
        refine le_of_eq_of_le (Finset.sum_eq_zero fun ι _ => ?_) (mul_nonneg (hv0 ω).le (sq_nonneg _))
        exact (congrArg (fun Z => ‖star u ⬝ᵥ (block Z x y *ᵥ u')‖ ^ 2) (e ι)).trans h0)
    Gd
    (by
      filter_upwards [hrepG] with ω hω t ht ht'
      have hlive : sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
        ⟨ht, ht'.trans (min_le_right _ _), WithTop.coe_le_coe.2 (ht'.trans (min_le_left _ _))⟩
      obtain ⟨h1, -, h2, -⟩ := hω t hlive
      have e : (fun s : ℝ≥0 => Matrix.of.symm (resolventDrift S s (G s ω) + inputDrift S s (G s ω) 0)) =
          fun s => Matrix.of.symm (Gd s ω) := funext fun s => by rw [eGd]
      refine ⟨?_, ?_⟩
      · have e' : (fun s : ℝ => Matrix.of.symm (Gd s.toNNReal ω)) = fun s : ℝ =>
            Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω) +
              inputDrift S s.toNNReal (G s.toNNReal ω) 0) := funext fun s => by rw [eGd]
        rw [e']
        exact h1
      · rw [← e]
        exact h2)
    (ae_of_all _ fun ω t ht ht' => (hpoint t ω ht ht').2.2.2 x y)
    (w := w) (lt_of_lt_of_le one_pos hw) (bnd := fun ω => C * R ^ 200 * υ ω * (1 + √(w / M)))
    (fun ω => block_bnd hC hCD hCT hR (hυ0 ω).le) A hA
  exact h.trans (mul_le_mul_left (block_prob hC40 M) _)

end QD.Increments
