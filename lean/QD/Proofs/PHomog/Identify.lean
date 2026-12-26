module

public import QD.Proofs.PHomog.AhomBound
public import QD.Proofs.PHomog.Coeff

/-!
# Proposition 16.1: `a_J` is close to `ā`

"On fields `(ξ + u, w)` the form `⟨p, B_J p⟩_st` differs from `𝔼(∑_i c_{0,e_i}(ξ_i + u_i)² + w²)` by at most `CM^{-0.389}` times
`𝔼(|ξ + u|² + w²)`. … The infimum over `L²(P)` equals the infimum over `L²(μ)` … For `w = 0` and `u` the stationary minimizer this
gives `|ξ^T(a_J - ā)ξ| ≤ CM^{-0.389}|ξ|²`; the Loewner bounds of `ā` follow from (C3)." With the distance `ε` of the stationary form
to `diag(c, 1)`: `a_J(ξ) ≤ (1 + ε/c_*)ā(ξ)` (the lifted minimizer of (1.3)) and `a_J(ξ) ≥ (1 - ε/c_*)ā(ξ)` (every competitor has
energy at least `ā(ξ)`), and `c_*|ξ|² ≤ ā(ξ) ≤ |ξ|²/4`.
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.AhomEnergy
open scoped Matrix

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField QD.Lib.StatLattice

/-! ### The operator norm of a symmetric matrix from its quadratic form -/

lemma euclid_norm_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- A symmetric matrix whose quadratic form is at most `K|ξ|²` in absolute value has operator norm at most `K`. -/
lemma matOpNorm_le_of_quad {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ξ : Fin 3 → ℝ, |ξ ⬝ᵥ (D *ᵥ ξ)| ≤ K * (ξ ⬝ᵥ ξ)) : matOpNorm D ≤ K := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  set w := v.ofLp
  set z := D *ᵥ w with hz
  have hy : (Matrix.toEuclideanCLM (𝕜 := ℝ) D v).ofLp = z := by rw [hz, Matrix.ofLp_toEuclideanCLM]
  have hA : 0 ≤ z ⬝ᵥ z := by rw [← hy, ← euclid_norm_sq]; positivity
  have hB : 0 ≤ w ⬝ᵥ w := by rw [← euclid_norm_sq]; positivity
  -- the quadratic form at `z + t w`
  have hq : ∀ t : ℝ, (z + t • w) ⬝ᵥ (D *ᵥ (z + t • w)) = z ⬝ᵥ (D *ᵥ z) + t * t * (w ⬝ᵥ (D *ᵥ w)) + 2 * t * (z ⬝ᵥ z) := by
    intro t
    rw [quad_add hD z (t • w)]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hz]
    ring
  have hn : ∀ t : ℝ, (z + t • w) ⬝ᵥ (z + t • w) = z ⬝ᵥ z + 2 * t * (z ⬝ᵥ w) + t * t * (w ⬝ᵥ w) := by
    intro t
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w z]
    ring
  have key : ∀ s : ℝ, 0 ≤ (2 * K * (w ⬝ᵥ w)) * (s * s) + (-4 * (z ⬝ᵥ z)) * s + 2 * K * (z ⬝ᵥ z) := by
    intro s
    have h1 := (abs_le.1 (h (z + s • w))).2
    have h2 := (abs_le.1 (h (z + (-s) • w))).1
    rw [hq, hn] at h1
    rw [hq, hn] at h2
    nlinarith [h1, h2]
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have hzz : z ⬝ᵥ z ≤ K ^ 2 * (w ⬝ᵥ w) := by
    rcases hA.lt_or_eq with hA' | hA'
    · nlinarith
    · rw [← hA']
      positivity
  have hn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
    rw [euclid_norm_sq, hy, mul_pow, euclid_norm_sq]
    exact hzz
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hn

/-! ### The Loewner bounds of `ā` -/

variable {μ : Measure Cond} [IsProbabilityMeasure μ] {cstar : ℝ}

/-- `𝔼 c_{0,e_j} ≤ 1/4` under (C1) and (C3). -/
lemma integral_coef_le (hcs : 0 < cstar) (hell : IsElliptic cstar μ) (hstat : IsStationary μ) (j : Fin 3) :
    ∫ c, c 0 j ∂μ ≤ 1 / 4 := by
  have hb : ∀ᵐ c ∂μ, ∀ x i, 0 ≤ c x i ∧ c x i ≤ 1 / 2 := by
    filter_upwards [hell] with c ⟨h1, h2⟩ x i
    refine ⟨hcs.le.trans (h1 x i), ?_⟩
    have hd := h2 x
    unfold Cond.degree at hd
    have hpos : ∀ k : Fin 3, 0 ≤ c x k + c (x - coordVec k) k := fun k =>
      add_nonneg (hcs.le.trans (h1 _ _)) (hcs.le.trans (h1 _ _))
    have := Finset.single_le_sum (f := fun k => c x k + c (x - coordVec k) k) (fun k _ => hpos k) (Finset.mem_univ i)
    linarith [hcs.le.trans (h1 (x - coordVec i) i)]
  have hint : ∀ x i, Integrable (fun c : Cond => c x i) μ := fun x i =>
    (memLp_top_of_bound (by fun_prop : Measurable fun c : Cond => c x i).aestronglyMeasurable (1 / 2) (by
      filter_upwards [hb] with c hc
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hc x i).1, (hc x i).2])).integrable le_top
  have hshift : ∀ i : Fin 3, ∫ c, c (0 - coordVec i) i ∂μ = ∫ c, c 0 i ∂μ := fun i => by
    have hm : MeasurePreserving (translateEquiv (-coordVec i)) μ μ := mp_translate hstat _
    rw [← hm.integral_comp' (fun c : Cond => c 0 i)]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    change c (0 - coordVec i) i = c (0 + -coordVec i) i
    rw [zero_sub, zero_add]
  have hdeg : ∫ c, Cond.degree c 0 ∂μ ≤ 1 / 2 := by
    calc ∫ c, Cond.degree c 0 ∂μ ≤ ∫ _c, (1 / 2 : ℝ) ∂μ := integral_mono_ae
          (integrable_finsetSum _ fun i _ => (hint _ _).add (hint _ _)) (integrable_const _) (by
            filter_upwards [hell] with c hc using hc.2 0)
      _ = 1 / 2 := by simp
  have e : ∫ c, Cond.degree c 0 ∂μ = 2 * ∑ i, ∫ c, c 0 i ∂μ := by
    unfold Cond.degree
    have hi : ∀ i ∈ Finset.univ, Integrable (fun c : Cond => c 0 i + c (0 - coordVec i) i) μ :=
      fun i _ => (hint _ _).add (hint _ _)
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_add (hint _ _) (hint _ _), hshift]; ring
  have hnn : ∀ i, 0 ≤ ∫ c, c 0 i ∂μ := fun i => integral_nonneg_of_ae (by
    filter_upwards [hb] with c hc using (hc 0 i).1)
  have := Finset.single_le_sum (f := fun i => ∫ c, c 0 i ∂μ) (fun i _ => hnn i) (Finset.mem_univ j)
  linarith

/-- `ā(ξ) ≤ |ξ|²/4`: compare with `u = 0`. -/
lemma ahomQuad_le_quarter (hcs : 0 < cstar) (hell : IsElliptic cstar μ) (hstat : IsStationary μ) (ξ : Fin 3 → ℝ) :
    ahomQuad μ ξ ≤ 1 / 4 * (ξ ⬝ᵥ ξ) := by
  refine (ahomQuad_le (condBounds hcs hell) ξ zero_mem_closure).trans ?_
  have hb := cond_bounds hcs hell
  have hint : ∀ i, Integrable (fun c : Cond => c 0 i) μ := fun i =>
    (memLp_top_of_bound (measurable_coef i).aestronglyMeasurable (1 / 2) (by
      filter_upwards [hb] with c hc
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hc i).1, (hc i).2])).integrable le_top
  have e : ahomEnergy μ ξ ((0 : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) = ∑ i, ξ i ^ 2 * ∫ c, c 0 i ∂μ := by
    have e0 : ∫ c, ∑ i, ξ i ^ 2 * c 0 i ∂μ = ∑ i, ξ i ^ 2 * ∫ c, c 0 i ∂μ := by
      rw [integral_finsetSum _ fun i _ => (hint i).const_mul (ξ i ^ 2)]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [ahomEnergy, ← e0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (Fin 3 → ℝ) 2 μ] with c h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h]
    simp only [Pi.zero_apply, add_zero]
    ring
  rw [e, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have := integral_coef_le hcs hell hstat i
    nlinarith [sq_nonneg (ξ i)]

/-! ### Comparison of `a_J` with `ā` -/

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ}
  (hF : FormSetting (inputLaw μ : Measure (Input M)) sol E J N c)
  (hdiag : ∀ F, L2Field (inputLaw μ : Measure (Input M)) F →
    |bform sol E J (inputLaw μ) F F - ∫ ω, dfun F ω ∂(inputLaw μ : Measure (Input M))| ≤ ε * stInner (inputLaw μ) F F)
  (hcb : CondBetween μ cstar) (hcs : 0 < cstar) (hstat : IsStationary μ)
  (hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ))

include hcb hcs in
lemma integral_dfun_psi (x : Dom (inputLaw μ : Measure (Input M))) :
    ∫ ω, dfun (psi x) ω ∂(inputLaw μ : Measure (Input M)) =
      ∫ ω, inputEnergy x.1 (x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ)) ω ∂(inputLaw μ : Measure (Input M)) +
        ‖x.2.2‖ ^ 2 := by
  have hw : ‖x.2.2‖ ^ 2 = ∫ ω, (x.2.2 : Input M → ℝ) ω ^ 2 ∂(inputLaw μ : Measure (Input M)) := by
    rw [lp_norm_sq]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs, sq_abs])
  rw [hw, ← integral_add (integrable_inputEnergy hcb hcs x.1 (x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ))) (Lp.memLp x.2.2).integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [dfun, inputEnergy, psi_some, psi_none]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma stInner_psi (x : Dom (inputLaw μ : Measure (Input M))) :
    stInner (inputLaw μ) (psi x) (psi x) =
      ∫ ω, ∑ j, (x.1 j + WithLp.ofLp ((x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ)) ω) j) ^ 2
        ∂(inputLaw μ : Measure (Input M)) + ‖x.2.2‖ ^ 2 := by
  have hw : ‖x.2.2‖ ^ 2 = ∫ ω, (x.2.2 : Input M → ℝ) ω ^ 2 ∂(inputLaw μ : Measure (Input M)) := by
    rw [lp_norm_sq]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs, sq_abs])
  have hs : Integrable (fun ω => ∑ j, (x.1 j + WithLp.ofLp ((x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ)) ω)
      j) ^ 2) (inputLaw μ : Measure (Input M)) :=
    integrable_finsetSum _ fun j _ => ((memLp_const (x.1 j)).add (memLp_coord _ j)).integrable_sq
  rw [hw, ← integral_add hs (Lp.memLp x.2.2).integrable_sq, stInner]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Fintype.sum_option]
  simp only [psi_some, psi_none]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

include hcb hcs in
lemma sq_le_energy (ξ : Fin 3 → ℝ) (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))) :
    cstar * ∫ ω, ∑ j, (ξ j + WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2
      ∂(inputLaw μ : Measure (Input M)) ≤ ∫ ω, inputEnergy ξ U ω ∂(inputLaw μ : Measure (Input M)) := by
  have hs : Integrable (fun ω => ∑ j, (ξ j + WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2)
      (inputLaw μ : Measure (Input M)) :=
    integrable_finsetSum _ fun j _ => ((memLp_const (ξ j)).add (memLp_coord _ j)).integrable_sq
  rw [← integral_const_mul]
  refine integral_mono_ae (hs.const_mul _) (integrable_inputEnergy hcb hcs ξ U) ?_
  filter_upwards [ae_fst (M := M) hcb] with ω hω
  rw [inputEnergy, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hω j).1 (sq_nonneg _)

include hF hdiag hcb hcs in
/-- `a_J(ξ) ≤ ā(ξ) + (ε/c_*) ā(ξ)`: the lifted minimizer of (1.3) with `w = 0`. -/
theorem coeffQuadJ_le_ahom (hε : 0 ≤ ε) (ξ : Fin 3 → ℝ) :
    coeffQuadJ (inputLaw μ) sol E J ξ ≤ ahomQuad μ ξ + ε / cstar * ahomQuad μ ξ := by
  obtain ⟨U, hU, h1, h2⟩ := exists_input_min (M := M) hcb hcs ξ
  set x : Dom (inputLaw μ : Measure (Input M)) := (ξ, (⟨U, hU⟩, 0)) with hx
  have hd := (abs_le.1 (hdiag _ (l2_psi x))).2
  rw [integral_dfun_psi hcb hcs, stInner_psi] at hd
  simp only [hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hd
  rw [h1] at hd
  have h3 : ε * ∫ ω, ∑ j, (ξ j + WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2
      ∂(inputLaw μ : Measure (Input M)) ≤ ε / cstar * ahomQuad μ ξ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcs]
    have := mul_le_mul_of_nonneg_left h2 hε
    rw [mul_div_assoc', le_div_iff₀ hcs] at this
    exact this
  calc coeffQuadJ (inputLaw μ) sol E J ξ ≤ beta hF x x := coeffQuadJ_le hF ξ _
    _ = bform sol E J (inputLaw μ) (psi x) (psi x) := rfl
    _ ≤ _ := by linarith

include hF hdiag hcb hcs hstat hsh in
/-- `a_J(ξ) ≥ (1 - ε/c_*) ā(ξ)`: every competitor has energy at least `ā(ξ)`. -/
theorem ahom_le_coeffQuadJ (hε : 0 ≤ ε) (hεc : ε ≤ cstar) (hc1 : cstar ≤ 1) (ξ : Fin 3 → ℝ) :
    (1 - ε / cstar) * ahomQuad μ ξ ≤ coeffQuadJ (inputLaw μ) sol E J ξ := by
  refine le_coeffQuadJ hF ξ fun h => ?_
  set x : Dom (inputLaw μ : Measure (Input M)) := (ξ, h) with hx
  have hd := (abs_le.1 (hdiag _ (l2_psi x))).1
  rw [integral_dfun_psi hcb hcs, stInner_psi] at hd
  have hA := ahomQuad_le_input hcb hcs hstat hsh ξ h.1.2
  have hS := sq_le_energy hcb hcs ξ (h.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M)))
  set S := ∫ ω, ∑ j, (ξ j + WithLp.ofLp (((h.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))) :
    Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2 ∂(inputLaw μ : Measure (Input M)) with hSdef
  set I := ∫ ω, inputEnergy ξ (h.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))) ω ∂(inputLaw μ : Measure (Input M))
  have hw : 0 ≤ ‖h.2‖ ^ 2 := sq_nonneg _
  have hq : 0 ≤ 1 - ε / cstar := by rw [sub_nonneg, div_le_one hcs]; exact hεc
  have hεS : ε * S ≤ ε / cstar * I := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcs]
    nlinarith
  have hI : (1 - ε / cstar) * ahomQuad μ ξ ≤ (1 - ε / cstar) * I := mul_le_mul_of_nonneg_left hA hq
  have hbeta : beta hF x x = bform sol E J (inputLaw μ) (psi x) (psi x) := rfl
  change (1 - ε / cstar) * ahomQuad μ ξ ≤ beta hF x x
  rw [hbeta]
  nlinarith

end QD.PHomog
