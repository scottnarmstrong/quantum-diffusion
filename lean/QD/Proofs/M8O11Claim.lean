module

public import QD.Proofs.M8O11Claim.Steps
public import QD.Statements.M8.M8Init
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8Tail
public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.M8.M8O11Claim
public import QD.Lib.M8Lengths
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.BranchRegularity.PathRight
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.Resolvent
public import QD.Lib.M8Path

/-!
# `M8O11Claim`: (8.11) with a strict margin (§13.5)

At a reached time-side the column bounds of order zero and of the pure order `q_*` follow from the stopping rule at earlier
times (by a left limit), and across a correction from the insertion bounds; the far bound of Lemma 13.9 and interpolation
then give (8.11) with any small margin.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator NNReal
open Filter Topology MeasureTheory ProbabilityTheory
open QD.Lib.M8Path

namespace QD.M8O11Claim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma param_im (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).im = M8.eta ℓ j := by
  simp [M8.param]

lemma tendsto_heightLength {t η : ℝ} (h : 0 < 1 - t + η) :
    Tendsto (fun s => heightLength (1 - s) η) (𝓝 t) (𝓝 (heightLength (1 - t) η)) := by
  unfold heightLength
  exact (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).add_const η).rpow_const (Or.inl h.ne')

lemma bnd_mono {w : Λ → ℝ} {γ : ℕ → ℝ} {q : ℕ} {K K' A A' V : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {y : Λ}
    (h : Bnd w γ q K A V G y) (hK : K ≤ K') (hA : A ≤ A') (hV : 0 ≤ V) : Bnd w γ q K' A' V G y := fun B hB =>
  ⟨(h B hB).1.trans (mul_le_mul_of_nonneg_right hK hV),
    fun i => ((h B hB).2 i).trans (mul_le_mul_of_nonneg_right hA hV)⟩

/-- (8.15) of Lemma 8.12 for the tests with jumps, at `ν₀ = 10⁻¹⁶`. -/
lemma column_of_ward (hWard : QD.Ward.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E η ℓin s₀ sF t : ℝ} (hE : E ∈ Set.Icc a b) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hs0half : 1 / 2 ≤ s₀) (hs0F : s₀ < sF) (hsF1 : sF < 1) (hs0t : s₀ ≤ t) (htF : t ≤ sF) (hL : 2 ≤ ℓin)
    {qpol qStar qm : ℕ} (hqpol : 1 ≤ qpol) (hcard : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ))
    (hqS : 1 ≤ qStar) (hqm : qStar ≤ qm) {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g : Λ → ℂ} (hH₀ : H₀.IsHermitian)
    (hH : H.IsHermitian) (hg₀ : IsUpperSolution H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀)
    (hg : IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hbasic : M4.BasicBounds n ℓin (M3.lengthR ℓin (1 / 10 ^ 16)) (heightLength (1 - t) η)
      (shiftedResolvent H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀) (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)) :
    ∀ G' ∈ ({shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g, (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)ᴴ} :
      Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      ∑ x, M3.columnWeight G' x₀ ψ x ≤ 2 * M3.lengthR ℓin (1 / 10 ^ 16) * heightLength (1 - t) η ^ 2
        * M4.testU (shiftedResolvent H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀) x₀ ψ := by
  obtain ⟨C, -, hW⟩ := hWard cstar hc0 hc12 a b ha hab hb
  have hw := hW qpol qStar 1 [] (1 / 10 ^ 16) (by norm_num) le_rfl ℓin hL n Λ hcube c hc hdeg M hM E η hE hη0 hη1
    s₀ s₀ sF t hs0half le_rfl hs0F hsF1.le (fun _ => hsF1) hs0t htF H₀ H g₀ g hH₀ hH (Or.inl hg₀) (Or.inl hg)
    false 1 [] qm rfl (fun h => absurd h Bool.false_ne_true) (fun _ => ⟨rfl, hsF1, hqpol, hcard, hqS, hqm⟩)
  intro G' hG' x₀ ψ hψ
  exact (((hw ⟨hbasic, fun h => absurd h Bool.false_ne_true⟩).2 G' hG' x₀ ψ hψ).1).2.2

/-- **The column bounds from the strict clauses**: order zero from (8.15), the pure order `q_*` from the column tests. -/
lemma bnd_of_strict (hWard : QD.Ward.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E ℓ ℓin μ : ℝ} {j : ℕ} (h28 : 28 ≤ ℓin) (hLℓ : ℓin < ℓ)
    (hj : j ≤ M8.jFin ℓ ℓin) (hη1 : M8.eta ℓ j ≤ 1) (hEre : (M8.param E ℓ j).re ∈ Set.Icc a b)
    {qpol qStar qm : ℕ} (hqpol : 1 ≤ qpol) (hcard : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ))
    (hqS : 1 ≤ qStar) (hqm : qStar ≤ qm) {𝒬 : Matrix Λ Λ ℂ} {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ} {g : Λ → ℂ} {t : ℝ} (hs0t : M8.startTime ℓin ≤ t) (htF : t ≤ M8.finTime ℓ)
    (hH₀ : H₀.IsHermitian) (hH : H.IsHermitian)
    (hg₀ : IsUpperSolution H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    (hstop : M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qStar H₀ g₀ t H qm)
    (hg : IsUpperSolution H (walkMatrix c Λ) t (M8.param E ℓ j) g)
    (hbasic : M4.BasicBounds n ℓin (M8.radius ℓin) (heightLength (1 - t) (M8.eta ℓ j))
      (shiftedResolvent H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      (shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ j) g)) (y : Λ) :
    Bnd (M4.weightField (walkMatrix c Λ) (g₀ j)) (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar) qStar
      (2 * M8.radius ℓin ^ 2) 1 (heightLength (1 - t) (M8.eta ℓ j) ^ 2 * (g₀ j y).im)
      (shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ j) g) y := by
  set S := walkMatrix c Λ with hS
  set s₀ := M8.startTime ℓin with hs₀
  set z := M8.param E ℓ j with hz
  set R := M8.radius ℓin with hR
  set G₀ := shiftedResolvent H₀ S s₀ z (g₀ j) with hG₀
  set G := shiftedResolvent H S t z g with hG
  set h := heightLength (1 - t) (M8.eta ℓ j) with hh
  have hM0 : 0 < M := hM
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by positivity)
  have hR0 : 0 ≤ R := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hℓ0 : 0 < ℓ := hL0.trans hLℓ
  have hsF1 : M8.finTime ℓ < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hℓ0 _)
  have hzim : z.im = M8.eta ℓ j := param_im _ _ _
  have hη0 : 0 < M8.eta ℓ j := mul_pos (pow_pos two_pos _) (Real.rpow_pos_of_pos hℓ0 _)
  have hs0half : 1 / 2 ≤ s₀ := by
    have h1 : ℓin ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg hL0.le, Real.rpow_two, one_div]
      exact inv_anti₀ two_pos (by nlinarith only [h28])
    rw [hs₀, M8.startTime]
    linarith
  have hs0F : s₀ < M8.finTime ℓ := by
    have := Real.rpow_lt_rpow_of_neg hL0 hLℓ (by norm_num : (-2 : ℝ) < 0)
    rw [hs₀, M8.startTime, M8.finTime]
    linarith
  obtain ⟨g', hg', -, -, -, -, hJT, -, -⟩ := hstop j hj
  have hgg : g' = g := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH hc' hdeg
    (by linarith) (by linarith) hg' hg
  rw [hgg, ← hG, ← hG₀, hzim] at hJT
  have hbw := basic_weight hc' hdeg hM0 hR0 (g₀ := g₀ j) (G₀ := G₀) (fun x => hg₀.2.1.2 x)
    fun x => ⟨(hbasic.2.2 x).1, (hbasic.2.2 x).2.1⟩
  obtain ⟨-, hw0, hwR⟩ := hbw
  have hze : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  have hw' := column_of_ward hWard hc0 hc12 ha hab hb hcube hc hdeg hM (E := z.re) (η := z.im) (ℓin := ℓin)
    (s₀ := s₀) (sF := M8.finTime ℓ) (t := t) hEre (by rw [hzim]; exact hη0.le) (by rw [hzim]; exact hη1) hs0half hs0F
    hsF1 hs0t htF (by linarith) hqpol hcard hqS hqm (H₀ := H₀) (H := H) (g₀ := g₀ j) (g := g) hH₀ hH
    (by rw [hze]; exact hg₀) (by rw [hze]; exact hg)
  rw [hze, eq_radius, hzim, ← hR, ← hh, ← hG₀, ← hG] at hw'
  replace hw' := hw' hbasic
  intro B hB
  have hm : (siteTrace G₀ y).im = (g₀ j y).im := by rw [hG₀, ← hg₀.2.1.2 y]
  refine ⟨?_, fun i => ?_⟩
  · have h1 : colMass (M4.weightField S (g₀ j)) B y ≤ R * (2 * R * h ^ 2) * (g₀ j y).im := by
      refine colMass_le_of_columns hM0 _ B G₀ y hm fun b => ?_
      have h2 := hw' B hB y (Pi.single b 1) (QD.Lib.isUnitVec_single b)
      calc ∑ x, M4.weightField S (g₀ j) x * M3.columnWeight B y (Pi.single b 1) x
          ≤ ∑ x, R * M3.columnWeight B y (Pi.single b 1) x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hwR x)
              (by unfold M3.columnWeight M3.euclidNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = R * ∑ x, M3.columnWeight B y (Pi.single b 1) x := (Finset.mul_sum _ _ _).symm
        _ ≤ R * (2 * R * h ^ 2 * M4.testU G₀ y (Pi.single b 1)) := mul_le_mul_of_nonneg_left h2 hR0
        _ = R * (2 * R * h ^ 2) * M4.testU G₀ y (Pi.single b 1) := by ring
    exact h1.trans_eq (by ring)
  · rw [one_mul]
    refine colMass_le_of_columns hM0 _ _ G₀ y hm fun b => ?_
    refine (((hJT B hB).1 y (Pi.single b 1) (QD.Lib.isUnitVec_single b)).2
      (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar, Pi.single i qStar) ⟨rfl, ?_, ?_⟩).le
    · rw [multiIndexAbs_single]
    · rw [multiIndexAbs_single]
      exact hqm

/-- **The column bounds pass to the left limit** of the comparison path. -/
lemma bnd_left_limit {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {w : Λ → ℝ} {L K A R s₀ t m : ℝ} (hL : 0 < L) {q : ℕ} {z : ℂ} (hz : 0 < z.im) (ht0 : 0 < s₀) (hst : s₀ < t)
    (ht1 : t < 1) (hR : 0 ≤ R) {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Hl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHl : Hl.IsHermitian) (hH : Tendsto H (𝓝[<] t) (𝓝 Hl)) {g : Λ → ℂ}
    (hg : IsUpperSolution Hl (walkMatrix c Λ) t z g) (y : Λ)
    (hev : ∀ u, s₀ ≤ u → u < t → ∃ gu : Λ → ℂ, IsUpperSolution (H u) (walkMatrix c Λ) u z gu ∧ (∀ x, ‖gu x‖ ≤ R) ∧
      Bnd w (M3.jumpDenominators L (heightLength (1 - u) 0) q) q K A (heightLength (1 - u) z.im ^ 2 * m)
        (shiftedResolvent (H u) (walkMatrix c Λ) u z gu) y) :
    Bnd w (M3.jumpDenominators L (heightLength (1 - t) 0) q) q K A (heightLength (1 - t) z.im ^ 2 * m)
      (shiftedResolvent Hl (walkMatrix c Λ) t z g) y := by
  set u : ℕ → ℝ := fun k => t - (t - s₀) / (k + 2) with hu
  have hd : 0 < t - s₀ := sub_pos.2 hst
  have hu1 : ∀ k, u k < t := fun k => sub_lt_self t (div_pos hd (by positivity))
  have hu0 : ∀ k, s₀ ≤ u k := by
    intro k
    have h1 : (t - s₀) / (k + 2) ≤ t - s₀ := div_le_self hd.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    simp only [hu]
    linarith
  have hut : Tendsto u atTop (𝓝 t) := by
    have h1 : Tendsto (fun k : ℕ => (t - s₀) / (k + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have := (tendsto_const_nhds (x := t)).sub h1
    rwa [sub_zero] at this
  have huW : Tendsto u atTop (𝓝[<] t) := tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall hu1⟩
  choose gk hgk hbd hbnd using fun k => hev (u k) (hu0 k) (hu1 k)
  have hball : ∀ k, gk k ∈ Metric.closedBall (0 : Λ → ℂ) R := fun k =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hR).2 (hbd k))
  obtain ⟨g', -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Λ → ℂ) R).tendsto_subseq hball
  have him : ∀ x, 0 ≤ (g' x).im := fun x => by
    refine ge_of_tendsto' (((Complex.continuous_im.comp (continuous_apply x)).tendsto g').comp hlim) fun k => ?_
    exact (hgk (φ k)).2.2 x
  have hunit : IsUnit (shiftedArg Hl (walkMatrix c Λ) t z g') := by
    refine QD.Lib.Resolvent.isUnit_arg hHl t z g' fun x => add_pos_of_pos_of_nonneg hz
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun x' _ =>
        mul_nonneg (QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg x x') (him x')))
  have hutφ := hut.comp hφ.tendsto_atTop
  obtain ⟨hsol, hres⟩ := QD.Lib.BranchRegularity.solvesShifted_of_tendsto (hH.comp (huW.comp hφ.tendsto_atTop)) hutφ
    hlim (fun k => (hgk (φ k)).2.1) hunit
  have hgg : g' = g := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hHl hc hdeg (by linarith) ht1.le
    ⟨hz, hsol, him⟩ hg
  rw [hgg] at hres
  have hht : ∀ η : ℝ, 0 ≤ η → Tendsto (fun k => heightLength (1 - u (φ k)) η) atTop (𝓝 (heightLength (1 - t) η)) :=
    fun η hη => (tendsto_heightLength (by linarith)).comp hutφ
  refine bnd_of_tendsto (l := atTop) (γn := fun k => M3.jumpDenominators L (heightLength (1 - u (φ k)) 0) q)
    (Vn := fun k => heightLength (1 - u (φ k)) z.im ^ 2 * m)
    (Gn := fun k => shiftedResolvent (H (u (φ k))) (walkMatrix c Λ) (u (φ k)) z (gk (φ k))) ?_ ?_ ?_ hres
    (Eventually.of_forall fun k => hbnd (φ k))
  · unfold M3.jumpDenominators
    exact (((hht 0 le_rfl).pow q).mul_const _).mul_const _
  · rw [jumpDenominators_eq hL.le le_rfl]
    exact pow_ne_zero _ (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hL _)).ne'
  · exact ((hht z.im hz.le).pow 2).mul_const m

theorem proof : QD.M8Init.Stmt → QD.M8Jump.Stmt → QD.M8Tail.Stmt → QD.Ward.Stmt → QD.M8BasicClaim.Stmt →
    QD.M8O11Claim.Stmt := by
  intro hInit hJump hTail hWard hBasic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μI, hμI0, hμI, hI⟩ := hInit cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μJ, hμJ0, -, hJ⟩ := hJump cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μT, hμT0, -, hT⟩ := hTail cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μB, hμB0, -, hB⟩ := hBasic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min (min μI μJ) (min μT μB), lt_min (lt_min hμI0 hμJ0) (lt_min hμT0 hμB0),
    (min_le_left _ _).trans ((min_le_left _ _).trans hμI), fun μ hμ0 hμ => ?_⟩
  obtain ⟨νI, hνI0, hνI, hI⟩ := hI μ hμ0 (hμ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨νJ, hνJ0, -, hJ⟩ := hJ μ hμ0 (hμ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨νT, hνT0, -, hT⟩ := hT μ hμ0 (hμ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨νB, hνB0, -, hB⟩ := hB μ hμ0 (hμ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min (min νI νJ) (min νT νB), lt_min (lt_min hνI0 hνJ0) (lt_min hνT0 hνB0),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hνI, fun μ₀ hμ₀0 hμ₀ b₁ b₂ hb1 hb12 Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qI, hI⟩ := hI μ₀ hμ₀0 (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _))) b₁ b₂ hb1 hb12 Cvol hCvol qpol
    hqpol
  obtain ⟨qJ, hJ⟩ := hJ μ₀ hμ₀0 (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _))) b₁ b₂ hb1 hb12 Cvol hCvol qpol
    hqpol
  obtain ⟨qT, hT⟩ := hT μ₀ hμ₀0 (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))) b₁ b₂ hb1 hb12 Cvol hCvol qpol
    hqpol
  obtain ⟨qB, hB⟩ := hB μ₀ hμ₀0 (hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))) b₁ b₂ hb1 hb12 Cvol hCvol qpol
    hqpol
  refine ⟨max (max qI qJ) (max (max qT qB) 2), fun qStar hq qin cbox hcbox Cgrid hCgrid θ hθ ε hε => ?_⟩
  simp only [max_le_iff] at hq
  obtain ⟨⟨hqI, hqJ⟩, ⟨hqT, hqB⟩, hq2⟩ := hq
  obtain ⟨MI, hI⟩ := hI qStar hqI qin cbox hcbox Cgrid hCgrid 1 one_pos
  obtain ⟨MJ, hJ⟩ := hJ qStar hqJ qin cbox hcbox Cgrid hCgrid
  obtain ⟨MT, hT⟩ := hT qStar hqT qin cbox hcbox Cgrid hCgrid ε hε
  obtain ⟨Cw, -, MB, hB⟩ := hB qStar hqB qin cbox hcbox Cgrid hCgrid
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (eventually_small (q := qStar) (by omega) hθ)
  set e₀ : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) with he₀
  have he₀0 : 0 < e₀ := by positivity
  refine ⟨max (max MI MJ) (max (max MT MB) (max 1 (max L₀ 1 ^ e₀⁻¹))), fun M hM Θ ℓ hset hcell E hE Λ => ?_⟩
  intro _ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord S 𝒬 ℓin s₀ sFin jfin Ω mΩ P ℱ W hBr sF hsF F hF hPF ℱ'
    What Hdot hlaw g₀ Ytilde hmeas hrule P' Hhat RL RR Reached Hside
  simp only [max_le_iff] at hM
  obtain ⟨⟨hMI, hMJ⟩, ⟨hMT, hMB⟩, hM1, hML⟩ := hM
  have hM1' : 1 ≤ M := by exact_mod_cast hM1
  have hlen := QD.Lib.M8Lengths.ellIn_bounds hM1' hset
  have hLL : L₀ ≤ ℓin := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_trans zero_le_one (le_max_right L₀ 1)) _) hML he₀0.le
    rw [Real.rpow_inv_rpow (le_trans zero_le_one (le_max_right L₀ 1)) he₀0.ne'] at h1
    exact (le_max_left _ _).trans (h1.trans hlen.1)
  obtain ⟨h28, hsm0, hsm1, hsm⟩ := hL₀ ℓin hLL
  have hLℓ : ℓin < ℓ := QD.Lib.M8Shared.ellIn_lt hM1' hset h28
  have hℓ1 : 1 ≤ ℓ := hlen.2.2
  have hℓ0 : 0 < ℓ := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  have hsF1 : sFin < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hℓ0 _)
  have hs00 : 0 < s₀ := by
    have h1 : ℓin ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    exact sub_pos.2 h1
  have hΘ0 : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg M) _) hset.2.2.2.1
  have hcard : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ) :=
    QD.Lib.M8Shared.card_pow_le hcube hM1' hL1 hCvol hqpol (le_trans (by linarith) hord.1)
  have hqpol1 : 1 ≤ qpol := by
    have h1 : (0 : ℝ) < qpol := lt_of_lt_of_le (mul_pos (by positivity) hCvol) hqpol
    exact_mod_cast h1
  set R := M8.radius ℓin with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by positivity)
  have hR0 : 0 ≤ R := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have htail := hT M hMT Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord Ω mΩ P ℱ W hBr sF hsF F
    hF hPF ℱ' What Hdot hlaw g₀ Ytilde hmeas hrule
  have hcont : ∀ᵐ ω ∂P', ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hlaw.2.1.2.1 ι.toLattice).cont
  refine (measure_mono_ae ?_).trans htail
  filter_upwards [hcont] with ω hω hbad
  obtain ⟨t, hs0t, htF, side, hreach, j, hj, hcond, g, hg, hneg⟩ := hbad
  refine ⟨t, hs0t, htF, side, hreach, j, hj, hcond, g, hg, fun hfar => hneg ?_⟩
  -- the data of the sample
  have hHh : ∀ u, (Hhat ω u).IsHermitian := fun u => QD.Lib.M6Path.isHermitian_input S _
  have hH₀R : IsRangeOne (Hhat ω s₀) := QD.Lib.RangeOne.isRangeOne_sum_direction S _
  have hHc : Continuous (Hhat ω) :=
    (QD.Lib.BranchRegularity.continuous_hermitianBM (S := S) hω).comp continuous_real_toNNReal
  have hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := by
    intro s hs
    by_cases hr : RR ω s
    · obtain ⟨G, N, B, assign, xQ, -, -, e⟩ := (hrule ω s hs).1 hr
      rw [e]
      exact isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
    · rw [(hrule ω s hs).2 hr]
      exact Matrix.isHermitian_zero
  have hRL : RL ω t := by
    cases side
    · exact hreach
    · exact hreach.1
  have hinit := hRL.1
  have hg₀ := hRL.2.1
  have hstop₀ := (hI M hMI Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord (Hhat ω s₀) (hHh s₀)
    hH₀R hinit (g₀ ω) hg₀).2
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := param_im _ _ _
  have hη0 : 0 < M8.eta ℓ j := mul_pos (pow_pos two_pos _) (Real.rpow_pos_of_pos hℓ0 _)
  have ht1 : t < 1 := htF.trans_lt hsF1
  set h := heightLength (1 - t) (M8.eta ℓ j) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  set w := M4.weightField S (g₀ ω j) with hw
  -- the strict clauses give the column bounds
  have core : ∀ u, s₀ ≤ u → u ≤ sFin → ∀ qm, qStar ≤ qm → ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar (Hhat ω s₀) (g₀ ω) u H qm → ∀ gu : Λ → ℂ,
      IsUpperSolution H S u (M8.param E ℓ j) gu → (∀ x, ‖gu x‖ ≤ R ^ 2) ∧ ∀ y,
        Bnd w (M3.jumpDenominators ℓin (heightLength (1 - u) 0) qStar) qStar (2 * R ^ 2) 1
          (heightLength (1 - u) (M8.eta ℓ j) ^ 2 * (g₀ ω j y).im) (shiftedResolvent H S u (M8.param E ℓ j) gu) y := by
    intro u hu0 hu1 qm hqm H hH hstop gu hgu
    have hbc := hB M hMB Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord (Hhat ω s₀) (hHh s₀)
      hH₀R hinit (g₀ ω) hg₀ u hu0 hu1 qm H hH hstop j hj gu hgu
    refine ⟨fun x => ?_, fun y => bnd_of_strict hWard hc0 hc12 (lt_min ha (by norm_num))
      ((min_le_right _ _).trans (le_max_right _ _)) (max_lt hb two_pos) hcube hc hdeg hM1' h28 hLℓ hj
      (QD.Lib.M8Shared.eta_le_one hℓ1 h28 hj) (QD.Lib.M8Shared.param_re_mem hE hsF1.le j) hqpol1 hcard (by omega) hqm
      hu0 hu1 (hHh s₀) hH (hg₀ j hj) hstop hgu hbc.1 y⟩
    rw [hgu.2.1.2 x]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM1' _ x).trans (hbc.2.1.1 x x)
  obtain ⟨-, hw0, hwR⟩ := basic_weight hc' hdeg hM1' hR0 (g₀ := g₀ ω j)
    (G₀ := shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)) (fun x => (hg₀ j hj).2.1.2 x)
    (R := R) (by
      obtain ⟨g₁, hg₁, -⟩ := hstop₀ j hj
      have hs0F : s₀ ≤ sFin := hs0t.trans htF
      have hbc := hB M hMB Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord (Hhat ω s₀) (hHh s₀)
        hH₀R hinit (g₀ ω) hg₀ s₀ le_rfl hs0F _ (Hhat ω s₀) (hHh s₀) hstop₀ j hj g₁ hg₁
      exact fun x => ⟨(hbc.1.2.2 x).1, (hbc.1.2.2 x).2.1⟩)
  have him : ∀ y, R⁻¹ ≤ (g₀ ω j y).im := (basic_weight hc' hdeg hM1' hR0 (g₀ := g₀ ω j)
    (G₀ := shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)) (fun x => (hg₀ j hj).2.1.2 x)
    (R := R) (by
      obtain ⟨g₁, hg₁, -⟩ := hstop₀ j hj
      have hs0F : s₀ ≤ sFin := hs0t.trans htF
      have hbc := hB M hMB Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord (Hhat ω s₀) (hHh s₀)
        hH₀R hinit (g₀ ω) hg₀ s₀ le_rfl hs0F _ (Hhat ω s₀) (hHh s₀) hstop₀ j hj g₁ hg₁
      exact fun x => ⟨(hbc.1.2.2 x).1, (hbc.1.2.2 x).2.1⟩)).1
  have hV : ∀ y, 0 ≤ h ^ 2 * (g₀ ω j y).im := fun y =>
    mul_nonneg (sq_nonneg _) ((inv_nonneg.2 hR0).trans (him y))
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  -- the column bounds at the reached time-side
  have hbnd : ∀ y, Bnd w (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar) qStar (5 * R ^ 2) 3
      (h ^ 2 * (g₀ ω j y).im) (shiftedResolvent (Hside ω t side) S t (M8.param E ℓ j) g) y := by
    intro y
    have hK : 2 * R ^ 2 ≤ 5 * R ^ 2 := by linarith
    have hA : (1 : ℝ) ≤ 3 := by norm_num
    cases side
    · change IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) S t (M8.param E ℓ j) g at hg
      change Bnd _ _ _ _ _ _ (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) S t
        (M8.param E ℓ j) g) y
      refine bnd_mono ?_ hK hA (hV y)
      rcases hs0t.eq_or_lt with hts | hts
      · subst hts
        have e : M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s₀ = Hhat ω s₀ :=
          comparisonPathLeft_startTime hL1 hLℓ.le
        rw [e] at hg ⊢
        exact (core s₀ le_rfl htF _ (Nat.le_add_right _ _) (Hhat ω s₀) (hHh s₀) hstop₀ g hg).2 y
      · have hlim := bnd_left_limit hc' hdeg hM1' (w := w) (L := ℓin) (K := 2 * R ^ 2) (A := 1) (R := R ^ 2)
          (s₀ := s₀) (t := t) (m := (g₀ ω j y).im) hL0 (q := qStar) (z := M8.param E ℓ j) (hzim ▸ hη0) hs00 hts ht1
          (sq_nonneg R) (H := M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω))
          (isHermitian_comparisonPathLeft hL1 hHh hY t) (tendsto_comparisonPathLeft hL1 hHc t) hg y (by
            intro u hu0 hu1
            have hstop := (hRL.2.2 u hu0 hu1).1
            obtain ⟨gu, hgu, -⟩ := hstop j hj
            have hcu := core u hu0 (hu1.le.trans htF) _ (Nat.le_add_right _ _) _
              (isHermitian_comparisonPathLeft hL1 hHh hY u) hstop gu hgu
            exact ⟨gu, hgu, hcu.1, hzim ▸ hcu.2 y⟩)
        rwa [hzim] at hlim
    · change IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) S t (M8.param E ℓ j) g at hg
      change Bnd _ _ _ _ _ _ (shiftedResolvent (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) S t
        (M8.param E ℓ j) g) y
      have hstopl := hreach.2
      have hHl := isHermitian_comparisonPathLeft hL1 hHh hY (ℓ := ℓ) t
      by_cases hct : M8.IsCorrectionTime ℓ ℓin t
      swap
      · rw [comparisonPath_of_not hL1 hct] at hg ⊢
        exact bnd_mono ((core t hs0t htF _ (Nat.le_add_right _ _) _ hHl hstopl g hg).2 y) hK hA (hV y)
      obtain ⟨G, N, B, assign, xQ, hG, hbox, hYt⟩ := (hrule ω t hct).1 hreach
      choose! gs hgs using hG
      have hdrift := hlaw.2.2.2.1
      have hjump := hJ M hMJ Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs c hc hdeg 𝒢 hgrid hord (Hhat ω s₀) (hHh s₀)
        hH₀R hinit (g₀ ω) hg₀ t hct hs0t htF _ hHl hstopl G gs hgs
        (M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin t) t)
        (isHermitian_driftIncrement (fun u => (hdrift u ω).1) _ _)
        (isRangeOne_driftIncrement (fun u => (hdrift u ω).2) _ _) N B assign xQ hbox j hj 1 zero_le_one le_rfl
      have hpath : M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t
          = M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t + ((1 : ℝ) : ℂ) • Ytilde ω t := by
        rw [Complex.ofReal_one, one_smul]
        exact comparisonPath_of_isCorrectionTime hL1 hct
      have hYt' := hYt
      simp only [ℓin] at hYt'
      rw [← hYt'] at hjump
      have hg' := hg
      rw [hpath] at hg'
      have hd := hjump.1 g hg'
      beta_reduce at hd
      rw [← hpath] at hd
      set Gr := shiftedResolvent (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) S t (M8.param E ℓ j) g with hGr
      have hqm : qStar ≤ M8.qMax qStar (M8.correctionsFrom ℓ ℓin t) - 3 := by
        have h1 := one_le_correctionsFrom hL1 hct
        unfold M8.qMax
        omega
      have hmem : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qStar →
          k ∈ M8.ordersUpTo (M8.qMax qStar (M8.correctionsFrom ℓ ℓin t) - 3) := by
        intro k hk
        rw [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_), hk.trans hqm⟩
        exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hk.trans hqm)
      set δ := ℓin ^ (-1000 : ℝ) * h with hδ
      have hproj : ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qStar →
          ‖orbDisplaceNorm (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar) k (Gr - G j) * siteProj M y‖ ≤ δ ∧
          ‖siteProj M y * orbDisplaceNorm (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar) k (Gr - G j)‖ ≤ δ := by
        intro k hk
        have h1 := (hd.1 k (hmem k hk)).2.2 y
        rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h1
        exact ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans h1, (le_add_of_nonneg_right (norm_nonneg _)).trans h1⟩
      have h0 : orbDisplaceNorm (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar) 0 (Gr - G j) = Gr - G j := by
        ext p r
        simp [orbDisplaceNorm, orbDisplace, displacementMonomial, multiIndexAbs, M3.jumpDenominators]
      have hD := hproj 0 (by simp [multiIndexAbs])
      rw [h0] at hD
      have hsmall : 2 * R * δ ^ 2 ≤ h ^ 2 * (g₀ ω j y).im := by
        have h1 : (ℓin ^ (-1000 : ℝ)) ^ 2 ≤ ℓin ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) := by
          rw [← Real.rpow_mul_natCast hL0.le]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have h2 : 2 * R ^ 2 * (ℓin ^ (-1000 : ℝ)) ^ 2 ≤ 1 := by
          have h3 : R ^ 2 * (ℓin ^ (-1000 : ℝ)) ^ 2 ≤ smallness ℓin := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          linarith
        have h4 : 2 * R * (ℓin ^ (-1000 : ℝ)) ^ 2 ≤ R⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
          exact le_of_eq_of_le (by ring) h2
        calc 2 * R * δ ^ 2 = h ^ 2 * (2 * R * (ℓin ^ (-1000 : ℝ)) ^ 2) := by rw [hδ]; ring
          _ ≤ h ^ 2 * (g₀ ω j y).im := mul_le_mul_of_nonneg_left (h4.trans (him y)) (sq_nonneg _)
      have hbl := (core t hs0t htF _ (Nat.le_add_right _ _) _ hHl hstopl (gs j) (hgs j hj).1).2 y
      rw [← (hgs j hj).2] at hbl
      have := bnd_add hM1' hR0 hw0 hwR hbl hD (fun i => hproj _ (multiIndexAbs_single i qStar).le) hsmall
      rw [add_sub_cancel] at this
      exact bnd_mono this (by linarith) (by norm_num) (hV y)
  -- the interpolation
  intro G h' G' hG' k hk0 hkq y
  have hfarB : ∀ B ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      ∑ x ∈ Finset.univ.filter (fun x : Λ => heightLength (1 - t) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))
        < (supDist x.1 y.1 : ℝ)), w x * (twoRes B Bᴴ x y).re ≤ smallness ℓin * (h ^ 2 * (g₀ ω j y).im) := by
    intro B hB'
    set far := Finset.univ.filter (fun x : Λ => heightLength (1 - t) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))
      < (supDist x.1 y.1 : ℝ)) with hfardef
    set p := ℓin ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) with hp
    have hp0 : 0 ≤ p := Real.rpow_nonneg hL0.le _
    have hX : ∑ x ∈ far, (twoRes B Bᴴ x y).re ≤ h ^ 2 * p := by
      have h2 : 0 < h ^ 2 := pow_pos hh0 2
      rcases hB' with rfl | hB'
      · have h1 := (hfar y).2
        exact (inv_mul_le_iff₀ h2).1 h1
      · rw [Set.mem_singleton_iff] at hB'
        rw [hB']
        have h1 := (hfar y).1
        refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => (re_twoRes_swap G x y).symm) ?_
        exact (inv_mul_le_iff₀ h2).1 h1
    have hRV : h ^ 2 ≤ R * (h ^ 2 * (g₀ ω j y).im) := by
      have h1 : 1 ≤ R * (g₀ ω j y).im := by
        have := mul_le_mul_of_nonneg_left (him y) hR0
        rwa [mul_inv_cancel₀ (by linarith : R ≠ 0)] at this
      calc h ^ 2 = h ^ 2 * 1 := (mul_one _).symm
        _ ≤ h ^ 2 * (R * (g₀ ω j y).im) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = R * (h ^ 2 * (g₀ ω j y).im) := by ring
    calc ∑ x ∈ far, w x * (twoRes B Bᴴ x y).re ≤ ∑ x ∈ far, R * (twoRes B Bᴴ x y).re :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hwR x) (QD.Lib.re_twoRes_nonneg _ _ _)
      _ = R * ∑ x ∈ far, (twoRes B Bᴴ x y).re := (Finset.mul_sum _ _ _).symm
      _ ≤ R * (h ^ 2 * p) := mul_le_mul_of_nonneg_left hX hR0
      _ ≤ R * (R * (h ^ 2 * (g₀ ω j y).im) * p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRV hp0) hR0
      _ = smallness ℓin * (h ^ 2 * (g₀ ω j y).im) := by
          rw [smallness, ← hR, ← hp]
          ring
  have hres := o11_of_bnd hw0 hL1 (ht := heightLength (1 - t) 0) (Real.rpow_pos_of_pos (by linarith) _) (q := qStar)
    (hV y) (K := 5 * R ^ 2) (A := 3) (by positivity) (by norm_num) hsm0 (hsm1.trans (by norm_num)) (θ := θ)
    (le_of_eq_of_le (by rw [smallness, ← hR]; ring) hsm) (hbnd y) hfarB G' hG' k hk0 hkq
  exact hres.trans_eq (mul_assoc θ (h ^ 2) _).symm

end QD.M8O11Claim
