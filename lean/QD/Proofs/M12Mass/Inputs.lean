module

public import QD.Proofs.M12Mass.Det
public import QD.Proofs.M12Mass.Shift
public import QD.Statements.M9.Endnorm
public import QD.Statements.M9.Induction
public import QD.Statements.M7.Longprofile
public import QD.Statements.M10.PCut
public import QD.Statements.M10.PPositivity
public import QD.Statements.M10.ManycentersClaim
public import QD.Lib.LengthLarge
public import QD.Lib.GridDiameter
public import QD.Lib.GoodInitial
public import QD.Lib.InitialParams
public import QD.Lib.LongRun
public import QD.Lib.M9CellsShared

/-!
# Lemma 17.5: the input statements as events at one conductance field

Theorem 3.3 and Lemma 14.2 (the regular estimates), Proposition 11.6 (the flow to time one),
Proposition 15.1, `ManycentersClaim` (the boundary comparison) and Proposition 15.3 (the second moment), each at one Brownian
family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate NNReal ENNReal

namespace QD.M12Mass

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The parameter `E + iη_J`, `η_J = J^{-12}`. -/
noncomputable def par12 (E J : ℝ) : ℂ := (E : ℂ) + ((J ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I

lemma par12_im (E J : ℝ) : (par12 E J).im = J ^ (-12 : ℝ) := by
  rw [par12, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma par12_re (E J : ℝ) : (par12 E J).re = E := by
  rw [par12, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re]

/-- **The regular estimates and the inverse trace Jacobian** (Theorem 3.3, Lemma 14.2). -/
lemma regular_event (hEN : QD.Endnorm.Stmt) (hInd : QD.Induction.Stmt) {lo hi cstar : ℝ} (hlo : -2 < lo) (hle : lo ≤ hi)
    (hhi : hi < 2) (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) :
    ∃ Cpr : ℝ, 1 ≤ Cpr ∧ ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ CG : ℝ, 1 ≤ CG ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (j n : ℕ) (Λ : Finset Site) [Nonempty Λ] (E : ℝ) (𝒢 : Finpartition Λ),
      let J := lengthJ M p.B j
      let S := walkMatrix c Λ
      IsCubeOfSide Λ n → J ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ J ^ (p.B ^ 3) → E ∈ Set.Icc lo hi → IsGridOfLevel (ellOf J) Λ 𝒢 →
      ∃ bad : Set Ω, P bad ≤ ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))) ∧
      ∃ aerr eerr : ℝ, aerr ≤ (M : ℝ) ^ (-(0.45 : ℝ)) ∧ ∀ ω ∉ bad,
        let H := hermitianBM S W (timeOf J).toNNReal ω
        QD.Good S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG J E 𝒢 [par12 E J] aerr eerr H ∧
        ∀ (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ), IsPositiveBranch H S (timeOf J) E g →
          RegularClauses S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG J E 𝒢 aerr eerr H g →
          (∀ z ∈ [par12 E J], IsUpperSolution H S (timeOf J) z (gZ z)) →
          GoodClauses S Cpr p.ν₀ Cemp p.q₀ CG J E 𝒢 [par12 E J] H g gZ →
          normInfInf (traceSolve S (timeOf J) (shiftedResolvent H S (timeOf J) (E : ℂ) g)) < J ^ (0.001 : ℝ) := by
  obtain ⟨Cpr₁, Cb₁, h1⟩ := hEN.2 lo hi hlo hle hhi cstar hc0 hc12
  obtain ⟨Cpr₂, Cb₂, h2⟩ := hInd lo hi hlo hle hhi cstar hc0 hc12
  set Cpr := max (max Cpr₁ Cpr₂) 1 with hCpr
  set Cbulk := max (max Cb₁ Cb₂) 0 with hCbulk
  obtain ⟨ν1, γ1, hν1, hγ1, Ce1, q1, m1, k1⟩ := h1 Cpr Cbulk ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨ν2, γ2, hν2, hγ2, Ce2, q2, m2, k2⟩ := h2 Cpr Cbulk ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨Cpr, le_max_right _ _, min ν1 ν2, min γ1 γ2, lt_min hν1 hν2, lt_min hγ1 hγ2,
    fun x y z => max (Ce1 x y z) (Ce2 x y z), fun t => max (q1 t) (q2 t), fun t => max (m1 t) (m2 t), ?_⟩
  intro p hp hi1 hi2 hi3 hi4 hν hγ Cemp hCemp hq hqm hm
  have k1' := k1 p hp hi1 hi2 hi3 hi4 (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm)
  have k2' := k2 p hp hi1 hi2 hi3 hi4 (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans hCemp) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)
  obtain ⟨CG₀, hCG⟩ := k2'
  set CG := max CG₀ 1 with hCGd
  obtain ⟨D₀min, hD⟩ := hCG CG (le_max_left _ _)
  obtain ⟨Ca, Ce, Mi, hind⟩ := hD (max D₀min 1) (le_max_left _ _)
  obtain ⟨Me, he⟩ := k1' CG
  refine ⟨CG, le_max_right _ _, max Mi Me, fun M hM c hcf hdeg Ω mΩ P ℱ W hW j n Λ _ E 𝒢 => ?_⟩
  intro J S hcube hn90 hnB hE hgrid
  have hJ1 : 1 ≤ J := by
    have hB : 1 ≤ p.B := le_trans one_le_two (QD.Lib.M9CellsShared.parameter_bounds hp hi1).2.2.2.1
    exact (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB j)
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by norm_num)).trans hn90
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have hdat : IsDatumAtLevel (Set.Icc lo hi) M p.B Cbulk j Λ n E 𝒢 [par12 E J] := by
    refine ⟨hcube, ?_, hnB, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc hlo hhi (le_max_right _ _) M j hE, hgrid,
      by simp, J ^ (-12 : ℝ), ?_, ?_, fun z hz => ?_⟩
    · unfold Numbers.minSideExp
      exact hn90
    · have k : (n : ℝ) ^ (-2 : ℝ) ≤ (J ^ (90 : ℝ)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn90 (by norm_num)
      rw [← Real.rpow_mul hJ0.le] at k
      exact k.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    · exact Real.rpow_le_rpow_of_exponent_le hJ1 (by
        unfold Numbers.paramExp
        norm_num)
    · rw [List.mem_singleton.1 hz, par12_im, par12_re, sub_self, abs_zero]
      exact ⟨rfl, Real.rpow_nonneg hJ0.le _⟩
  obtain ⟨hP, ha, -⟩ := hind M ((le_max_left _ _).trans hM) c hcf hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 [par12 E J] hdat
  refine ⟨_, hP.trans (ENNReal.ofReal_le_ofReal ?_), errorBoundA M p.B Ca j, errorBoundE M p.B Ce p.γ₃ j, ?_,
    fun ω hω => ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_right _ _))
  · refine ha.trans_eq ?_
    unfold Numbers.densityBoundExp
    rfl
  have hgood := not_not.1 hω
  refine ⟨hgood, fun g gZ hbr hreg hup hgc => ?_⟩
  obtain ⟨hH, hR1, -⟩ := hgood
  have k := (he M ((le_max_right _ _).trans hM) c hcf hdeg j Λ n E 𝒢 [par12 E J] hdat
    (errorBoundA M p.B Ca j) (errorBoundE M p.B Ce p.γ₃ j) _ g gZ hH hR1 hbr hreg hup hgc).1.2
  unfold traceSolve
  rw [show 1 - timeOf J = tauOf J from sub_sub_cancel 1 _]
  exact k

/-- **The cut of the cube matrix** (Proposition 15.1), at a site of the cube far from its
complement. -/
lemma cut_event (hCut : QD.PCut.Stmt) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ CD : ℝ,
    ∀ {cstar : ℝ}, 0 < cstar → cstar ≤ 1 / 12 → ∀ {cf : Cond}, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ {M : ℕ}, 1 ≤ M → ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      (∀ᵐ ω ∂P, QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω)) ∧
      ∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n →
        ∃ bad : Set Ω, P bad ≤ ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))) ∧ ∀ ω ∉ bad,
          ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
          ∀ (y : Λ) (o : Fin M) (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R → (∀ y' : Site, y' ∉ Λ → R ≤ (supDist y.1 y' : ℝ)) →
            ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y.1 y.1 o o -
                (hermitianBM (walkMatrix cf Λ) W 1 ω -
                  ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ (y, o) (y, o)‖ ≤
              C * (n : ℝ) ^ 4 * cutBound CD n M * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / cutBound CD n M)) := by
  obtain ⟨C, c, hC, hc, CD, h⟩ := hCut
  refine ⟨C, c, hC, hc, CD 1, fun {cstar} hc0 hc12 {cf} hcf hdeg {M} hM Ω mΩ P ℱ W hW => ?_⟩
  obtain ⟨-, hsa, hcut⟩ := h cstar hc0 hc12 cf hcf hdeg M hM Ω mΩ P ℱ W hW
  refine ⟨?_, fun n Λ hn hcube => ?_⟩
  · filter_upwards [hsa] with ω hω
    exact good_of_growth (fun a b => QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W 1 ω a b)
      (fun a b hab => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 ω hab) hω.2
  refine ⟨_, hcut 1 one_pos n Λ hn hcube, fun ω hω Φ hΦ y o E η R hη hη1 hR hfar => ?_⟩
  have key := (not_not.1 hω).2.2 Φ hΦ E η R hη hη1 hR (basisVec y.1 o) fun p hp => by
    have e : p = (y.1, o) := by
      by_contra k
      exact hp (by rw [basisVec, lp.single_apply, Pi.single_apply, ite_eq_right k])
    rw [e]
    exact ⟨y.2, hfar⟩
  have k := entry_of_cut y o key.1
  have hone : ‖(basisVec y.1 o : Hil M)‖ = 1 := by
    rw [basisVec, lp.norm_single (by norm_num)]
    exact norm_one
  rwa [hone, mul_one] at k

/-- **The boundary comparison** (`ManycentersClaim`) at the diagonal blocks of at most `J²` sites.
-/
lemma many_event (hMany : QD.ManycentersClaim.Stmt) {lo hi cstar : ℝ} (hlo : -2 < lo) (hle : lo ≤ hi) (hhi : hi < 2)
    (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) :
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧ ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ (M₀ : ℕ) (CD : ℝ), 0 ≤ CD ∧ ∀ M : ℕ, M₀ ≤ M →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (j : ℕ) (X : Finset Site), let J := lengthJ M p.B j
      (X.card : ℝ) ≤ J ^ (2 : ℝ) →
      ∃ bad : Set Ω, P bad ≤ ENNReal.ofReal (CD * J ^ (-(1 : ℝ))) ∧ ∀ ω ∉ bad, ∀ x ∈ X,
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
        ∀ E ∈ Set.Icc lo hi, ∀ B : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x x B →
          matOpNorm (B - latticeResolventBlock Φ (par12 E J) x x) ≤ C * J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨ν, γ, hν, hγ, Ce, qs, ms, h⟩ := hMany cstar hc0 hc12 ((lo - 2) / 2) lo hi ((hi + 2) / 2) (by linarith)
    (by linarith) hle (by linarith) (by linarith)
  refine ⟨ν, γ, hν, hγ, Ce, qs, ms, fun p hp h1 h2 h3 h4 hνp hγp Cemp hC hq hqm hm => ?_⟩
  obtain ⟨C, _Ccut, _ccut, -, -, hk⟩ := h p hp h1 h2 h3 h4 hνp hγp Cemp hC hq hqm hm
  obtain ⟨M₀, CD, _Cb, key⟩ := hk 2 1 one_pos
  refine ⟨max C 0, le_max_right _ _, M₀, max CD 0, le_max_right _ _, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW j X => ?_⟩
  intro J hX
  have hJ0 : 0 ≤ J := by
    change 0 ≤ lengthJ M p.B j
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  refine ⟨_, (key M hM cf hcf hdeg Ω mΩ P ℱ W hW j X hX).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0 _))), fun ω hω x hx Φ hΦ E hE B hB => ?_⟩
  have k := not_not.1 hω x hx
  have k2 := (k.2 Φ hΦ).2.1 E ⟨by linarith [hE.1], by linarith [hE.2]⟩ x
  exact (k2.2.2.2.1 B hB).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0 _))

/-- **The second moment of the boundary trace** (Proposition 15.3), and the existence of the boundary blocks.
-/
lemma moment_event (hPos : QD.PPositivity.Stmt) {lo hi cstar : ℝ} (hlo : -2 < lo) (hle : lo ≤ hi) (hhi : hi < 2)
    (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) :
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧ ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ (M₀ : ℕ) (Cm : ℝ), 0 ≤ Cm ∧ ∀ M : ℕ, M₀ ≤ M →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      (∀ᵐ ω ∂P, QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω)) → ∀ E ∈ Set.Icc lo hi,
      (∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
        ∀ x : Site, ∃ B, IsBoundaryBlock Φ E x x B) ∧
      ∀ x : Site, ∫⁻ ω, ENNReal.ofReal (bT E (shiftMat x (latticeBM cf W 1 ω)) ^ 2) ∂P ≤ ENNReal.ofReal Cm := by
  obtain ⟨ν, γ, hν, hγ, Ce, qs, ms, h⟩ := hPos cstar hc0 hc12 ((lo - 2) / 2) lo hi ((hi + 2) / 2) (by linarith)
    (by linarith) hle (by linarith) (by linarith)
  refine ⟨ν, γ, hν, hγ, Ce, qs, ms, fun p hp h1 h2 h3 h4 hνp hγp Cemp hC hq hqm hm => ?_⟩
  obtain ⟨⟨M₁, hb⟩, _C', hmom⟩ := h p hp h1 h2 h3 h4 hνp hγp Cemp hC hq hqm hm
  obtain ⟨M₂, Cm, hmm⟩ := hmom 2 one_le_two
  refine ⟨max (max M₁ M₂) 1, max Cm 0, le_max_right _ _, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW hgood E hE => ?_⟩
  have hbd : ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
      ∀ x : Site, ∃ B, IsBoundaryBlock Φ E x x B := by
    filter_upwards [hb M (((le_max_left _ _).trans (le_max_left _ _)).trans hM) cf hcf hdeg Ω mΩ P ℱ W hW] with ω hω Φ hΦ x
    exact ((hω Φ hΦ).1 x E hE).1
  refine ⟨hbd, fun x => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  have hex : ∀ ω, ∃ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
      QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω) → IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Ψ := by
    intro ω
    by_cases g : QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω)
    · obtain ⟨Ψ, hΨ⟩ := g.exists_calculus
      exact ⟨Ψ, fun _ => hΨ⟩
    · exact ⟨fun _ => 0, fun k => absurd k g⟩
  choose Φ hΦ using hex
  have hΦae : ∀ᵐ ω ∂P, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure (Φ ω) := by
    filter_upwards [hgood] with ω hω
    exact hΦ ω hω
  have hF := (hmm M (((le_max_right _ _).trans (le_max_left _ _)).trans hM) cf hcf hdeg Ω mΩ P ℱ W hW Φ hΦae x).1.2
  refine le_trans (lintegral_mono_ae ?_) (hF.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  filter_upwards [hbd, hgood, hΦae] with ω hω g hc
  obtain ⟨B, hB⟩ := hω (Φ ω) hc x
  rw [bT_shift g (good_shiftMat g x) hc hB]
  have hnorm : |(B.trace).im / M| ≤ matOpNorm B := by
    have k := im_tr_div_norm (M := M) hM0 (A := B) (B := 0) (β := matOpNorm B) (by rw [sub_zero])
    simpa using k
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  refine pow_le_pow_left' ?_ 2
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  have ht : Tendsto (fun η : ℝ => ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω)
      ((E : ℂ) + (η : ℂ) * Complex.I) x x))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (matOpNorm B))) := by
    have k := (ENNReal.tendsto_ofReal (Tendsto.norm hB))
    simpa only [QD.Lib.BranchRegularity.matOpNorm_eq_norm] using k
  refine le_of_tendsto ht ?_
  have hpos : (0 : ℝ) < Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) := Real.exp_pos _
  filter_upwards [Ioc_mem_nhdsGT hpos] with η hη
  refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) E hE)
  refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) η hη)
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))

end QD.M12Mass
