module

public import QD.Statements.M11.PHomog
public import QD.Statements.M12.M12rangeClaim
public import QD.Statements.M12.PResponse
public import QD.Proofs.PLimit.Observe
public import QD.Lib.LengthLarge
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.M9CellsShared

/-!
# Proposition 17.2: the facts at one `M` and one ratio `B`

The inputs `M12rangeClaim`, Proposition 16.1 and Proposition 17.1 with their common parameter prefix, turned into the facts at
one
large `M` which the deterministic argument of the proof of Proposition 17.2 uses: existence and range of `(a_J, ρ_J)`, and
the closeness of the observations to the predictions `Φ_{R,v}(ρ_J, a_J)` outside an event of probability `≤ C r^{-1}`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ContDiff ComplexConjugate NNReal ENNReal

namespace QD.PLimit

/-- A conclusion `Q p` under the parameter prefix of Theorem 3.3 restricted to the L1 block. -/
def L1 (Q : M9.Params → Prop) : Prop :=
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m → Q p

lemma L1.and {Q Q' : M9.Params → Prop} (h : L1 Q) (h' : L1 Q') : L1 fun p => Q p ∧ Q' p := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  obtain ⟨ν', γ', hν', hγ', C', q', m', k'⟩ := h'
  refine ⟨min ν ν', min γ γ', lt_min hν hν', lt_min hγ hγ', fun x y z => max (C x y z) (C' x y z),
    fun t => max (q t) (q' t), fun t => max (m t) (m' t),
    fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ?_⟩
  exact ⟨k p hp h1 h2 h3 h4 (hpν.trans (min_le_left _ _)) (hpγ.trans (min_le_left _ _)) Cemp
      ((le_max_left _ _).trans hC) ((le_max_left _ _).trans hq) hqm ((le_max_left _ _).trans hm),
    k' p hp h1 h2 h3 h4 (hpν.trans (min_le_right _ _)) (hpγ.trans (min_le_right _ _)) Cemp
      ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hq) hqm ((le_max_right _ _).trans hm)⟩

lemma L1.mono {Q Q' : M9.Params → Prop} (h : L1 Q) (hQ : ∀ p : M9.Params, p.Admissible → (∃ k : ℕ, p.qStar = k) → Q p → Q' p) :
    L1 Q' := by
  obtain ⟨ν, γ, hν, hγ, C, q, m, k⟩ := h
  exact ⟨ν, γ, hν, hγ, C, q, m, fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq' hqm hm =>
    hQ p hp h1 (k p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq' hqm hm)⟩

/-- The facts at one `M` and one ratio `B`: the existence and range of `(a_J, ρ_J)` (Proposition 16.1, `M12rangeClaim`), the
first line of
(17.4) at the seven packets outside an event of probability `≤ C_d r^{-1}` (Proposition 17.1), and "`M` large". -/
structure Facts (cstar lo hi : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) (μ : Measure Cond) (M : ℕ) (B Cr c Cd : ℝ) :
    Prop where
  two_le_B : 2 ≤ B
  two_le : 2 ≤ lengthJ M B 0
  prob_small : 2 * Cd < lengthJ M B 0
  halving : 2 ≤ lengthJ M B 0 ^ c
  range : ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (sol : UpperSolMap M),
    IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
    (∃ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A) ∧
      ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        InCoeffRange cstar (massJ (inputLaw μ) sol E (lengthJ M B j)) A
  obs : ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (r : ℝ) (a₀ : Site), lengthJ M B j ^ (200 : ℝ) ≤ r →
    r ≤ lengthJ M B j ^ (200 * B) → IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊) →
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
    ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
    (∀ w, 0 ≤ quadForm A w) → 0 < massJ (inputLaw μ) sol E (lengthJ M B j) → 0 < vStarReal E →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (cr : Ω → Cond),
      IsBrownianFamily P ℱ W → Measurable[ℱ 0] cr → P.map cr = μ →
      ∃ bad : Set Ω, P bad ≤ ENNReal.ofReal (Cd * r ^ (-1 : ℝ)) ∧ ∀ w, w ∉ bad → ∀ k : Fin 7,
        ‖obs (hermitianBM (walkMatrix (cr w) (cube a₀ ⌈r ^ 4⌉₊)) W 1 w) r f₀ R E k -
          (packetAverage (vStarReal E) f₀ R (massJ (inputLaw μ) sol E (lengthJ M B j)) A (packetFrequency k) : ℂ)‖ ≤
          Cr * lengthJ M B j ^ (-c)

/-- `M12rangeClaim`, Proposition 16.1 and Proposition 17.1 give the facts at every large `M`. -/
lemma L1_facts (hRange : QD.M12rangeClaim.Stmt) (hHom : QD.PHomog.Stmt) (hResp : QD.PResponse.Stmt) {cstar lo hi : ℝ}
    (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hlo : -2 < lo) (hle : lo ≤ hi) (hhi : hi < 2)
    {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) {R : ℝ}
    (hR : 0 < R) :
    L1 fun p => ∀ (μ : Measure Cond) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
      ∃ Cr c Cd : ℝ, 0 ≤ Cr ∧ 0 < c ∧ 0 ≤ Cd ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → Facts cstar lo hi f₀ R μ M p.B Cr c Cd := by
  have h1 : L1 _ := (hRange cstar hc0 hc12 lo hi hlo hle hhi).2
  have h2 : L1 _ := hHom cstar hc0 hc12 lo hi hlo hle hhi
  have h3 : L1 _ := hResp cstar hc0 hc12 lo hi hlo hle hhi
  apply L1.mono ((h1.and h2).and h3)
  intro p hp hq hQ
  obtain ⟨⟨kR, kH⟩, kP⟩ := hQ
  intro μ Rdep hμ
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hq).2.2.2.1
  have hB1 : 1 ≤ p.B := one_le_two.trans hB
  obtain ⟨M1, eR⟩ := kR μ Rdep hμ
  obtain ⟨_CH, kH⟩ := kH
  obtain ⟨M2, eH⟩ := kH Rdep
  obtain ⟨c, hc, ν, hν, kP⟩ := kP μ Rdep hμ
  obtain ⟨Cr, kP⟩ := kP ν hν le_rfl
  obtain ⟨M3, Cd, eP⟩ := kP 0 1 one_pos
  have hJtest : ∀ᶠ J : ℝ in atTop, ∀ k : Fin 7,
      IsTestFunctionWithin (J ^ ν) (wavePacket f₀ (packetFrequency k) R) ∧
        IsTestFunctionWithin (J ^ ν) (fun x => star (wavePacket f₀ (packetFrequency k) R x)) :=
    (tendsto_rpow_atTop hν).eventually (eventually_tests hf hs hR)
  have hJbig : ∀ᶠ J : ℝ in atTop, 2 ≤ J ∧ 2 * max Cd 0 < J ∧ 2 ≤ J ^ c :=
    (eventually_ge_atTop 2).and ((eventually_gt_atTop _).and ((tendsto_rpow_atTop hc).eventually_ge_atTop 2))
  obtain ⟨M4, eJ⟩ := eventually_atTop.1 (QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (hJtest.and hJbig))
  refine ⟨max Cr 0, c, max Cd 0, le_max_right _ _, hc, le_max_right _ _, max (max M1 M2) (max M3 M4), fun M hM => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : M3 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM4 : M4 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨-, h20, h2d, h2c⟩ := eJ M hM4 0
  refine ⟨hB, h20, h2d, h2c, fun E hE j sol hsol => ?_, ?_⟩
  · refine ⟨?_, fun A hA => eR M hM1 E hE j sol hsol A hA⟩
    exact (eH μ hμ M hM2 E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hE) j sol hsol).2.1
  intro E hE j r a₀ hr1 hr2 hcent sol hsol A hA hpsd hρ hv Ω mΩ P ℱ W cr hW hcr hmap
  obtain ⟨htest, hJ2, -, -⟩ := eJ M hM4 j
  have hJ1 : 1 ≤ lengthJ M p.B j := one_le_two.trans hJ2
  have hr0 : 0 < r := (Real.rpow_pos_of_pos (one_pos.trans_le hJ1) _).trans_le hr1
  have h := eP M hM3 E hE j r a₀ hr1 hr2 hcent sol hsol A hA ∅
    (by rw [Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg hr0.le _)
    (fun zz hzz => absurd hzz (Finset.notMem_empty zz)) Ω mΩ P ℱ W cr hW hcr hmap
  refine ⟨_, h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _))), fun w hw k => ?_⟩
  obtain ⟨⟨g, hg⟩, hall⟩ := not_not.1 hw
  refine norm_obs_sub_packetAverage_le hJ1 hr0 hν.le hf hs hR hpsd hρ hv htest _
    (fun z₁ z₂ hpair him f₁ f₂ hf₁ hf₂ u hu => ?_) k
  have key := (((hall g hg).1 z₁ z₂ (Or.inl (Or.inl hpair)) f₁ f₂ hf₁ hf₂).1 (Or.inl hpair) u
    (by rwa [ite_eq_left him])).1
  exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (zero_le_one.trans hJ1) _))

end QD.PLimit
