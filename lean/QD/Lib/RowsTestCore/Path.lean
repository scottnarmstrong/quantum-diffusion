module

public import QD.Lib.RowsTestCore.Local
public import QD.Lib.RowsTestCore.Unit
public import QD.Lib.RowsTestCore.ImG
public import QD.Lib.RowsTestCore.TestFn
public import QD.Lib.RowsTestCore.Sizes
public import QD.Statements.M13.RowsRow
public import QD.Statements.M13.RowsEvolution
public import QD.Statements.M13.RowsLastIntervalClaim
public import QD.Lib.AdmissibleLength
public import QD.Lib.CubeBox

/-!
# Lemma 18.6, Steps 1–2 on the event of §18: the drift and variance bounds at the net inputs

`path_bounds`: from Lemma 18.4, Lemma 18.5 (2), x.rows-last-interval and Lemma 5.7, on the event of §18 for a path
`H_s`, at every prescribed pair, listed test, sites `x₀, y` and Euclidean unit inputs `v₂, v₁ ∈ ℂ^M` placed there: `s_J < s_b < 1`
and on `[s_b, 1]` the drift of `Y_s f̃_s` is at most `driftBd` and its variance density at most `varBd`, explicit in
`C, r, J, ν₀, ν₁, ν₂, η` (proof of Lemma 18.6; the inputs are rescaled to `U = 1` for Lemma 18.4, `U ≤ R + 1` by the crude
bounds).
-/

public section

open scoped Matrix NNReal ComplexOrder

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair signedRes)
open QD.Lib.DiagonalForms (atSite)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bound `(R + J^{-1/4})/η` on the absolute row and column sums of `X̄₁`. -/
@[expose] noncomputable def aBd (J ν₀ η : ℝ) : ℝ := (J ^ ν₀ + J ^ (-(1 / 4 : ℝ))) / η

/-- The factor `1 + τ_b a` of the norms of the adapted test. -/
@[expose] noncomputable def factorQ (r J ν₀ ν₂ η : ℝ) : ℝ := 1 + lastTau r J ν₂ η * aBd J ν₀ η

/-- The bound `K (2rK + 1)^{3/2}` on `‖f_r‖₂`. -/
@[expose] noncomputable def fl2 (r K : ℝ) : ℝ := √(K ^ 2 * (2 * (r * K) + 1) ^ 3)

/-- The bound on the drift on the last interval. -/
@[expose] noncomputable def driftBd (C r J ν₀ ν₁ ν₂ η : ℝ) : ℝ :=
  (J ^ ν₀ + 1) * (C * √(hEta η)) * ((C * lastLength r J ν₂ ^ (-0.1 : ℝ) * hEta η ^ 2) *
      (fl2 r (J ^ ν₁) * factorQ r J ν₀ ν₂ η)) +
    C * hEta η ^ (3.7 : ℝ) * (J ^ ν₁ * factorQ r J ν₀ ν₂ η)

/-- The bound on the variance density on the last interval. -/
@[expose] noncomputable def varBd (C r J ν₀ ν₁ ν₂ η : ℝ) : ℝ :=
  C * hEta η ^ (2.8 : ℝ) * (fl2 r (J ^ ν₁) * factorQ r J ν₀ ν₂ η) ^ 2

/-- The data of a prescribed pair at net inputs `v₂` at `x₀` and `v₁` at `y`, for the test `f`. -/
@[expose] noncomputable def netPair (S : Matrix Λ Λ ℝ) (r : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ y : Λ) (v₂ v₁ : Fin M → ℂ)
    (sb : ℝ≥0) : Pair Λ M :=
  ⟨S, atSite x₀ v₂, atSite y v₁, fun x => ((sampleScaled r f x.1 : ℝ) : ℂ), sb⟩

/-- The conclusion of `path_bounds` for one prescribed pair. -/
@[expose] def PairBounds (C r J ν₀ ν₁ ν₂ η : ℝ) (sJ : ℝ) (D : Pair Λ M) (G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  sJ < lastTime r J ν₂ η ∧ lastTime r J ν₂ η < 1 ∧
    (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → ‖D.drift G₂ G₁ s‖ ≤ driftBd C r J ν₀ ν₁ ν₂ η) ∧
    (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → D.var G₂ G₁ s ≤ varBd C r J ν₀ ν₁ ν₂ η)

/-- **The drift and variance bounds at the net inputs on the event of §18**, in the order of constants of the target. -/
@[expose] def PathBounds : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ cD ν ν₁ ν₂ : ℝ, 0 < cD → 0 < ν → RowExponents cD ν ν₁ ν₂ →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 1 ≤ C ∧ 0 < μ₁ ∧ 1 ≤ M₀ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
    (∀ e ∈ 𝓛, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ lengthJ M p.B j ^ ν₁ →
      (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ∈ Ta) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
  ∀ e ∈ 𝓛, 0 < e.2.1 → lengthJ M p.B j ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ lengthJ M p.B j ^ ν₁ →
  ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * lengthJ M p.B j ^ ν₁ → ∀ up₁ up₂ : Bool,
  ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      tsupport f ⊆ Metric.closedBall 0 (lengthJ M p.B j ^ ν₁) ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M p.B j ^ ν₁) →
  ∀ (x₀ y : Λ) (v₂ v₁ : Fin M → ℂ), ∑ o, ‖v₂ o‖ ^ 2 = 1 → ∑ o, ‖v₁ o‖ ^ 2 = 1 →
    PairBounds C r (lengthJ M p.B j) p.ν₀ ν₁ ν₂ e.2.1 (timeOf (lengthJ M p.B j))
      (netPair (walkMatrix c Λ) r f x₀ y v₂ v₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
      (rawG (walkMatrix c Λ) Hs z₂ up₂) (rawG (walkMatrix c Λ) Hs z₁ up₁)

theorem path_bounds (hMaj : QD.M1Majorization.Stmt) (hEv : QD.RowsEvolution.Stmt) (hRow : QD.RowsRow.Stmt)
    (hLI : QD.RowsLastIntervalClaim.Stmt) : PathBounds := by
  intro cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨νR, γR, hνR, hγR, CeR, qR, mR, HR⟩ := hRow cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨νE, γE, hνE, hγE, CeE, qE, mE, HE⟩ := hEv.2 cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨νL, γL, hνL, hγL, CeL, qL, mL, HL⟩ := hLI cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨min (min νR νE) νL, min (min γR γE) γL, lt_min (lt_min hνR hνE) hνL, lt_min (lt_min hγR hγE) hγL,
    fun x y z => max (max (CeR x y z) (CeE x y z)) (CeL x y z), fun x => max (max (qR x) (qE x)) (qL x),
    fun x => max (max (mR x) (mE x)) (mL x), ?_⟩
  intro p hp hqs hm hq0 hqm hν0 hγ2 Cemp hCe hqS hqm' hm0 cD ν ν₁ ν₂ hcD hν hRE a b ha hab hb κ hκ1 hκ2 hκ3 hκ4
  have hν0' := le_min_iff.1 hν0
  have hν0'' := le_min_iff.1 hν0'.1
  have hγ2' := le_min_iff.1 hγ2
  have hγ2'' := le_min_iff.1 hγ2'.1
  have hCe' := max_le_iff.1 hCe
  have hCe'' := max_le_iff.1 hCe'.1
  have hqS' := max_le_iff.1 hqS
  have hqS'' := max_le_iff.1 hqS'.1
  have hm0' := max_le_iff.1 hm0
  have hm0'' := max_le_iff.1 hm0'.1
  obtain ⟨CR, μR, MR, hCR, hμR, FR⟩ := HR p hp hqs hm hq0 hqm hν0''.1 hγ2''.1 Cemp hCe''.1 hqS''.1 hqm' hm0''.1 a b ha
    hab hb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨CE, μE, ME, hCE, hμE, FE⟩ := HE p hp hqs hm hq0 hqm hν0''.2 hγ2''.2 Cemp hCe''.2 hqS''.2 hqm' hm0''.2 a b ha
    hab hb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨CL, μL, ML, hCL, hμL, FL⟩ := HL p hp hqs hm hq0 hqm hν0'.2 hγ2'.2 Cemp hCe'.2 hqS'.2 hqm' hm0'.2 cD ν ν₁ ν₂
    hcD hν hRE a b ha hab hb κ hκ1 hκ2 hκ3 hκ4
  refine ⟨max (max (max CR CE) CL) 1, min (min μR μE) μL, max (max (max MR ME) ML) 1, le_max_right _ _,
    lt_min (lt_min hμR hμE) hμL, le_max_right _ _, ?_⟩
  intro μ hμ hμ1 M hM c hc hdeg j r hlev Λ _ hΛ 𝒢 E hE 𝓛 Ta h0 hent hTa Hs hHs hEvt e he hη hlo hhi z₁ hz₁ z₂ hz₂
    hre up₁ up₂ f hf x₀ y v₂ v₁ hv₂ hv₁
  -- constants and sizes
  have hCR' : CR ≤ max (max (max CR CE) CL) 1 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCE' : CE ≤ max (max (max CR CE) CL) 1 := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCL' : CL ≤ max (max (max CR CE) CL) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hC0 : 0 ≤ max (max (max CR CE) CL) 1 := zero_le_one.trans (le_max_right _ _)
  have hμa := le_min_iff.1 hμ1
  have hμb := le_min_iff.1 hμa.1
  have hMa := max_le_iff.1 hM
  have hMb := max_le_iff.1 hMa.1
  have hMc := max_le_iff.1 hMb.1
  have hM1 : 0 < M := hMa.2
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hJ : 1 ≤ lengthJ M p.B j := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  have hJ0 : 0 < lengthJ M p.B j := zero_lt_one.trans_le hJ
  obtain ⟨hν₂0, hν₂1, hν₁0, -, hν₁1, -⟩ := hRE
  have hν₂s : ν₂ < 0.001 := lt_of_lt_of_le hν₂1 (min_le_right _ _)
  have hrJ : lengthJ M p.B j ^ (200 : ℝ) ≤ r := hlev.1
  have hJr : lengthJ M p.B j ≤ r :=
    (le_of_eq (Real.rpow_one _).symm).trans ((Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)).trans hrJ)
  have hr0 : 0 < r := hJ0.trans_le hJr
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ (Nat.ceil_pos.2 (pow_pos hr0 4))
  have hU : ∀ z ∈ e.2.2, z.im = e.2.1 := by
    rcases (hent e he).2 with ⟨h, -⟩ | ⟨-, -, hzU, -⟩
    · exact absurd h hη.ne'
    · exact fun z hz => (hzU z hz).1
  have hUpos : ∀ z ∈ e.2.2, 0 < z.im := fun z hz => (hU z hz).symm ▸ hη
  have htJ := coe_timeOf hJ
  -- the last interval (x.rows-last-interval)
  obtain ⟨hsJlt, hlt1, hLIs⟩ := FL μ hμ hμa.2 M hMb.2 c hc hdeg j r hlev Λ hΛ 𝒢 E hE 𝓛 Ta h0 hent Hs hHs hEvt e he hη
    hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ (hTa e he hη hhi)
  rw [htJ] at hsJlt
  have hlast0 : 0 < lastTime r (lengthJ M p.B j) ν₂ e.2.1 := by
    have : 0 ≤ timeOf (lengthJ M p.B j) := htJ ▸ NNReal.coe_nonneg _
    linarith
  obtain ⟨hτb, hτb0⟩ := one_sub_sb hlast0 hlt1
  have hsbR : (((lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal : ℝ≥0) : ℝ) = lastTime r (lengthJ M p.B j) ν₂ e.2.1 :=
    Real.coe_toNNReal _ hlast0.le
  have hsb1 : (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsbR, NNReal.coe_one]
    exact hlt1.le
  have hsJs : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s →
      (timeOf (lengthJ M p.B j)).toNNReal ≤ s := fun s h1 => by
    rw [← NNReal.coe_le_coe, htJ]
    have : lastTime r (lengthJ M p.B j) ν₂ e.2.1 ≤ s := hsbR ▸ (NNReal.coe_le_coe.2 h1)
    linarith
  have hF : M7.finalTime ⌈r ^ 4⌉₊ e.2.1 = 1 := by simp [M7.finalTime, hη.ne']
  have hsF : ∀ s : ℝ≥0, s ≤ 1 → (s : ℝ) ≤ M7.finalTime ⌈r ^ 4⌉₊ e.2.1 := fun s h2 => by
    rw [hF]; exact_mod_cast h2
  have hgs : ∀ s : ℝ≥0, s ≤ 1 → ∀ z ∈ e.2.2,
      M4.IsStabilityBranch (Hs s) (walkMatrix c Λ) s z (upSel (walkMatrix c Λ) s z (Hs s)) :=
    fun s h2 z hz => Or.inl (upSel_spec hM1 hc' hdeg (hHs s).1 s.coe_nonneg (by exact_mod_cast h2) (hUpos z hz))
  have hh : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 →
      lastLength r (lengthJ M p.B j) ν₂ ≤ heightLength (1 - s) e.2.1 ∧ heightLength (1 - s) e.2.1 ≤ hEta e.2.1 :=
    fun s h1 h2 => height_bounds hr0 hJ0 hη (hsbR ▸ NNReal.coe_le_coe.2 h1) (by exact_mod_cast h2)
  have hJh : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 →
      lengthJ M p.B j ^ 2 ≤ heightLength (1 - s) e.2.1 := fun s h1 h2 => by
    rw [← Real.rpow_two]
    exact (sq_le_lastLength hJ hrJ (by linarith)).trans (hh s h1 h2).1
  have hh0 : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 →
      0 ≤ heightLength (1 - s) e.2.1 := fun s h1 h2 =>
    (lastLength_pos hr0 hJ0).le.trans (hh s h1 h2).1
  have hhn : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 →
      heightLength (1 - s) e.2.1 ≤ (⌈r ^ 4⌉₊ : ℝ) := fun s h1 h2 =>
    (hh s h1 h2).2.trans (hEta_le_side hJ hJr (by linarith) hlo)
  -- the positive branch at `s_J` and the regularized form
  obtain ⟨-, hinitE, -, -, -⟩ := hEvt _ h0
  simp only [ite_true] at hinitE
  obtain ⟨-, -, gE, hgE, hcrE, -⟩ := hinitE
  have hgE' : IsPositiveBranch (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
      (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) E gE := by
    rw [htJ]; exact hgE
  have hcrE' : ∀ x, Matrix.PosSemidef (matImPart (block (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal)
      (walkMatrix c Λ) (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) x x) -
        (((lengthJ M p.B j ^ p.ν₀)⁻¹ : ℝ) : ℂ) • 1) ∧
      Matrix.PosSemidef ((((lengthJ M p.B j ^ p.ν₀ : ℝ)) : ℂ) • 1 - matImPart (block (shiftedResolvent
        (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ) (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ)
          (E : ℂ) gE) x x)) := by
    rw [htJ]; exact hcrE.2.1
  have hR0 : 0 < (lengthJ M p.B j ^ p.ν₀)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hUv : ∀ (x : Λ) (v : Fin M → ℂ), ∑ o, ‖v o‖ ^ 2 = 1 →
      0 < rowForm (lengthJ M p.B j) (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
        (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) (atSite x v) ∧
      rowForm (lengthJ M p.B j) (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
        (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) (atSite x v) ≤ lengthJ M p.B j ^ p.ν₀ + 1 :=
    fun x v hv => by
      obtain ⟨h1, h2⟩ := rowForm_bounds_of_unit hJ (hcrE' x).1 (hcrE' x).2 v hv
      exact ⟨hR0.trans_le h1, h2⟩
  have hsupp : ∀ (x : Λ) (v : Fin M → ℂ) (t : ℝ), ∀ a : Λ × Fin M, a.1 ≠ x → (t • atSite x v) a = 0 :=
    fun x v t a ha => by simp [atSite, ha]
  have hsupp' : ∀ (x : Λ) (v : Fin M → ℂ), ∀ a : Λ × Fin M, a.1 ≠ x → atSite x v a = 0 :=
    fun x v a ha => by simp [atSite, ha]
  -- the row (Lemma 18.4), rescaled to `U = 1`
  have hY : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 →
      √(∑ x, ‖(netPair (walkMatrix c Λ) r f x₀ y v₂ v₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal).Y
        (rawG (walkMatrix c Λ) Hs z₂ up₂) (rawG (walkMatrix c Λ) Hs z₁ up₁) s x‖ ^ 2) ≤
        (lengthJ M p.B j ^ p.ν₀ + 1) * (max (max (max CR CE) CL) 1 * √(hEta e.2.1)) := by
    intro s h1 h2
    obtain ⟨hu₂, hU₂⟩ := hUv x₀ v₂ hv₂
    obtain ⟨hu₁, hU₁⟩ := hUv y v₁ hv₁
    have key := (FR μ hμ hμb.1 M hMc.1 c hc hdeg j r hlev ν₁ hν₁0 Λ hΛ 𝒢 E hE 𝓛 Ta h0 hent Hs hHs hEvt gE hgE' e he hη
      z₁ hz₁ z₂ hz₂ up₁ up₂ s (hsJs s h1) (hsF s h2) (hJh s h1 h2) (hhn s h1 h2) (fun z => upSel (walkMatrix c Λ) s z (Hs s))
      (hgs s h2) x₀ y _ _ (hsupp x₀ v₂ _) (hsupp y v₁ _) (rowForm_rescale hu₁) (rowForm_rescale hu₂)).1
    change √(∑ x, ‖rowVector (rawG (walkMatrix c Λ) Hs z₂ up₂ s) (rawG (walkMatrix c Λ) Hs z₁ up₁ s) (atSite x₀ v₂)
      (atSite y v₁) x‖ ^ 2) ≤ _
    rw [rowVector_rescale _ _ hu₂ hu₁]
    have hsq : √(rowForm (lengthJ M p.B j) (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
        (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) (atSite x₀ v₂)) *
        √(rowForm (lengthJ M p.B j) (shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
        (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) (E : ℂ) gE) (atSite y v₁)) ≤ lengthJ M p.B j ^ p.ν₀ + 1 := by
      rw [← Real.sqrt_mul hu₂.le]
      have hR1 : 0 ≤ lengthJ M p.B j ^ p.ν₀ + 1 := by positivity
      calc _ ≤ √((lengthJ M p.B j ^ p.ν₀ + 1) * (lengthJ M p.B j ^ p.ν₀ + 1)) :=
            Real.sqrt_le_sqrt (mul_le_mul hU₂ hU₁ hu₁.le hR1)
        _ = lengthJ M p.B j ^ p.ν₀ + 1 := Real.sqrt_mul_self hR1
    refine mul_le_mul hsq (key.trans (mul_le_mul hCR' (Real.sqrt_le_sqrt (hh s h1 h2).2) (Real.sqrt_nonneg _) hC0))
      (Real.sqrt_nonneg _) (by positivity)
  -- the drift and noise coefficients (Lemma 18.5 (2))
  have hEvs := fun (s : ℝ≥0) (h1 : (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s) (h2 : s ≤ 1) =>
    FE μ hμ hμb.2 M hMc.2 c hc hdeg j r hlev ν₁ hν₁0 Λ hΛ 𝒢 E hE 𝓛 Ta h0 hent Hs hHs hEvt e he hη z₁ hz₁ z₂ hz₂ up₁ up₂ s
      (hsJs s h1) (hsF s h2) (hJh s h1 h2) (hhn s h1 h2) (fun z => upSel (walkMatrix c Λ) s z (Hs s)) (hgs s h2) x₀ y
      (atSite x₀ v₂) (atSite y v₁) (hsupp' x₀ v₂) (hsupp' y v₁) ((norm_sq_atSite y v₁).trans hv₁)
      ((norm_sq_atSite x₀ v₂).trans hv₂)
  have hpow : ∀ s : ℝ≥0, (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s → s ≤ 1 → ∀ q : ℝ, 0 ≤ q →
      ∀ C₀ : ℝ, C₀ ≤ max (max (max CR CE) CL) 1 → C₀ * heightLength (1 - s) e.2.1 ^ q ≤
        max (max (max CR CE) CL) 1 * hEta e.2.1 ^ q := fun s h1 h2 q hq C₀ hC₀ =>
    mul_le_mul hC₀ (Real.rpow_le_rpow (hh0 s h1 h2) (hh s h1 h2).2 hq) (Real.rpow_nonneg (hh0 s h1 h2) _) hC0
  -- the continuation from `s_b` (x.rows-last-interval)
  have hLIs' := fun (s : ℝ≥0) (h1 : (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal ≤ s) (h2 : s ≤ 1) =>
    hLIs s h1 h2 (fun z => upSel (walkMatrix c Λ) s z (Hs s))
      (fun z => upSel (walkMatrix c Λ) (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal z
        (Hs (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)) (hgs s h2) (hgs _ hsb1)
  -- the absolute sums of `X̄₁` (Lemma 5.7, with the imaginary traces at `s_b`)
  have hsb1' : (((lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hsb1
  obtain ⟨-, hrow, hcol⟩ := xbar_sums hMaj hc0 hc1 hbox hc hdeg hM1 (hHs _).1 hη (NNReal.coe_nonneg _) hsb1'
    (hU z₁ hz₁) (hU z₂ hz₂) (upSel_spec hM1 hc' hdeg (hHs _).1 (NNReal.coe_nonneg _) hsb1' (hUpos z₁ hz₁))
    (upSel_spec hM1 hc' hdeg (hHs _).1 (NNReal.coe_nonneg _) hsb1' (hUpos z₂ hz₂)) up₁ up₂
    (Gm := lengthJ M p.B j ^ p.ν₀ + lengthJ M p.B j ^ (-(1 / 4 : ℝ)))
    (fun x => im_upSel_le hc' hdeg hM1 (fun s => (hHs s).1) hEvt hJ he hη hUpos hz₁ (hsJs _ le_rfl) hsb1 x)
    (fun x => im_upSel_le hc' hdeg hM1 (fun s => (hHs s).1) hEvt hJ he hη hUpos hz₂ (hsJs _ le_rfl) hsb1 x)
  have hK0 : 0 ≤ lengthJ M p.B j ^ ν₁ := Real.rpow_nonneg hJ0.le _
  have hLB := local_bounds hc' hdeg (netPair (walkMatrix c Λ) r f x₀ y v₂ v₁ (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
    rfl (rawG (walkMatrix c Λ) Hs z₂ up₂) (rawG (walkMatrix c Λ) Hs z₁ up₁) hsb1
    (BY := (lengthJ M p.B j ^ p.ν₀ + 1) * (max (max (max CR CE) CL) 1 * √(hEta e.2.1)))
    (BX := max (max (max CR CE) CL) 1 * lastLength r (lengthJ M p.B j) ν₂ ^ (-0.1 : ℝ) * hEta e.2.1 ^ 2)
    (Bd := max (max (max CR CE) CL) 1 * hEta e.2.1 ^ (3.7 : ℝ))
    (BV := max (max (max CR CE) CL) 1 * hEta e.2.1 ^ (2.8 : ℝ))
    (a := aBd (lengthJ M p.B j) p.ν₀ e.2.1) (K := lengthJ M p.B j ^ ν₁) (F := fl2 r (lengthJ M p.B j ^ ν₁))
    (τ₀ := lastTau r (lengthJ M p.B j) ν₂ e.2.1) (by unfold aBd; positivity) hK0 hτb.le hY
    (fun s h1 h2 => by
      refine ((hLIs' s h1 h2).2).trans ?_
      have hLp : 0 ≤ lastLength r (lengthJ M p.B j) ν₂ ^ (-0.1 : ℝ) := Real.rpow_nonneg (lastLength_pos hr0 hJ0).le _
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCL' hLp) (pow_le_pow_left₀ (hh0 s h1 h2) (hh s h1 h2).2 2)
        (sq_nonneg _) (mul_nonneg hC0 hLp))
    (fun s h1 h2 => (hLIs' s h1 h2).1)
    (fun s h1 h2 => ((hEvs s h1 h2).1).trans (hpow s h1 h2 _ (by norm_num) _ hCE'))
    (fun s h1 h2 u hu => ((hEvs s h1 h2).2 u hu).trans (hpow s h1 h2 _ (by norm_num) _ hCE'))
    hrow hcol (norm_fr_le hf.2.2) (Real.sqrt_le_sqrt (sum_norm_sq_fr_le hr0 hK0 hf))
  exact ⟨hsJlt, hlt1, hLB.1, hLB.2⟩

end QD.Lib.RowsTestCore
