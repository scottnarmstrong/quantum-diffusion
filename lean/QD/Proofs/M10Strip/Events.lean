module

public import QD.Statements.M6.Initial
public import QD.Statements.M6.Short
public import QD.Statements.M7.Longprofile
public import QD.Lib.LongRun
public import QD.Lib.ProfileBounds
public import QD.Lib.RangeOne
public import QD.Lib.InitialParams
public import QD.Lib.GridSingleton
public import QD.Proofs.M10Strip.Tools

/-!
# Lemma 15.5: the two events of the proof outside Lemma 15.4

proof of Lemma 15.5: at the height `η_{J^B}` the block bound (11.17) for distant sites, from the initial
estimate at `s_J` (Proposition 11.6).

At `J = J₀` the fixed bounds from Proposition 10.1 at the length `L₀ = M^b`, carried to `s_{J₀}` by
the change of the blocks from the initial estimate of Proposition 10.3 at `L₀`.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal NNReal ComplexOrder

namespace QD.M10Strip

variable {M : ℕ}

/-- **The blocks between distant sites at the time one** (proof of Lemma 15.5): at a height `η` whose length `η^{-1/2}` is at least
`J^{40}`, outside an event of probability `exp(-J^{0.00003})`, the initial estimate at `s_J` bounds by `J^{-25}` every block of the
resolvent of the cube matrix between sites at distance at least `J^{100}`. -/
lemma far_event (hLP : QD.Longprofile.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cemp : ℝ} (hC : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ k : ℕ, qStar₀ ≤ k → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k →
    ∀ kq : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq →
    ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * J → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η →
    (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) → J ^ (40 : ℝ) ≤ heightLength 0 η →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp kq J μ 𝒢 [⟨E, η⟩]
            (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
          ¬ ∀ x y : Λ, J ^ (100 : ℝ) ≤ supDist x.1 y.1 →
            matOpNorm (block (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ x y) ≤ J ^ (-25 : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qs, h⟩ := hLP cstar hc0 hc12 a b ha hab hb Cpr hCpr 1 one_pos Cemp hC
  refine ⟨qs, fun k hk hk8 kq hkq => ?_⟩
  obtain ⟨Cd₀, h⟩ := h k hk hk8
  obtain ⟨μ, hμ, -, Cfam₀, h⟩ := h (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) kq hkq
  refine ⟨μ, hμ, fun ν₀ hν hν' => ?_⟩
  have hkkq : k ≤ kq := by
    have h1 : (k : ℝ) ≤ kq := by
      refine le_trans ?_ hkq.le
      have h13 : (1 : ℝ) ≤ 10 ^ (13 : ℕ) := one_le_pow₀ (by norm_num)
      exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity) h13)
    exact_mod_cast h1
  have hkq2 : 2 ≤ kq := by
    have h1 : (2 : ℝ) ≤ kq := by
      refine le_trans ?_ hkq.le
      have h13 : (2 : ℝ) ≤ 10 ^ (13 : ℕ) := by norm_num
      refine h13.trans (le_mul_of_one_le_right (by positivity) ?_)
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact_mod_cast h1
  obtain ⟨C, -, δf, M₁, -, h⟩ := h [(kq, max (max Cd₀ 100) (Cfam₀ kq))] (fun F hF => by
    rw [List.mem_singleton.1 hF]
    exact ⟨hkkq, le_max_left _ _, le_max_right _ _⟩) ν₀ hν hν'
  obtain ⟨M₀, J₀, h⟩ := h kq (by omega) kq _ (List.mem_singleton_self _) (by omega)
  refine ⟨M₀, max J₀ 1, fun M hM J hJ n hsetup Λ _ hΛ c hc hdeg 𝒢 h𝒢 E η hE hη hηn hηJ h40 Ω mΩ P ℱ W hW => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htime1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg hJ0.le _)
  have hsJr : ((timeOf J).toNNReal : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have hsFr : (((1 : ℝ≥0)) : ℝ) = M7.finalTime n η := by
    rw [M7.finalTime, ite_eq_right hη.ne', NNReal.coe_one]
  have hsJ1 : (timeOf J).toNNReal ≤ 1 := Real.toNNReal_le_one.2 htime1
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hmain := h M hM J ((le_max_left _ _).trans hJ) n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 η [⟨E, η⟩]
    (Or.inr ⟨hη, QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη.le hηn hηJ,
      fun z hz => by rw [List.mem_singleton.1 hz]⟩)
    (fun z hz => by
      rw [List.mem_singleton.1 hz]
      exact hE) μ hμ le_rfl Ω mΩ P ℱ W hW _ _ hsJr hsFr (fun u ω => hermitianBM (walkMatrix c Λ) W u ω)
    (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW _ _ _) hrange _ le_rfl hsJ1
  dsimp only at hmain
  have hmain' := hmain Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hmain'
  refine le_trans (measure_mono ?_) hmain'
  rintro ω ⟨hinit, hnot⟩
  refine ⟨?_, fun hGood => hnot fun x y hxy => ?_⟩
  · rw [ite_eq_right hη.ne']
    exact hinit
  obtain ⟨⟨hex, -⟩, -, hblock⟩ := hGood
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  obtain ⟨g₀, hg₀⟩ := hex _ le_rfl hsJ1 _ hz
  obtain ⟨g, hg⟩ := hex _ hsJ1 le_rfl _ hz
  have hfar := (hblock _ _ le_rfl hsJ1 le_rfl (fun _ => g₀) (fun _ => g)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg₀)
    (fun w hw => by rw [List.mem_singleton.1 hw]; exact hg) _ hz x y).2.2
  have hone : (((1 : ℝ≥0)) : ℝ) = 1 := NNReal.coe_one
  simp only [hone, sub_self] at hfar
  have hG : shiftedResolvent (hermitianBM (walkMatrix c Λ) W 1 ω) (walkMatrix c Λ) 1 ⟨E, η⟩ g =
      (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ := by
    rw [shiftedResolvent, shiftedArg]
    simp
  rw [hG] at hfar
  refine (hfar h40).trans ?_
  have hr : J ^ (100 : ℝ) ≤ 1 + (supDist x.1 y.1 : ℝ) := hxy.trans (le_add_of_nonneg_left zero_le_one)
  have hprof : profile Cpr kq (heightLength 0 η) x.1 y.1 ≤ J ^ (-50 : ℝ) := by
    have hh : 0 ≤ heightLength 0 η := (Real.rpow_nonneg hJ0.le _).trans h40
    have h1 : profile Cpr kq (heightLength 0 η) x.1 y.1 ≤ (1 + (supDist x.1 y.1 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      unfold profile
      refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_)
      · refine le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) ?_)
        exact mul_nonneg (mul_nonneg (zero_le_one.trans hCpr) (Nat.cast_nonneg _)) hh
      · exact neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) zero_le_two)
    refine h1.trans ((Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hr (by norm_num)).trans_eq ?_)
    rw [← Real.rpow_mul hJ0.le]
    norm_num
  refine (mul_le_mul_of_nonneg_left hprof (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hJ0]
  norm_num

/-- What is used at `J = J₀` of the positive branch `g` of the cube at `E` at the time `s`: the fixed upper bound of the blocks, the
fixed lower bound of the imaginary parts of the diagonal blocks, and the trace field close to `msc`. -/
@[expose] def BaseBounds {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (s E Cq c e : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ g : Λ → ℂ, IsPositiveBranch H S s E g →
    (∀ x y, matOpNorm (block (shiftedResolvent H S s (E : ℂ) g) x y) ≤ Cq) ∧
    ∀ x, (matImPart (block (shiftedResolvent H S s (E : ℂ) g) x x) - ((c : ℝ) : ℂ) • 1).PosSemidef ∧
      ‖g x - mscBoundary E‖ ≤ e

/-- **The fixed bounds at `s_{J₀}` from the length `L₀`** (proof of Lemma 15.5): on the positive branch at a real energy,
Proposition 10.1 gives
the bounds at `s_{L₀}`, and from the initial estimate at `L₀` the blocks change by at most `L₀^{-1/4}` up to `s_J`. -/
lemma carry_event (hSh : QD.Short.Stmt) (hIn : QD.Initial.Stmt) (hLP : QD.Longprofile.Stmt) {cstar a b : ℝ}
    (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ q₀₀ : ℝ → ℕ,
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ bL : ℝ, 10 ^ (3 : ℕ) / ν₀ < bL →
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp → 0 < Cemp → ∀ q₀ : ℕ, q₀₀ Cemp ≤ q₀ →
    ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ n : ℕ, ((M : ℝ) ^ bL) ^ (90 : ℝ) ≤ n → Real.log ((n : ℝ) + M) ≤ (M : ℝ) ^ (2 : ℝ) →
    Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sJ : ℝ≥0, timeOf ((M : ℝ) ^ bL) ≤ sJ → (sJ : ℝ) ≤ 1 - (n : ℝ) ^ (-2 : ℝ) →
      P {ω | ¬ ∀ g : Λ → ℂ, IsPositiveBranch (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g →
          (∀ x y, matOpNorm (block (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ (E : ℂ) g)
              x y) ≤ Cq + ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ))) ∧
          ∀ x, (matImPart (block (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ (E : ℂ) g)
              x x) - (((c₁ - ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ))) : ℝ) : ℂ) • 1).PosSemidef} ≤
        ENNReal.ofReal (4 * (((n : ℝ) + M) ^ (-D) + Real.exp (-(((M : ℝ) ^ bL) ^ (0.00003 : ℝ))))) := by
  obtain ⟨CprS, -, hSh⟩ := hSh a b ha hab hb cstar hc0 hc12 1 one_pos
  obtain ⟨CprI, -, hIn⟩ := hIn.2 a b ha hab hb cstar hc0 hc12
  refine ⟨max (max CprS CprI) 1, fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  obtain ⟨c₁, C₁, L₀, hc₁, -, -, hSh⟩ := hSh Cpr ((le_max_left _ _).trans ((le_max_left _ _).trans hCpr))
  refine ⟨c₁, hc₁, fun Cemp =>
    if h : 0 < Cemp then max (QD.Lib.LongRun.long_run hLP hc0 hc12 ha hab hb hCpr1 h).choose 4 else 0,
    fun ν₀ hν hν' bL hbL => ?_⟩
  have hbL0 : 0 < bL := lt_trans (div_pos (by positivity) hν) hbL
  obtain ⟨Cq, hCq, hSh⟩ := hSh bL hbL0 4 (by norm_num)
  obtain ⟨CempI, hIn⟩ := hIn Cpr ((le_max_right _ _).trans ((le_max_left _ _).trans hCpr)) ν₀ hν hν' bL hbL
  refine ⟨Cq, hCq, CempI, fun Cemp hCemp hCemp0 q₀ hq₀ D hD => ?_⟩
  dsimp only at hq₀
  rw [dite_eq_left hCemp0] at hq₀
  have hLR := (QD.Lib.LongRun.long_run hLP hc0 hc12 ha hab hb hCpr1 hCemp0).choose_spec
  have hq4 : (4 : ℝ) ≤ q₀ := by exact_mod_cast (le_max_right _ _).trans hq₀
  obtain ⟨Cerr, Cfix, hCerr, -, hIn⟩ := hIn Cemp hCemp q₀ hq4
  obtain ⟨MI, hIn⟩ := hIn D hD
  obtain ⟨MS, hSh⟩ := hSh D hD
  obtain ⟨Cdist, Ce, μ₀, δf, M₁, ML, JL, -, -, hμ₀, -, hLR⟩ := hLR q₀ ((le_max_left _ _).trans hq₀) ν₀ hν hν'
  have hpow : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ bL) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hbL0).comp tendsto_natCast_atTop_atTop
  have herr : ∀ᶠ M : ℕ in Filter.atTop, Cerr * (M : ℝ) ^ (-0.49 : ℝ) ≤ μ₀ := by
    have h := ((tendsto_rpow_neg_atTop (y := 0.49) (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul Cerr
    rw [mul_zero] at h
    exact h.eventually_le_const hμ₀
  have hev := (Filter.eventually_ge_atTop MI).and <| (Filter.eventually_ge_atTop MS).and <|
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ML).and <| (Filter.eventually_ge_atTop 2).and <|
    herr.and <| (hpow.eventually_ge_atTop JL).and <| (hpow.eventually_ge_atTop L₀).and <|
    hpow.eventually_ge_atTop 2
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₀, fun M hM n hn hlog hlog1 Λ hΛ c hc hdeg E hE Ω mΩ P ℱ W hW sJ hsJ hsJn => ?_⟩
  obtain ⟨hMI, hMS, hML, hM2, hMerr, hJL, hJS, hJ2⟩ := hM₀ M hM
  set L : ℝ := (M : ℝ) ^ bL with hL
  have hL1 : 1 ≤ L := one_le_two.trans hJ2
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hM1 : (1 : ℝ) ≤ M := one_le_two.trans hMr
  have hLn : L ≤ (n : ℝ) := by
    refine le_trans ?_ hn
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 90 by norm_num)
  have htL : 0 ≤ timeOf L := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  set sL : ℝ≥0 := (timeOf L).toNNReal with hsLdef
  have hsL : (sL : ℝ) = timeOf L := Real.coe_toNNReal _ htL
  have hsLJ : sL ≤ sJ := Real.toNNReal_le_iff_le_coe.2 hsJ
  have hsL1 : (sL : ℝ) < 1 := by
    rw [hsL]
    exact sub_lt_self _ (Real.rpow_pos_of_pos hL0 _)
  have h1sL : 1 - (sL : ℝ) = L ^ (-2 : ℝ) := by rw [hsL, timeOf, sub_sub_cancel]
  have hheight : heightLength (1 - sL) 0 = L := by
    rw [heightLength, add_zero, h1sL, ← Real.rpow_mul hL0.le]
    norm_num
  have hrange : heightLength (1 - sL) 0 ≤ min ((M : ℝ) ^ bL) (1 * n) := by
    rw [hheight, one_mul]
    exact le_min le_rfl hLn
  have hsetup : M6.IsInitialSetup ν₀ L n M := by
    have hbν : (2 : ℝ) ≤ bL * ν₀ := by
      rw [div_lt_iff₀ hν] at hbL
      exact le_trans (by norm_num) hbL.le
    have hLν : (M : ℝ) ^ (2 : ℝ) ≤ L ^ ν₀ := by
      rw [hL, ← Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hbν
    refine ⟨hJ2, hν, hν', hn, max_le (le_trans ?_ hLν) (hlog.trans hLν)⟩
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ 2 by norm_num)
  obtain ⟨hS1, hS2⟩ := hSh M hMS n hlog1 Λ hΛ c hc hdeg E hE.1 hE.2 0 (Or.inl rfl) Ω mΩ P ℱ W hW
  have hS2' := hS2 L hJS sL (by rw [hsL, timeOf]) (mul_nonneg zero_le_two (Real.rpow_nonneg hL0.le _))
    (hrange.trans le_rfl)
  have hI := (hIn M hMI n hn hlog1 Λ hΛ c hc hdeg Ω mΩ P ℱ W hW sL hsL).2 E hE
  have hsJfin : (sJ : ℝ) ≤ M7.finalTime n 0 := by
    rw [M7.finalTime, ite_eq_left rfl]
    exact hsJn
  have hμ0' : 0 < Cerr * (M : ℝ) ^ (-0.49 : ℝ) :=
    mul_pos hCerr (Real.rpow_pos_of_pos (Nat.cast_pos.2 (two_pos.trans_le hM2)) _)
  have hR := hLR M hML L hJL n hsetup Λ hΛ c hc hdeg E 0 hE (Or.inl rfl) _ hμ0' hMerr Ω mΩ P ℱ W hW sL sJ hsL hsLJ hsJfin
  dsimp only at hS1 hS2' hI hR
  simp only [lt_irrefl, ite_false] at hS1 hS2'
  have hnM : 0 ≤ ((n : ℝ) + M) ^ (-D) := Real.rpow_nonneg (by positivity) _
  have hex : 0 ≤ Real.exp (-(L ^ (0.00003 : ℝ))) := (Real.exp_pos _).le
  refine le_trans (measure_mono (t := _ ∪ _ ∪ _ ∪ _) ?_) <| (measure_union_le _ _).trans <|
    (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hS1 hS2')) hI)) hR).trans ?_
  swap
  · rw [← ENNReal.ofReal_add hnM hnM, ← ENNReal.ofReal_add (add_nonneg hnM hnM) hnM,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnM hnM) hnM) hex]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hnM, hex])
  intro ω hω
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hno
  have h1' := not_not.1 h1
  have h2' := not_not.1 h2
  have h3' := (not_not.1 h3).2
  refine hω fun g hg => ?_
  have hInit : QD.Lib.LongRun.Init (walkMatrix c Λ) Cpr ν₀ Cemp q₀ L (Cerr * (M : ℝ) ^ (-0.49 : ℝ)) E 0
      (hermitianBM (walkMatrix c Λ) W sL ω) := by
    unfold QD.Lib.LongRun.Init
    rw [ite_eq_left rfl]
    exact h3'.1
  have hrun := not_not.1 fun h => h4 ⟨hInit, h⟩
  obtain ⟨⟨g₀, hg₀⟩, hbound⟩ := h1' sL ⟨hsL1.le, fun _ => hsL1, hrange⟩
  have hbr₀ : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λ) W sL ω) (walkMatrix c Λ) sL E 0 g₀ := by
    unfold QD.Lib.LongRun.Br
    rw [ite_eq_right (lt_irrefl _)]
    exact hg₀
  have hbr : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E 0 g := by
    unfold QD.Lib.LongRun.Br
    rw [ite_eq_right (lt_irrefl _)]
    exact hg
  have hdiff := (hrun.2 g₀ g hbr₀ hbr).diff
  have hG0 := (hbound g₀ hg₀).1
  have him := h2' g₀ hg₀
  have hzE : (⟨E, 0⟩ : ℂ) = (E : ℂ) := rfl
  simp only [hzE] at hdiff hG0 him
  set G := shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ (E : ℂ) g
  set G₀ := shiftedResolvent (hermitianBM (walkMatrix c Λ) W sL ω) (walkMatrix c Λ) sL (E : ℂ) g₀
  have hsub : ∀ x y : Λ, block (G - G₀) x y = block G x y - block G₀ x y := fun _ _ => rfl
  have hd : 0 < L ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have hq : matOpNorm (block G₀ x y) ≤ Cq := by
      refine (hG0 x y).trans (mul_le_of_le_one_right hCq.le ?_)
      exact QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr1) (by norm_num)
        (by rw [hheight]; exact hL0.le) _ _
    have e : block G x y = block G₀ x y + block (G - G₀) x y := by
      rw [hsub]
      abel
    have htri : matOpNorm (block G₀ x y + block (G - G₀) x y) ≤
        matOpNorm (block G₀ x y) + matOpNorm (block (G - G₀) x y) := by
      unfold matOpNorm
      rw [map_add]
      exact norm_add_le _ _
    rw [e]
    exact htri.trans (add_le_add hq (hdiff x y))
  · have hn2 : ‖block G x x - block G₀ x x‖ ≤ L ^ (-(1 / 4 : ℝ)) := by
      rw [← hsub, Matrix.cstar_norm_def]
      exact hdiff x x
    exact QD.M10Strip.posSemidef_imPart_perturb hd (him x).1 hn2 le_rfl

end QD.M10Strip
