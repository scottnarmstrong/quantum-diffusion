module

public import QD.Statements.M6.Initial
public import QD.Lib.LongRun
public import QD.Lib.M9CellsShared
public import QD.Proofs.M9Cells.Convert

/-!
# The auxiliary estimates for intermediate cell sides, from Proposition 10.3 and Proposition 11.6

§14.3: for `M^{b b₃} ≤ ℓ < J₀^{b₃}`, "use Proposition 10.3 at `L₀ = M^b` and continue by
Proposition 11.6". Here the initial length is `L₀ = M^b` with `b = 2·10^{19}` and `ν₀ = 10^{-16}`; the continuation
runs from `s_{L₀}` to time one, where the length is `h = k ≥ L₀^{40}`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate NNReal ENNReal

namespace QD.M9Cells

/-- The exponent of the initial length. -/
noncomputable def bL : ℝ := 2 * 10 ^ 19

lemma rpow_bL_le {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (u : ℝ) (htu : t ≤ bL * u) :
    (M : ℝ) ^ t ≤ ((M : ℝ) ^ bL) ^ u := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hM' htu

/-- Proposition 10.3 and Proposition 11.6 at time one: the auxiliary estimates for `k ≥ M^{40 b}`.
-/
lemma long_range (hI : QD.Initial.Stmt) (hLP : QD.Longprofile.Stmt) {β cstar : ℝ} (hβ : -2 < -β) (hββ : -β ≤ β)
    (hβ2 : β < 2) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) : ∀ c₀ : ℝ, 0 < c₀ →
    ∃ (M₀ K₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ k n : ℕ, K₀ ≤ k → (M : ℝ) ^ (40 * bL) ≤ k → (k : ℝ) ^ (100 : ℝ) ≤ n →
    Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λa : Finset (Fin 3 → ℤ), IsCubeOfSide Λa n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, E ∈ Set.Icc (-β) β → ∀ r : ℕ, (k : ℝ) ^ (1.02 : ℝ) ≤ r →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    P {ω | ¬ AuxGood (walkMatrix c Λa) (hermitianBM (walkMatrix c Λa) W 1 ω) E k c₀ r} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-(1 : ℝ)) + Real.exp (-(M : ℝ) ^ (2 : ℝ))) := by
  intro c₀ hc₀
  set ν₀ : ℝ := 10 ^ (-16 : ℝ) with hν₀
  have hν0 : 0 < ν₀ := by positivity
  have hb : 10 ^ (3 : ℕ) / ν₀ < bL := by
    rw [hν₀, div_lt_iff₀ hν0, bL, ← Real.rpow_natCast, ← Real.rpow_natCast]
    have e : (2 * (10 : ℝ) ^ ((19 : ℕ) : ℝ)) * (10 : ℝ) ^ (-16 : ℝ) = 2 * (10 : ℝ) ^ ((3 : ℕ) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      norm_num
    rw [e]
    have : (0 : ℝ) < (10 : ℝ) ^ ((3 : ℕ) : ℝ) := by positivity
    linarith
  have hbL : 0 < bL := by unfold bL; positivity
  have hbν : bL * ν₀ = 2000 := by
    rw [hν₀, bL, ← Real.rpow_natCast, mul_assoc, ← Real.rpow_add (by norm_num)]
    norm_num
  obtain ⟨Cpr, hCpr, h2⟩ := hI.2 (-β) β hβ hββ hβ2 cstar hc0 hc1
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨Cemp₀, h6⟩ := h2 Cpr le_rfl ν₀ hν0 le_rfl bL hb
  set Cemp : ℝ := max Cemp₀ 1 with hCemp
  obtain ⟨q₀₀, h7⟩ := QD.Lib.LongRun.long_run hLP hc0 hc1 hβ hββ hβ2 hCpr
    (show 0 < Cemp from one_pos.trans_le (le_max_right _ _))
  set q₀ : ℕ := max q₀₀ 30000 with hq₀
  have hq₀30 : (30000 : ℝ) ≤ q₀ := by
    have : 30000 ≤ q₀ := le_max_right _ _
    exact_mod_cast this
  obtain ⟨Cerr, Cfix, hCerr, -, h8⟩ := h6 Cemp (le_max_left _ _) q₀ (by linarith)
  obtain ⟨M2, h9⟩ := h8 1 one_pos
  obtain ⟨Cdist, C, μ₀, δ, M₁, M₀', J₀, hCdist, hC, hμ0, -, h10⟩ := h7 q₀ (le_max_left _ _) ν₀ hν0 le_rfl
  obtain ⟨K₁, hK₁⟩ := far_profile hCpr0
  have hev : ∀ᶠ M : ℕ in atTop, Cerr * (M : ℝ) ^ (-(0.49 : ℝ)) ≤ μ₀ ∧
      (Cdist * Cerr) * (M : ℝ) ^ (-(0.49 : ℝ)) ≤ c₀ / 2 ∧ C * (M : ℝ) ^ (-(0.1 : ℝ)) ≤ c₀ / 2 ∧
      M₀' ≤ M ∧ J₀ ≤ M ∧ 2 ≤ M :=
    (QD.Lib.M9CellsShared.eventually_mul_rpow_le _ (by norm_num) hμ0).and <|
      (QD.Lib.M9CellsShared.eventually_mul_rpow_le _ (by norm_num) (by linarith)).and <|
      (QD.Lib.M9CellsShared.eventually_mul_rpow_le _ (by norm_num) (by linarith)).and <|
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀').and <|
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop J₀).and (eventually_ge_atTop 2)
  obtain ⟨M3, h11⟩ := eventually_atTop.1 hev
  refine ⟨max M2 M3, K₁, fun M hM k n hk hke hkn hlog Λa hΛa c hcl hcd E hE r hr Ω mΩ P ℱ W hW => ?_⟩
  rw [max_le_iff] at hM
  obtain ⟨hμ, hd1, hd2, hM0', hMJ₀, hM2⟩ := h11 M hM.2
  have hM1 : 1 ≤ M := by omega
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  set J : ℝ := (M : ℝ) ^ bL with hJ
  have hMJ : (M : ℝ) ≤ J := by
    have := rpow_bL_le hM1 1 (t := 1) (by unfold bL; norm_num)
    simpa only [Real.rpow_one] using this
  have hJ2 : 2 ≤ J := hMR.trans hMJ
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hJk : J ^ (40 : ℝ) ≤ k := by
    rw [hJ, ← Real.rpow_mul (by linarith), mul_comm]
    exact hke
  have hk1 : (1 : ℝ) ≤ k := le_trans (Real.one_le_rpow hJ1 (by norm_num)) hJk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkN : 0 < k := by exact_mod_cast hk0
  have hJ25 : J ^ (25 : ℝ) ≤ k := (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hJk
  have hkn' : (k : ℝ) ≤ n := by
    refine le_trans ?_ hkn
    conv_lhs => rw [← Real.rpow_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hn0 : (0 : ℝ) < n := by linarith
  have hJ90 : J ^ (90 : ℝ) ≤ n := by
    refine le_trans ?_ hkn
    calc J ^ (90 : ℝ) ≤ J ^ ((40 : ℝ) * 100) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = (J ^ (40 : ℝ)) ^ (100 : ℝ) := Real.rpow_mul hJ0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hJk (by norm_num)
  set η : ℝ := (k : ℝ) ^ (-2 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hk0 _
  have hη1 : (n : ℝ) ^ (-2 : ℝ) ≤ η := Real.rpow_le_rpow_of_nonpos hk0 hkn' (by norm_num)
  have hη2 : η ≤ J ^ (-10 : ℝ) := by
    rw [hη, Real.rpow_neg hk0.le, Real.rpow_neg hJ0.le]
    refine inv_anti₀ (by positivity) ?_
    calc J ^ (10 : ℝ) ≤ J ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ ≤ k := hJk
      _ ≤ (k : ℝ) ^ (2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (k : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hsetup : M6.IsInitialSetup ν₀ J n M := by
    refine ⟨hJ2, hν0, le_rfl, hJ90, max_le ?_ ?_⟩
    · have := rpow_bL_le hM1 ν₀ (t := 1) (by rw [hbν]; norm_num)
      rwa [Real.rpow_one] at this
    · have hlogM : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h95 : (M : ℝ) ^ (0.95 : ℝ) ≤ M := by
        conv_rhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hnm : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by linarith [mul_le_mul_of_nonneg_left hMR hn0.le]
      have h1 : Real.log ((n : ℝ) + M) ≤ Real.log ((n : ℝ) + 1) + Real.log M := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hnm
      have h2 := rpow_bL_le hM1 ν₀ (t := 2) (by rw [hbν]; norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      rw [hJ]
      linarith [mul_le_mul_of_nonneg_left hMR (by positivity : (0 : ℝ) ≤ M)]
  have hsJ0 : 0 ≤ timeOf J := by
    unfold timeOf
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    linarith
  set sJ : ℝ≥0 := (timeOf J).toNNReal with hsJ
  have hsJ' : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ hsJ0
  have hsJ1 : sJ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsJ', NNReal.coe_one]
    unfold timeOf
    have : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
    linarith
  have hfin : ((1 : ℝ≥0) : ℝ) ≤ M7.finalTime n η := by
    unfold M7.finalTime
    rw [ite_eq_right_iff.2 (fun h => absurd h hη0.ne'), NNReal.coe_one]
  set err : ℝ := Cerr * (M : ℝ) ^ (-(0.49 : ℝ)) with herr
  have herr0 : 0 < err := by positivity
  -- the two events
  have hA := (h9 M hM.1 n hJ90 hlog Λa hΛa c hcl hcd Ω mΩ P ℱ W hW sJ hsJ').1 ⟨E, η⟩
    (QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη0.le hη1 hη2) hE
  have hB := h10 M hM0' J (hMJ₀.trans hMJ) n hsetup Λa hΛa c hcl hcd E η hE (Or.inr ⟨hη0, hη1, hη2⟩) err herr0 hμ
    Ω mΩ P ℱ W hW sJ 1 hsJ' hsJ1 hfin
  dsimp only at hA hB
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans ?_))
  · intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    refine or_iff_not_imp_left.2 fun hA' => ?_
    rw [not_not] at hA'
    obtain ⟨-, hinit, -⟩ := hA'
    refine ⟨?_, fun hR => hω ?_⟩
    · unfold QD.Lib.LongRun.Init
      simp only [hη0.ne', ite_false]
      exact hinit
    obtain ⟨⟨g, hg⟩, hall⟩ := hR
    obtain ⟨gU, hgU, -⟩ := hinit.2.2
    have hg₀ : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λa) W sJ ω) (walkMatrix c Λa) sJ E η (gU ⟨E, η⟩) := by
      unfold QD.Lib.LongRun.Br
      simp only [hη0, ite_true]
      rw [hsJ']
      exact hgU _ (List.mem_singleton_self _)
    have hR := hall _ g hg₀ hg
    have hg1 : QD.Lib.LongRun.Br (hermitianBM (walkMatrix c Λa) W 1 ω) (walkMatrix c Λa) 1 E η g := by
      have := hg
      rwa [NNReal.coe_one] at this
    clear hg
    have hopp := hR.opp
    have hfar := hR.far
    simp only [NNReal.coe_one, QD.Lib.LongRun.mc, hη0, ite_true] at hopp hfar
    refine auxGood_of_bounds (g := g) (𝒬 := cellAverage (M6.singletonGrid Λa)) hkN hc₀.le
      (hopp.trans (ENNReal.ofReal_le_ofReal ?_)) fun x y hxy => ?_
    · have h1 : J ^ (-0.1 : ℝ) ≤ (M : ℝ) ^ (-(0.1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hMJ (by norm_num)
      have h2 : Cdist * err = (Cdist * Cerr) * (M : ℝ) ^ (-(0.49 : ℝ)) := by rw [herr]; ring
      have h3 := mul_le_mul_of_nonneg_left h1 hC.le
      linarith
    · rw [heightLength_one hkN] at hfar
      refine (hfar hJk x y).trans ?_
      exact hK₁ k hk q₀ hq₀30 _ hJ25 x.1 y.1 (hr.trans (by exact_mod_cast hxy))
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add (le_of_eq (by norm_num)) ?_)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact rpow_bL_le hM1 _ (by unfold bL; norm_num)

end QD.M9Cells
