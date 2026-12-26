module

public import QD.Proofs.IncrementsColumns.Moment
public import QD.Statements.M7.Longprofile
public import QD.Lib.LongProfileEvent
public import QD.Lib.SiteFacts

/-!
# Lemma 20.3: the columns of the resolvent for `k ≥ 1`

For `h = η^{-1/2}` at least `J₀^{50}` a level `J = J_j` with `J^{50} ≤ h < J_{j+1}^{50}` is
chosen, and on the cube of side `n = ⌈h^6⌉` the induction (item (G5)) and the long profile (Proposition 11.6) bound the blocks
of
the cube resolvent; Proposition 15.1 transfers them to the infinite lattice, and the annuli are summed. Below `J₀^{50}` the
trivial bound
suffices.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal NNReal

namespace QD.IncrementsColumns

/-- The second moment of the weighted columns of the resolvent, with the weight `(1 + |x - x₀|)^{2k}`. -/
lemma resolvent_moment_weighted (hPC : QD.PCut.Stmt) (hLP : QD.Longprofile.Stmt) (hInd : QD.Induction.Stmt)
    (hBM : QD.BrownianFamilyExists.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) (k : ℕ) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ CR : ℝ, 0 ≤ CR ∧
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ x₀ : Site,
      ResolventMoment (hamLaw M c) (fun x => (1 + Site.norm (x - x₀)) ^ (2 * k)) x₀ a b CR ((k : ℝ) + 3 / 2) := by
  obtain ⟨Cc, cc, hCc, hcc, CD, hcut⟩ := hPC
  have hPC' : QD.PCut.Stmt := ⟨Cc, cc, hCc, hcc, CD, hcut⟩
  obtain ⟨CprI, CbI, hI⟩ := hInd a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr, hCprd⟩ : ∃ t : ℝ, t = max CprI 1 := ⟨_, rfl⟩
  obtain ⟨Cbulk, hCbd⟩ : ∃ t : ℝ, t = max CbI 0 := ⟨_, rfl⟩
  have hCpr : 1 ≤ Cpr := hCprd ▸ le_max_right _ _
  have hCb : 0 ≤ Cbulk := hCbd ▸ le_max_right _ _
  obtain ⟨νI, γI, hνI, hγI, CempI, qI, mI, hI⟩ := hI Cpr Cbulk (hCprd ▸ le_max_left _ _) (hCbd ▸ le_max_left _ _)
  -- the parameters, with the profile orders large enough for Proposition 11.6 and for `2k + 4`
  have hev : ∀ Cemp : ℝ, 0 < Cemp → ∃ qMin : ℕ, ∀ qs : ℕ, qMin ≤ qs → ∀ q : ℕ,
      (10 : ℝ) ^ (13 : ℕ) * ((qs : ℝ) + 1) < q →
      ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
      ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
      ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ J → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η →
      (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) → J ^ (40 : ℝ) ≤ heightLength 0 η →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q J μ 𝒢 [⟨E, η⟩]
              (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
            ¬ ∀ x y : Λ, matOpNorm (block (hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ x y) ≤
                J ^ (25 : ℝ) * profile Cpr q (heightLength 0 η) x.1 y.1} ≤
          ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := fun Cemp hC =>
    QD.Lib.LongProfileEvent.profile_event hLP hc0 hc1 ha hab hb hCpr hC
  obtain ⟨p, hp, hqs, hm, hq0, hqm, hν, hγ, Cemp, h7, h8, h9, h10⟩ :=
    QD.Lib.ParamsExist.exists_admissible νI γI hνI hγI (fun ν b b₃ => max (CempI ν b b₃) 1)
      (fun Cemp => max (qI Cemp) (if h : 0 < Cemp then (((hev Cemp h).choose + 2 * k + 4 : ℕ) : ℝ) else 0)) mI
  have hCemp0 : 0 < Cemp := one_pos.trans_le ((le_max_right _ _).trans h7)
  have h8' : qI Cemp ≤ p.qStar := (le_max_left _ _).trans h8
  obtain ⟨kk, hkk⟩ := hqs
  obtain ⟨kq, hkq⟩ := hq0
  have hkkge : (hev Cemp hCemp0).choose + 2 * k + 4 ≤ kk := by
    have h := (le_max_right _ _).trans h8
    rw [dite_eq_left hCemp0, hkk] at h
    exact_mod_cast h
  have hp' := hp
  obtain ⟨hν0, hν16, -, hb₃, hq₀, -, -, -, -, -, -, -, hB, -, -⟩ := hp'
  have hlt : (10 : ℝ) ^ (13 : ℕ) * ((kk : ℝ) + 1) < kq := by
    rw [← hkq, ← hkk, add_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) (by positivity)).trans_lt hq₀
  have hkqk : 2 * k + 4 ≤ kq := by
    have h1 : (kk : ℝ) + 1 ≤ 10 ^ (13 : ℕ) * ((kk : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : kk + 1 < kq := by exact_mod_cast h1.trans_lt hlt
    omega
  obtain ⟨μ, hμ, hL⟩ := (hev Cemp hCemp0).choose_spec kk (by omega) kq hlt
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    have e : (10 : ℝ) ^ (-16 : ℝ) = 10 ^ (-16 : ℤ) := by
      rw [← Real.rpow_intCast]
      norm_num
    exact hν16.trans_eq e.symm
  obtain ⟨M₀L, J₀L, hL⟩ := hL p.ν₀ hν0 hν16'
  obtain ⟨CG₀, hI⟩ := hI p hp ⟨kk, hkk⟩ hm ⟨kq, hkq⟩ hqm hν hγ Cemp ((le_max_left _ _).trans h7) h8' h9 h10
  obtain ⟨CG, hCGd⟩ : ∃ t : ℝ, t = max CG₀ 0 := ⟨_, rfl⟩
  obtain ⟨D₀min, hI⟩ := hI CG (hCGd ▸ le_max_left _ _)
  obtain ⟨D₀, hD₀d⟩ : ∃ t : ℝ, t = max D₀min ((2 * k + 4 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ca, Ce, M₀I, hI⟩ := hI D₀ (hD₀d ▸ le_max_left _ _)
  have hBbig : (1000 : ℝ) ≤ p.B := by
    have h1 : 1000 * p.b₃ < p.B := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB
    have h2 : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb₃.le
    linarith only [h1, h2]
  have hB1 : 1 ≤ p.B := le_trans (by norm_num) hBbig
  have hB2 : 2 ≤ p.B := le_trans (by norm_num) hBbig
  have hν1 : p.ν₀ ≤ 1 := hν16.trans (by norm_num)
  obtain ⟨Bi, hBi, hinner⟩ := inner_bound (CD := CD (((2 * k + 2 : ℕ) : ℝ))) hCc hcc k
  obtain ⟨A, hA, htot⟩ := total_bound (CD := CD (((2 * k + 2 : ℕ) : ℝ))) hCc hcc k
  -- the thresholds in `M`
  have hsmall : ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop, CG * (M : ℝ) ^ (-e) ≤ μ := by
    intro e he
    have h := ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul CG
    rw [mul_zero] at h
    exact h.eventually_le_const hμ
  have hJev : ∀ᶠ J : ℝ in atTop, J₀L ≤ J ∧ 3 ≤ J ∧ 600 * p.B * Real.log J ≤ J ^ p.ν₀ ∧ 6 ≤ J ^ (0.4 : ℝ) :=
    (eventually_ge_atTop J₀L).and ((eventually_ge_atTop 3).and
      ((QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (600 * p.B) hν0).and
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop 6)))
  have hMev : ∀ᶠ M : ℕ in atTop, M₀I ≤ M ∧ M₀L ≤ (M : ℝ) ∧ 1 ≤ M ∧
      CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ ∧ CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ ∧
      (∀ j, J₀L ≤ lengthJ M p.B j ∧ 3 ≤ lengthJ M p.B j ∧
        600 * p.B * Real.log (lengthJ M p.B j) ≤ lengthJ M p.B j ^ p.ν₀ ∧ 6 ≤ lengthJ M p.B j ^ (0.4 : ℝ)) ∧
      ∀ j, (M : ℝ) ≤ lengthJ M p.B j ^ p.ν₀ :=
    (eventually_ge_atTop M₀I).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀L).and
      ((eventually_ge_atTop 1).and ((hsmall _ (by unfold Numbers.formBoundExp; norm_num)).and
        ((hsmall _ (by unfold Numbers.sameSignExp; norm_num)).and
          ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hJev).and
            (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0))))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hMev.and (eventually_ge_atTop 1))
  refine ⟨max M₀ 1, le_max_right _ _, fun M hM => ?_⟩
  obtain ⟨⟨hMI, hML, hM1, hform, hsame, hJ, hMJ⟩, -⟩ := hM₀ M ((le_max_left _ _).trans hM)
  obtain ⟨E₁, hE₁, hexp⟩ := rpow_mul_exp_neg_le (show (0 : ℝ) < 0.00003 by norm_num) (300 * p.B * (2 * k + 1))
  obtain ⟨h₀, hh₀⟩ : ∃ t : ℝ, t = lengthJ M p.B 0 ^ 50 := ⟨_, rfl⟩
  have hJ0 : (3 : ℝ) ≤ lengthJ M p.B 0 := (hJ 0).2.1
  have hh₀2 : 2 ≤ h₀ := by
    rw [hh₀]
    exact (show (2 : ℝ) ≤ 3 by norm_num).trans (hJ0.trans (le_self_pow₀ (le_trans (by norm_num) hJ0) (by norm_num)))
  obtain ⟨n₀, hn₀⟩ : ∃ t : ℕ, t = ⌈h₀ ^ 6⌉₊ := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ t : ℝ, t = 108 * 4 ^ k * (Cpr * kq) ^ (2 * k + 2) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by
    rw [hC1]
    have : 0 ≤ Cpr := zero_le_one.trans hCpr
    positivity
  obtain ⟨CL, hCL⟩ : ∃ t : ℝ, t = C1 + Bi + 25 ^ k + 25 ^ k * 2 ^ (2 * k + 1) * E₁ := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ t : ℝ, t = (5 * (n₀ : ℝ)) ^ (2 * k) * h₀ ^ 4 := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by
    rw [hCL]
    positivity
  have hCS0 : 0 ≤ CS := by
    rw [hCS]
    have : 0 ≤ h₀ := le_trans zero_le_two hh₀2
    positivity
  refine ⟨CL + CS + A, add_nonneg (add_nonneg hCL0 hCS0) hA, fun c hc hdeg x₀ w hwre hwim hwim1 => ?_⟩
  -- the sample space
  obtain ⟨Ω, mΩ, P, ℱ, W, -, hW, -, -, -⟩ := hBM (LatticeDirection M) Unit (Measure.dirac ()) inferInstance
  have hPprob : IsProbabilityMeasure P := hW.1
  let S : Sample M :=
    { Ω := Ω, mΩ := mΩ, P := P, prob := hPprob, H := fun ω => latticeBM c W 1 ω,
      measurable_H := measurable_latticeBM_one hW c, good := ae_good_of_pcut hPC' hc0 hc1 hc hdeg hM1 hW,
      H1 := fun Λ ω => hermitianBM (walkMatrix c Λ) W 1 ω }
  have hlaw : hamLaw M c = S.P.map S.H := QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c
  have hD : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcutS : ∀ (n : ℕ) (Λ : Finset Site), 1 ≤ n → IsCubeOfSide Λ n →
      S.P {ω | ¬ CutEvent Cc cc (cutBound (CD (((2 * k + 2 : ℕ) : ℝ))) n M) n Λ (S.H ω) (S.H1 Λ ω)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) := fun n Λ hn hΛ =>
    (hcut cstar hc0 hc1 c hc hdeg M hM1 Ω mΩ P ℱ W hW).2.2 _ hD n Λ hn hΛ
  rw [hlaw]
  -- the height
  obtain ⟨E, hE⟩ : ∃ t : ℝ, t = w.re := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ t : ℝ, t = |w.im| := ⟨_, rfl⟩
  rw [← hη] at hwim hwim1 ⊢
  rw [← hE] at hwre
  have hwz : w = (E : ℂ) + (η : ℂ) * Complex.I ∨ w = conj ((E : ℂ) + (η : ℂ) * Complex.I) := by
    rcases le_or_gt 0 w.im with h | h
    · left
      rw [hE, hη, abs_of_nonneg h, Complex.re_add_im]
    · right
      rw [hE, hη, abs_of_neg h]
      apply Complex.ext <;> simp
  obtain ⟨h, hh⟩ : ∃ t : ℝ, t = η ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := hh ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hwim hwim1 (by norm_num)
  have hh0 : 0 < h := one_pos.trans_le hh1
  have hh2 : h ^ 2 = η⁻¹ := by
    rw [hh, ← Real.rpow_mul_natCast hwim.le, ← Real.rpow_neg_one]
    norm_num
  have hη3 : (η ^ 3)⁻¹ = h ^ 6 := by
    rw [← inv_pow, ← hh2, ← pow_mul]
  have hηp : η ^ (-((k : ℝ) + 3 / 2)) = h ^ (2 * k + 3) := by
    rw [hh, ← Real.rpow_mul_natCast hwim.le]
    congr 1
    push_cast
    ring
  have hhp : 1 ≤ h ^ (2 * k + 3) := one_le_pow₀ hh1
  obtain ⟨n, hn⟩ : ∃ t : ℕ, t = ⌈(max h h₀) ^ 6⌉₊ := ⟨_, rfl⟩
  have hmax : 2 ≤ max h h₀ := hh₀2.trans (le_max_right _ _)
  have hnle : (max h h₀) ^ 6 ≤ (n : ℝ) := hn ▸ Nat.le_ceil _
  have hn8 : 8 ≤ n := by
    have h1 : (2 : ℝ) ^ 6 ≤ n := (pow_le_pow_left₀ zero_le_two hmax 6).trans hnle
    have h2 : 2 ^ 6 ≤ n := by exact_mod_cast h1
    omega
  have hηn : (η ^ 3)⁻¹ ≤ (n : ℝ) := by
    rw [hη3]
    exact (pow_le_pow_left₀ hh0.le (le_max_left _ _) 6).trans hnle
  obtain ⟨K₀, hK₀⟩ : ∃ t : ℕ, t = n / 4 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K₀ := by omega
  have hηK : (η ^ 3)⁻¹ ≤ 8 * (K₀ : ℝ) := by
    refine hηn.trans ?_
    have h : n ≤ 8 * K₀ := by omega
    exact_mod_cast h
  have htotal := htot M hM1 S x₀ hcutS K₀ hK1 E η hwim hwim1 hηK w hwz
  suffices hin : ∫⁻ ω, ∑ x ∈ ballS x₀ K₀, ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) *
      mass w x₀ x (S.H ω)) ∂S.P ≤ ENNReal.ofReal ((CL + CS) * h ^ (2 * k + 3)) by
    refine (htotal _ hin).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (add_nonneg hCL0 hCS0) (pow_nonneg hh0.le _)) hA, hηp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_mul (CL + CS)]
    exact add_le_add le_rfl (le_mul_of_one_le_right hA hhp)
  have hw0 : w.im ≠ 0 := abs_pos.1 (hη ▸ hwim)
  have hwim' : |w.im| = η := hη.symm
  by_cases hreg : h₀ ≤ h
  swap
  · -- below `J₀^{50}`: the trivial bound
    have hhh : h < h₀ := not_le.1 hreg
    have hnn₀ : n = n₀ := by rw [hn, hn₀, max_eq_right hhh.le]
    have hpt : ∀ᵐ ω ∂S.P, ∑ x ∈ ballS x₀ K₀, ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) *
        mass w x₀ x (S.H ω)) ≤ ENNReal.ofReal CS := by
      refine S.good.mono fun ω g => ?_
      have hnn : ∀ x ∈ ballS x₀ K₀, 0 ≤ (1 + Site.norm (x - x₀)) ^ (2 * k) * mass w x₀ x (S.H ω) := fun x _ =>
        mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (mass_nonneg _ _ _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∀ x ∈ ballS x₀ K₀, (1 + Site.norm (x - x₀)) ^ (2 * k) * mass w x₀ x (S.H ω) ≤
          (5 * (n₀ : ℝ)) ^ (2 * k) * mass w x₀ x (S.H ω) := by
        intro x hx
        refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _ _ _ _)
        refine weight_le_of_mem_ballS k hx ?_
        omega
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, hCS]
      refine mul_le_mul_of_nonneg_left ((sum_mass_le g hw0 _ _).trans ?_) (by positivity)
      rw [hwim', ← hh2, ← pow_mul]
      exact pow_le_pow_left₀ hh0.le hhh.le _
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (le_add_of_nonneg_left hCL0).trans (le_mul_of_one_le_right (add_nonneg hCL0 hCS0) hhp)
  -- above `J₀^{50}`: the induction, the long profile and the cut
  have hnn : n = ⌈h ^ 6⌉₊ := by rw [hn, max_eq_left hreg]
  obtain ⟨j, hj1, hj2⟩ := exists_level_fifty hB2 (fun j => le_trans (by norm_num) (hJ j).2.1) (hh₀ ▸ hreg)
  obtain ⟨J, hJd⟩ : ∃ t : ℝ, t = lengthJ M p.B j := ⟨_, rfl⟩
  rw [← hJd] at hj1 hj2
  obtain ⟨hJL, hJ3, hJlog, hJ6⟩ := hJ j
  rw [← hJd] at hJL hJ3 hJlog hJ6
  have hMJν : (M : ℝ) ≤ J ^ p.ν₀ := hJd ▸ hMJ j
  have hJ1 : 1 ≤ J := le_trans (by norm_num) hJ3
  have hJ0' : 0 < J := one_pos.trans_le hJ1
  have hJν : J ^ p.ν₀ ≤ J := (Real.rpow_le_rpow_of_exponent_le hJ1 hν1).trans_eq (Real.rpow_one J)
  have h6n : h ^ 6 ≤ (n : ℝ) := hnn ▸ Nat.le_ceil _
  have hJ300 : J ^ 300 ≤ (n : ℝ) := by
    refine le_trans ?_ h6n
    rw [show 300 = 50 * 6 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj1 6
  have hJ90 : J ^ (90 : ℝ) ≤ (n : ℝ) := by
    rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_right₀ hJ1 (by norm_num)).trans hJ300
  have hJn : J ≤ (n : ℝ) := (le_self_pow₀ hJ1 (by norm_num)).trans hJ300
  have hnJ : (n : ℝ) ≤ 2 * J ^ (300 * p.B) := by
    have h1 : h ^ 6 ≤ J ^ (300 * p.B) := by
      refine (pow_le_pow_left₀ hh0.le hj2.le 6).trans_eq ?_
      rw [← pow_mul, ← Real.rpow_mul_natCast hJ0'.le]
      congr 1
      push_cast
      ring
    have h2 : (n : ℝ) ≤ h ^ 6 + 1 := hnn ▸ (Nat.ceil_lt_add_one (pow_nonneg hh0.le 6)).le
    have h3 : 1 ≤ h ^ 6 := one_le_pow₀ hh1
    linarith only [h1, h2, h3]
  have hJB : J ≤ J ^ (300 * p.B) :=
    (Real.rpow_one J).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith only [hBbig]))
  have hnB3 : (n : ℝ) ≤ J ^ (p.B ^ 3) := by
    refine hnJ.trans ?_
    have h1 : 2 * J ^ (300 * p.B) ≤ J ^ (300 * p.B + 1) := by
      rw [Real.rpow_add_one hJ0'.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hJ3) (Real.rpow_nonneg hJ0'.le _)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 ?_)
    have h2 : 301 ≤ p.B ^ 2 := by nlinarith only [hBbig]
    have h3 : 301 * p.B ≤ p.B ^ 2 * p.B := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hB1)
    have e : p.B ^ 3 = p.B ^ 2 * p.B := by ring
    linarith only [h3, e, hB1]
  have hηh : η = (h ^ 2)⁻¹ := by rw [hh2, inv_inv]
  have hηJ : η ≤ J ^ (-10 : ℝ) := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJ0'.le, Real.rpow_natCast, hηh]
    refine inv_anti₀ (pow_pos hJ0' _) ?_
    refine (pow_le_pow_right₀ hJ1 (show 10 ≤ 50 * 2 by norm_num)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj1 2
  have hn2η : (n : ℝ) ^ (-2 : ℝ) ≤ η := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, hηh]
    refine inv_anti₀ (pow_pos hh0 _) ?_
    refine (pow_le_pow_right₀ hh1 (show 2 ≤ 6 * 2 by norm_num)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hh0.le _) h6n 2
  have hheight : heightLength 0 η = h := by rw [heightLength, zero_add, hh]
  have hJ40 : J ^ (40 : ℝ) ≤ heightLength 0 η := by
    rw [hheight, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_right₀ hJ1 (by norm_num)).trans hj1
  have hsetup : M6.IsInitialSetup p.ν₀ J n M := by
    refine ⟨le_trans (by norm_num) hJ3, hν0, hν16', hJ90, max_le hMJν ?_⟩
    have hn0 : (0 : ℝ) < n := hJ0'.trans_le hJn
    have h1 : (n : ℝ) + M ≤ 3 * J ^ (300 * p.B) := by
      have h2 : (M : ℝ) ≤ J ^ (300 * p.B) := hMJν.trans (hJν.trans hJB)
      linarith only [hnJ, h2]
    refine (Real.log_le_log (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg _)) h1).trans ?_
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hJ0' _).ne', Real.log_rpow hJ0']
    have h3 : Real.log 3 ≤ Real.log J := Real.log_le_log (by norm_num) hJ3
    have h4 : 0 ≤ Real.log J := Real.log_nonneg hJ1
    have h5 : Real.log J ≤ 300 * p.B * Real.log J := le_mul_of_one_le_left h4 (by linarith only [hB1])
    linarith only [h3, h5, hJlog]
  obtain ⟨a₀, ha₀⟩ : ∃ t : Fin 3 → ℤ, t = fun i => x₀ i - ((n / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ t : Finset Site, t = cube a₀ n := ⟨_, rfl⟩
  have hΛc : IsCubeOfSide Λ n := ⟨a₀, hΛ⟩
  have hne : Nonempty Λ := by
    have h1 : Fintype.card Λ = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛc
    exact Fintype.card_pos_iff.1 (h1 ▸ pow_pos (by omega) 3)
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0' _)
  have h06 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have h3ℓ : 3 * (ellOf J : ℝ) ≤ J := by
    have h1 : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := by
      unfold ellOf Numbers.cellExp
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0'.le _)).le
    have h2 : 6 * J ^ (0.6 : ℝ) ≤ J ^ (0.4 : ℝ) * J ^ (0.6 : ℝ) :=
      mul_le_mul_of_nonneg_right hJ6 (Real.rpow_nonneg hJ0'.le _)
    have h3 : J ^ (0.4 : ℝ) * J ^ (0.6 : ℝ) = J := by
      rw [← Real.rpow_add hJ0']
      norm_num
    linarith only [h1, h2, h3, h06]
  have hℓn : ellOf J ≤ n := by
    have h1 : (ellOf J : ℝ) ≤ n := by
      have h2 : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
      linarith only [h3ℓ, hJn, h2]
    exact_mod_cast h1
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 := by
    rw [hΛ]
    exact QD.Lib.LevelGrid.exists_isGridOfLevel a₀ hℓ0 hℓn
  have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ J := by
    refine le_trans ?_ h3ℓ
    exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
  have hzmk : (⟨E, η⟩ : ℂ) = (E : ℂ) + (η : ℂ) * Complex.I := Complex.mk_eq_add_mul_I E η
  have hdatum : IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 [⟨E, η⟩] := by
    unfold IsDatumAtLevel IsDatum Numbers.minSideExp Numbers.paramExp
    rw [← hJd]
    refine ⟨hΛc, hJ90, hnB3, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc ha hb hCb M j hwre, h𝒢, by simp,
      η, hn2η, hηJ, fun z hz => ?_⟩
    rw [List.mem_singleton] at hz
    subst hz
    refine ⟨rfl, ?_⟩
    rw [sub_self, abs_zero]
    exact Real.rpow_nonneg hJ0'.le _
  -- the blocks of the cube resolvent
  obtain ⟨pf, hpf⟩ : ∃ f : Site → Site → ℝ, f = fun x y => J ^ (25 : ℝ) * profile Cpr kq h x y := ⟨_, rfl⟩
  have hpfs : ∀ x y, pf x y = pf y x := by
    intro x y
    have e : supDist x y = supDist y x := by
      unfold supDist
      exact Finset.sup_congr rfl fun i _ => by omega
    rw [hpf]
    dsimp only
    unfold profile
    rw [e]
  have hbad : S.P {ω | ¬ ∀ x y : Λ, matOpNorm (block (S.H1 Λ ω -
        ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ x y) ≤ pf x.1 y.1} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D₀)) + ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
    have hind := (hI M hMI c hc hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 [⟨E, η⟩] hdatum).1
    rw [← hJd] at hind
    have hlong := hL M hML J hJL n hsetup Λ hΛc c hc hdeg 𝒢 hdiam E η hwre hwim hn2η hηJ hJ40 Ω mΩ P ℱ W hW
    rw [hheight, hzmk] at hlong
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add hind hlong))
    by_cases hgood : GoodAtLevel Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG c j E 𝒢 [⟨E, η⟩]
        (errorBoundA M p.B Ca j) (errorBoundE M p.B Ce p.γ₃ j)
        (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)
    swap
    · exact Or.inl hgood
    refine Or.inr ⟨?_, ?_⟩
    · unfold GoodAtLevel at hgood
      obtain ⟨hH, hr, g, -, -, gZ, hsol, hcl⟩ := hgood
      rw [← hJd] at hsol hcl
      rw [← hzmk, ← hkq]
      exact QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses (μ := μ) hH hr hsol hcl hJ1 hν0.le
        (zero_le_one.trans hCpr) (hkq ▸ Nat.cast_nonneg _) hform hsame
    · rw [hpf] at hω
      exact hω
  -- the inner ball
  have hcutΛ := hcutS n Λ (by omega) hΛc
  have hin := hinner M hM1 S x₀ n hn8 Λ (by rw [hΛ, ha₀]) hcutΛ E η hwim hwim1 hηn w hwz pf hpfs _ hbad
  rw [← hK₀] at hin
  refine hin.trans ?_
  have hsum : ∑ x ∈ ballS x₀ K₀, (1 + Site.norm (x - x₀)) ^ (2 * k) * pf x x₀ ^ 2 ≤
      54 * 4 ^ k * (Cpr * kq) ^ (2 * k + 2) * h ^ (2 * k + 3) := by
    have hL1 : 1 ≤ Cpr * kq * h := by
      have h1 : (1 : ℝ) ≤ kq := by
        have h : 1 ≤ kq := by omega
        exact_mod_cast h
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpr h1) hh1
    have hq : 2 * (k : ℝ) + 4 ≤ kq := by exact_mod_cast hkqk
    have h1 : ∀ x ∈ ballS x₀ K₀, (1 + Site.norm (x - x₀)) ^ (2 * k) * pf x x₀ ^ 2 ≤
        (4 ^ k * (J ^ (25 : ℝ)) ^ 2) * ((1 + (supDist x x₀ : ℝ)) ^ (2 * k) * profile Cpr kq h x x₀ ^ 2) := by
      intro x _
      have h2 : (1 + Site.norm (x - x₀)) ^ (2 * k) ≤ 4 ^ k * (1 + (supDist x x₀ : ℝ)) ^ (2 * k) := by
        have h3 := QD.Lib.SampleSum.siteNorm_sub_le x x₀
        have h4 : (0 : ℝ) ≤ supDist x x₀ := Nat.cast_nonneg _
        have e : (4 : ℝ) ^ k * (1 + (supDist x x₀ : ℝ)) ^ (2 * k) = (2 * (1 + (supDist x x₀ : ℝ))) ^ (2 * k) := by
          rw [mul_pow, pow_mul (2 : ℝ)]
          norm_num
        rw [e]
        have h5 : 1 + Site.norm (x - x₀) ≤ 2 * (1 + (supDist x x₀ : ℝ)) := by linarith only [h3, h4]
        have h6 : 0 ≤ 1 + Site.norm (x - x₀) := add_nonneg zero_le_one (norm_nonneg _)
        exact pow_le_pow_left₀ h6 h5 _
      rw [hpf]
      dsimp only
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_weight_profile_sq_le hL1 k hq (ballS x₀ K₀) x₀) (by positivity)).trans ?_
    have h50 : (J ^ (25 : ℝ)) ^ 2 ≤ h := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      exact hj1
    have e : 4 ^ k * (J ^ (25 : ℝ)) ^ 2 * (54 * (Cpr * kq * h) ^ (2 * k + 2)) =
        (54 * 4 ^ k * (Cpr * kq) ^ (2 * k + 2)) * ((J ^ (25 : ℝ)) ^ 2 * h ^ (2 * k + 2)) := by
      rw [mul_pow (Cpr * (kq : ℝ))]
      ring
    have e2 : h ^ (2 * k + 3) = h * h ^ (2 * k + 2) := by
      rw [← pow_succ']
    rw [e, e2]
    have : 0 ≤ Cpr := zero_le_one.trans hCpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h50 (pow_nonneg hh0.le _)) (by positivity)
  have hη2 : η⁻¹ ^ 2 ≤ (n : ℝ) := by
    refine le_trans ?_ hηn
    rw [← inv_pow]
    exact pow_le_pow_right₀ ((one_le_inv₀ hwim).2 hwim1) (by norm_num)
  have hn0 : (0 : ℝ) < n := hJ0'.trans_le hJn
  have hn1 : (1 : ℝ) ≤ n := hJ1.trans hJn
  have hU : (5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 ≤ 25 ^ k * (n : ℝ) ^ (2 * k + 1) := by
    have e : (5 * (n : ℝ)) ^ (2 * k) = 25 ^ k * (n : ℝ) ^ (2 * k) := by
      rw [mul_pow, pow_mul (5 : ℝ)]
      norm_num
    rw [e, mul_assoc, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη2 (by positivity)) (by positivity)
  have hbad1 : (5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 * (n : ℝ) ^ (-D₀) ≤ 25 ^ k := by
    have h1 : (n : ℝ) ^ (-D₀) ≤ ((n : ℝ) ^ (2 * k + 4))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (hD₀d ▸ le_max_right _ _))
    refine (mul_le_mul hU h1 (Real.rpow_nonneg hn0.le _) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hn0 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
  have hbad2 : (5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 * Real.exp (-(J ^ (0.00003 : ℝ))) ≤
      25 ^ k * 2 ^ (2 * k + 1) * E₁ := by
    have h1 : (n : ℝ) ^ (2 * k + 1) ≤ 2 ^ (2 * k + 1) * J ^ (300 * p.B * (2 * k + 1)) := by
      refine (pow_le_pow_left₀ hn0.le hnJ _).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hJ0'.le]
      congr 2
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_right (hU.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (Real.exp_pos _).le).trans ?_
    have h2 := hexp J hJ1
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hU0 : 0 ≤ (5 * (n : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 := by positivity
  have hsum0 : 0 ≤ ∑ x ∈ ballS x₀ K₀, (1 + Site.norm (x - x₀)) ^ (2 * k) * pf x x₀ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (sq_nonneg _)
  have hn0' : 0 ≤ (n : ℝ) ^ (-D₀) := Real.rpow_nonneg hn0.le _
  rw [mul_add, ← ENNReal.ofReal_mul hU0, ← ENNReal.ofReal_mul hU0,
    ← ENNReal.ofReal_add (mul_nonneg hU0 hn0') (mul_nonneg hU0 (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg zero_le_two hsum0) hBi)
      (add_nonneg (mul_nonneg hU0 hn0') (mul_nonneg hU0 (Real.exp_pos _).le))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfin : C1 * h ^ (2 * k + 3) + (Bi + 25 ^ k + 25 ^ k * 2 ^ (2 * k + 1) * E₁) ≤ CL * h ^ (2 * k + 3) := by
    have h1 : Bi + 25 ^ k + 25 ^ k * 2 ^ (2 * k + 1) * E₁ ≤
        (Bi + 25 ^ k + 25 ^ k * 2 ^ (2 * k + 1) * E₁) * h ^ (2 * k + 3) := le_mul_of_one_le_right (by positivity) hhp
    refine (add_le_add le_rfl h1).trans_eq ?_
    rw [hCL]
    ring
  have h2 : 2 * ∑ x ∈ ballS x₀ K₀, (1 + Site.norm (x - x₀)) ^ (2 * k) * pf x x₀ ^ 2 ≤ C1 * h ^ (2 * k + 3) := by
    refine (mul_le_mul_of_nonneg_left hsum zero_le_two).trans_eq ?_
    rw [hC1]
    ring
  have h3 : CL * h ^ (2 * k + 3) ≤ (CL + CS) * h ^ (2 * k + 3) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCS0) (pow_nonneg hh0.le _)
  linarith only [hfin, h2, h3, hbad1, hbad2]

end QD.IncrementsColumns
