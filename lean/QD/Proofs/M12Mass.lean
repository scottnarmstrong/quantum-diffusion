module

public import QD.Statements.M12.M12Mass
public import QD.Statements.M10.PBoundary
public import QD.Statements.M11.PHomog
public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.Propagation
public import QD.Proofs.M12Mass.Combine
public import QD.Proofs.M12Mass.Integrate
public import QD.Proofs.M12Mass.Flow
public import QD.Proofs.M12Mass.Numerics
public import QD.Lib.BrownianExists
public import QD.Lib.LevelGrid
public import QD.Lib.ParamEvent
public import QD.Lib.RealFactors
public import QD.Lib.M9CellsShared

/-!
# Lemma 17.5: the mean mass and the mean boundary density

`ρ_J = 𝔼 Im Tr G_{00}(E+i0)/(M v_*(E)) + O(J^{-1/4})`.

For each conductance field the mass at the centre of the auxiliary cube is compared, on one Brownian family, with the average over
the central box of the boundary traces of the lattice matrix at time one; the difference of the Gaussian means is then integrated
over the conductances, and stationarity moves every site of the box to the origin. The inputs Proposition 15.2 and Proposition
11.1 are
not used (`ManycentersClaim` contains the boundary comparison and Proposition 11.6 the event of the propagation).
-/

public section

open MeasureTheory ProbabilityTheory Filter UnboundedSpectral
open scoped Matrix NNReal ENNReal

namespace QD.M12Mass

open QD.Lib.BrownianIncrementLaw QD.Lib.LatticeNoise QD.Lib.ResolventLimit

theorem proof : QD.Endnorm.Stmt → QD.PBoundary.Stmt → QD.PCut.Stmt → QD.PHomog.Stmt → QD.Longprofile.Stmt →
    QD.Paramchange.Stmt → QD.PPositivity.Stmt → QD.Propagation.Stmt → QD.Induction.Stmt → QD.ManycentersClaim.Stmt →
    QD.M12Mass.Stmt := by
  intro hEN _ hCut hHom hLP hPC hPos _ hInd hMany cstar hc0 hc12 lo hi hlo hle hhi
  obtain ⟨Cpr, hCpr, ν1, γ1, hν1, hγ1, Ce1, q1, m1, k1⟩ := regular_event hEN hInd hlo hle hhi hc0 hc12
  obtain ⟨ν2, γ2, hν2, hγ2, Ce2, q2, m2, k2⟩ := many_event hMany hlo hle hhi hc0 hc12
  obtain ⟨ν3, γ3, hν3, hγ3, Ce3, q3, m3, k3⟩ := moment_event hPos hlo hle hhi hc0 hc12
  obtain ⟨ν4, γ4, hν4, hγ4, Ce4, q4, m4, k4⟩ := hHom cstar hc0 hc12 lo hi hlo hle hhi
  obtain ⟨Cc, cc, hCc, hcc, CD, hcut⟩ := cut_event hCut
  obtain ⟨h₀, hpar⟩ := QD.Lib.ParamEvent.param_facts hPC
  obtain ⟨qs, hqsdef⟩ : ∃ qs : ℝ → ℕ, ∀ t (h : 0 < t), qs t = (flow_event hLP hlo hle hhi hc0 hc12 hCpr h).choose :=
    ⟨fun t => if h : 0 < t then (flow_event hLP hlo hle hhi hc0 hc12 hCpr h).choose else 0, fun _ h => dite_eq_left h⟩
  refine ⟨min (min ν1 ν2) (min ν3 ν4), min (min γ1 γ2) (min γ3 γ4), lt_min (lt_min hν1 hν2) (lt_min hν3 hν4),
    lt_min (lt_min hγ1 hγ2) (lt_min hγ3 hγ4),
    fun x y z => max (max (max (Ce1 x y z) (Ce2 x y z)) (max (Ce3 x y z) (Ce4 x y z))) 1,
    fun t => max (max (max (q1 t) (q2 t)) (max (q3 t) (q4 t))) (max (qs t : ℝ) (10 ^ 15)),
    fun t => max (max (m1 t) (m2 t)) (max (m3 t) (m4 t)), ?_⟩
  intro p hp h1 h2 h3 h4 hν hγ Cemp hCemp hq hqm hm B μ Rdep hμ
  have hμP : IsProbabilityMeasure μ := hμ.1
  have hstat : IsStationary μ := hμ.2.2.2.2.1
  have hell := hμ.2.2.2.2.2.2
  have hCemp0 : 0 < Cemp := one_pos.trans_le ((le_max_right _ _).trans hCemp)
  have hC4 := (le_max_left _ _).trans hCemp
  have hq4 := (le_max_left _ _).trans hq
  obtain ⟨CG, hCG, M1, e1⟩ := k1 p hp h1 h2 h3 h4 (hν.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) Cemp
    (((le_max_left _ _).trans (le_max_left _ _)).trans hC4) (((le_max_left _ _).trans (le_max_left _ _)).trans hq4) hqm
    (((le_max_left _ _).trans (le_max_left _ _)).trans hm)
  obtain ⟨Cmb, hCmb, M2, CDm, hCDm, e2⟩ := k2 p hp h1 h2 h3 h4 (hν.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) Cemp
    (((le_max_right _ _).trans (le_max_left _ _)).trans hC4) (((le_max_right _ _).trans (le_max_left _ _)).trans hq4) hqm
    (((le_max_right _ _).trans (le_max_left _ _)).trans hm)
  obtain ⟨M3, Cm, hCm, e3⟩ := k3 p hp h1 h2 h3 h4 (hν.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Cemp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hC4) (((le_max_left _ _).trans (le_max_right _ _)).trans hq4) hqm
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
  obtain ⟨_C4, e4⟩ := k4 p hp h1 h2 h3 h4 (hν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Cemp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hC4) (((le_max_right _ _).trans (le_max_right _ _)).trans hq4) hqm
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  obtain ⟨M4, e4⟩ := e4 Rdep
  -- the integer parameters and the thresholds of Proposition 11.6
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k0, hk0⟩ := h3
  have hqs : qs Cemp ≤ k := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
    rw [hk] at h
    exact_mod_cast h
  have hk15 : (10 : ℝ) ^ 15 ≤ k := hk ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans hq
  have hk8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k := by
    have h := mul_le_mul_of_nonneg_left hk15 (show (0 : ℝ) ≤ 10 ^ (-6 : ℤ) by positivity)
    refine lt_of_lt_of_le ?_ h
    norm_num
  have hk13 : (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < k0 := by
    have h := hp.2.2.2.2.1
    rw [hk, hk0] at h
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    rw [add_comm]
    exact add_le_add le_rfl (le_max_left _ _)
  have hflow := (flow_event hLP hlo hle hhi hc0 hc12 hCpr hCemp0).choose_spec k (hqsdef Cemp hCemp0 ▸ hqs) hk8 k0 hk13
  obtain ⟨μ₀, hμ₀, hflow⟩ := hflow
  have hν0 : 0 < p.ν₀ := hp.1
  have hν16 : p.ν₀ ≤ (10 : ℝ) ^ (-16 : ℝ) := by
    refine hp.2.1.trans_eq ?_
    rw [← Real.rpow_intCast]
    norm_num
  have hνs : p.ν₀ ≤ 0.001 := hp.2.1.trans (by norm_num)
  obtain ⟨Mfl, Jfl, hflow⟩ := hflow p.ν₀ hν0 hν16
  -- the lower bound of `v_*`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max |lo| |hi| := ⟨_, rfl⟩
  have hA2 : A < 2 := hA ▸ max_lt (abs_lt.2 ⟨hlo, hle.trans_lt hhi⟩) (abs_lt.2 ⟨hlo.trans_le hle, hhi⟩)
  have hEA : ∀ E ∈ Set.Icc lo hi, |E| ≤ A := fun E hE => hA ▸ abs_le_max_abs_abs hE.1 hE.2
  obtain ⟨v0, hv0d⟩ : ∃ v0 : ℝ, v0 = √(4 - A ^ 2) / 2 := ⟨_, rfl⟩
  have hv : ∀ E ∈ Set.Icc lo hi, 0 < v0 ∧ v0 ≤ vStarReal E := fun E hE =>
    hv0d ▸ ⟨(QD.Lib.RealFactors.msc_im_lower (hEA E hE) hA2).1, (QD.Lib.RealFactors.msc_im_lower (hEA E hE) hA2).2.1⟩
  have hv00 : 0 < v0 := (hv lo (Set.left_mem_Icc.2 hle)).1
  have hB2 : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp ⟨k, hk⟩).2.2.2.1
  have hB1 : 1 ≤ p.B := one_le_two.trans hB2
  -- "for large `M`"
  have hJev := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
    ((eventually_J h₀ Jfl p.ν₀ hν0).and (eventually_cut Cc cc CD hCc.le hcc))
  have hMev : ∀ᶠ M : ℕ in atTop, (M1 ≤ M ∧ M2 ≤ M ∧ M3 ≤ M ∧ M4 ≤ M) ∧ Mfl ≤ (M : ℝ) :=
    ((eventually_ge_atTop M1).and ((eventually_ge_atTop M2).and ((eventually_ge_atTop M3).and
      (eventually_ge_atTop M4)))).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop Mfl)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hJev.and ((QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0).and
    ((QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 one_pos).and
    ((eventually_M (CG := CG) hv00 hμ₀).and hMev))))
  refine ⟨(4 + Cmb) / v0 + 3 * (3 + CDm) + Cm / v0 ^ 2, M₀, fun M hM E hE j => ?_⟩
  intro J sol hsol Ω _ P _ c H hPc hH Φ hΦ Bf hBf
  obtain ⟨hJall, hMJν, hMJ1, ⟨hM1le, hρ0, hρ1, hρ, hμle⟩, ⟨hM1', hM2', hM3', hM4'⟩, hMfl⟩ := hM₀ M hM
  obtain ⟨⟨hJh, hJfl, hJ3, hJlog, hJexp, hJℓ⟩, hJcut⟩ := hJall j
  have hM0 : 0 < M := hM1le
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hMJ : (M : ℝ) ≤ J := (hMJ1 j).trans_eq (Real.rpow_one _)
  -- the auxiliary cube and its grid
  obtain ⟨a, hΛa, hmem⟩ := exists_corner J
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈J ^ (100 : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hn] at hΛa hmem
  have e100 : J ^ (100 : ℝ) = J ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have hn100 : J ^ (100 : ℕ) ≤ n := by
    rw [hn, ← e100]
    exact Nat.le_ceil _
  have hJn : J ≤ n := (le_self_pow₀ hJ1 (by norm_num)).trans hn100
  have hnlt : (n : ℝ) < J ^ (100 : ℕ) + 1 := by
    rw [hn, ← e100]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)
  have hn101 : (n : ℝ) ≤ J ^ (101 : ℕ) := by
    have h2 : (1 : ℝ) ≤ J ^ (100 : ℕ) := one_le_pow₀ hJ1
    have h3 : 2 * J ^ (100 : ℕ) ≤ J * J ^ (100 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [pow_succ' J 100]
    linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := hJ1.trans hJn
    exact_mod_cast this
  have hℓR : (ellOf J : ℝ) ≤ J + 1 := by
    have k2 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
    have k3 : J ^ Numbers.cellExp ≤ J := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
      unfold Numbers.cellExp
      norm_num
    linarith
  have hbig : 100 * J ≤ J ^ (100 : ℕ) := by
    have h1 : (100 : ℝ) ≤ J ^ (99 : ℕ) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hJ3 99)
      norm_num
    rw [pow_succ J 99]
    exact mul_le_mul_of_nonneg_right h1 hJ0.le
  have hℓn : ellOf J + 1 ≤ n := by
    have : ((ellOf J + 1 : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast this
  have hcube : IsCubeOfSide (cube a n) n := ⟨a, rfl⟩
  have hin : ∀ y : Site, supDist y 0 ≤ 2 * ellOf J → y ∈ cube a n := by
    intro y hy
    refine hmem _ y ?_ hy
    have : ((2 * (2 * ellOf J) + 3 : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast this
  have h0 : (0 : Site) ∈ cube a n := hin 0 (by
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)
  have : Nonempty (cube a n) := ⟨⟨0, h0⟩⟩
  have hTne : (centre (cube a n) (ellOf J)).Nonempty := ⟨⟨0, h0⟩, mem_centre.2 (by
    change supDist (0 : Site) 0 ≤ ellOf J
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)⟩
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  obtain ⟨𝒢, hgrid⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel a hℓ0 (Nat.le_of_succ_le hℓn)
  -- the estimate at each field
  have hint : Integrable (fun ω => auxMass sol E J ω 0) (inputLaw μ) :=
    (e4 μ hμ M hM4' E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hE) j sol hsol).1
  obtain ⟨μe, hμe⟩ : ∃ μe : ℝ, μe = CG * (M : ℝ) ^ (-(0.41 : ℝ)) + CG * (M : ℝ) ^ (-(0.43 : ℝ)) := ⟨_, rfl⟩
  have hCG0 : 0 < CG := one_pos.trans_le hCG
  have hM0R : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hterm : ∀ t : ℝ, 0 ≤ CG * (M : ℝ) ^ t := fun t => mul_nonneg hCG0.le (Real.rpow_nonneg hM0R.le _)
  have hμe0 : 0 < μe :=
    hμe ▸ add_pos_of_pos_of_nonneg (mul_pos hCG0 (Real.rpow_pos_of_pos hM0R _)) (hterm _)
  have hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μe := by
    rw [hμe]
    unfold Numbers.formBoundExp
    exact le_add_of_nonneg_right (hterm _)
  have hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μe := by
    rw [hμe]
    unfold Numbers.sameSignExp
    exact le_add_of_nonneg_left (hterm _)
  have h7 : J ^ (-7 : ℝ) ≤ (M : ℝ) ^ (-(0.45 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos hM0R hMJ (by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1le) (by norm_num)
  have hfield : ∀ᵐ c' ∂μ, Integrable (fun w => auxMass sol E J (c', w) 0) (stdGauss (LatticeDirection M)) →
      (∀ᵐ w ∂(stdGauss (LatticeDirection M)), QD.Lib.ResolventLimit.Good (noiseMatrix c' w)) ∧
      (∫⁻ w, ENNReal.ofReal (bField E (c', w) ^ 2) ∂(stdGauss (LatticeDirection M)) ≤ ENNReal.ofReal Cm) ∧
      Integrable (fun w => avgField (centre (cube a n) (ellOf J)) E (c', w)) (stdGauss (LatticeDirection M)) ∧
      |(∫ w, auxMass sol E J (c', w) 0 ∂(stdGauss (LatticeDirection M))) -
          ∫ w, avgField (centre (cube a n) (ellOf J)) E (c', w) ∂(stdGauss (LatticeDirection M))| ≤
        ((4 + Cmb) / v0 + 3 * (3 + CDm) + Cm / v0 ^ 2) * J ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [hell] with c' hc' hintc
    obtain ⟨hcf, hdeg⟩ := hc'
    obtain ⟨Ω₁, mΩ₁, P₁, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
    have : IsProbabilityMeasure P₁ := hW.1
    obtain ⟨hgood, hc⟩ := hcut hc0 hc12 hcf hdeg hM1le Ω₁ mΩ₁ P₁ ℱ W hW
    obtain ⟨bad3, hb3, f3⟩ := hc n (cube a n) hn1 hcube
    have hn90 : J ^ (90 : ℝ) ≤ n := by
      refine le_trans ?_ (e100 ▸ hn100 : J ^ (100 : ℝ) ≤ n)
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have hnB : (n : ℝ) ≤ J ^ (p.B ^ 3) := by
      refine hn101.trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
      have h90 : 90 ≤ p.b₃ := (QD.Lib.M9CellsShared.parameter_bounds hp ⟨k, hk⟩).2.2.1
      have h1b : 1 ≤ p.b₁ := (QD.Lib.M9CellsShared.parameter_bounds hp ⟨k, hk⟩).1
      have hBig : 300 * 10 ^ 9 * p.b₁ * p.b₃ < p.B := (QD.Lib.M9CellsShared.parameter_bounds hp ⟨k, hk⟩).2.2.2.2
      have h101 : (101 : ℝ) ≤ p.B := by
        have : (101 : ℝ) ≤ 300 * 10 ^ 9 * p.b₁ * p.b₃ := by
          have k1 : (300 * 10 ^ 9 * 1 * 90 : ℝ) ≤ 300 * 10 ^ 9 * p.b₁ * p.b₃ :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1b (by norm_num)) h90 (by norm_num)
              (mul_nonneg (by norm_num) (zero_le_one.trans h1b))
          refine le_trans ?_ k1
          norm_num
        linarith
      push_cast
      exact h101.trans (le_self_pow₀ hB1 (by norm_num))
    obtain ⟨bad1, hb1, aerr, eerr, haerr, f1⟩ := e1 M hM1' c' hcf hdeg Ω₁ mΩ₁ P₁ ℱ W hW j n (cube a n) E 𝒢 hcube
      hn90 hnB hE hgrid
    have hsetup : M6.IsInitialSetup p.ν₀ J n M := by
      refine ⟨by linarith, hν0, hν16, hn90, max_le (hMJν j) ?_⟩
      have hMn : (n : ℝ) + M ≤ J ^ (101 : ℕ) := by
        have h2 : J ≤ J ^ (100 : ℕ) := le_self_pow₀ hJ1 (by norm_num)
        have h3 : 3 * J ^ (100 : ℕ) ≤ J * J ^ (100 : ℕ) := mul_le_mul_of_nonneg_right hJ3 (by positivity)
        have h4 : (1 : ℝ) ≤ J ^ (100 : ℕ) := one_le_pow₀ hJ1
        rw [pow_succ' J 100]
        linarith
      refine (Real.log_le_log (add_pos_of_pos_of_nonneg (hJ0.trans_le hJn) hM0R.le) hMn).trans ?_
      rw [Real.log_pow]
      exact hJlog
    obtain ⟨bad2, hb2, f2⟩ := hflow M hMfl J hJfl n hsetup (cube a n) hcube c' hcf hdeg 𝒢 hgrid E hE μe hμe0
      (hμe ▸ hμle) Ω₁ mΩ₁ P₁ ℱ W hW
    rw [← hk0] at f2
    obtain ⟨X, hX⟩ : ∃ X : Finset Site, X = (centre (cube a n) (ellOf J)).image Subtype.val := ⟨_, rfl⟩
    have hXcard : (X.card : ℝ) ≤ J ^ (2 : ℝ) := by
      have h1 : X.card ≤ (2 * ellOf J + 1) ^ 3 := by
        rw [hX]
        refine Finset.card_image_le.trans ?_
        rw [← card_nbhd_eq hin (y := ⟨0, h0⟩) (mem_centre.2 (by
          change supDist (0 : Site) 0 ≤ ellOf J
          rw [QD.Lib.Walk.supDist_self]
          exact Nat.zero_le _))]
        exact (QD.Lib.SlidingAverage.card_nbhd_cube hℓn h0).2
      refine le_trans ?_ hJℓ
      exact_mod_cast h1
    obtain ⟨bad4, hb4, f4⟩ := e2 M hM2' c' hcf hdeg Ω₁ mΩ₁ P₁ ℱ W hW j X hXcard
    obtain ⟨hbd, hmom⟩ := e3 M hM3' c' hcf hdeg Ω₁ mΩ₁ P₁ ℱ W hW hgood E hE
    have hw1 : Measurable fun ω ι => W ι 1 ω :=
      measurable_pi_iff.2 fun ι => QD.Lib.BrownianIncrementLaw.measurable_W hW ι 1
    have hlat : (fun ω => latticeBM c' W 1 ω) = fun ω => noiseMatrix c' fun ι => W ι 1 ω :=
      funext fun ω => latticeBM_eq_noise c' W ω
    have hlaw : (stdGauss (LatticeDirection M)).map (noiseMatrix c') =
        P₁.map fun ω => noiseMatrix c' fun ι => W ι 1 ω := by
      rw [← hlat, ← hamLaw_eq_map_latticeBM hW c', QD.Lib.LatticeNoise.hamLaw_eq_map_noise]
    have hm1 : Measurable fun ω => noiseMatrix c' fun ι => W ι 1 ω := (measurable_noiseMatrix_right c').comp hw1
    simp only [latticeBM_eq_noise] at hgood hbd hmom f3 f4
    have hgoodγ : ∀ᵐ w ∂(stdGauss (LatticeDirection M)), QD.Lib.ResolventLimit.Good (noiseMatrix c' w) := by
      refine ae_of_ae_map (p := fun h => QD.Lib.ResolventLimit.Good h) (measurable_noiseMatrix_right c').aemeasurable ?_
      rw [hlaw]
      exact (ae_map_iff hm1.aemeasurable measurableSet_good).2 hgood
    have hmomγ : ∫⁻ w, ENNReal.ofReal (bField E (c', w) ^ 2) ∂(stdGauss (LatticeDirection M)) ≤ ENNReal.ofReal Cm := by
      have hm : Measurable fun h : Mat M => ENNReal.ofReal (bT E h ^ 2) := ((measurable_bT E).pow_const 2).ennreal_ofReal
      have e : ∫⁻ w, ENNReal.ofReal (bField E (c', w) ^ 2) ∂(stdGauss (LatticeDirection M)) =
          ∫⁻ ω, ENNReal.ofReal (bT E (noiseMatrix c' fun ι => W ι 1 ω) ^ 2) ∂P₁ := by
        rw [← lintegral_map hm hm1, ← hlaw, lintegral_map hm (measurable_noiseMatrix_right c')]
        rfl
      have e0 : ∀ h : Mat M, shiftMat 0 h = h := fun h => by
        funext a b
        simp only [shiftMat, add_zero, Prod.mk.eta]
      rw [e]
      simpa only [e0] using hmom 0
    have hbad : P₁ (bad1 ∪ bad2 ∪ bad3 ∪ bad4) ≤ ENNReal.ofReal ((3 + CDm) * J ^ (-(1 / 2 : ℝ))) := by
      have hinv : J ^ (-(1 : ℝ)) = J⁻¹ := Real.rpow_neg_one J
      have hn' : (n : ℝ) ^ (-(1 : ℝ)) ≤ J⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ hJ0 hJn
      have hexp : Real.exp (-(J ^ (0.00003 : ℝ))) ≤ J⁻¹ := by
        refine (Real.exp_le_exp.2 (neg_le_neg hJexp)).trans_eq ?_
        rw [Real.exp_neg, Real.exp_log hJ0]
      have h1' := hb1.trans (ENNReal.ofReal_le_ofReal hn')
      have h2' := hb2.trans (ENNReal.ofReal_le_ofReal hexp)
      have h3' := hb3.trans (ENNReal.ofReal_le_ofReal hn')
      rw [hinv] at hb4
      have hJi : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0.le
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add h1' h2')) h3')) hb4).trans ?_)
      rw [← ENNReal.ofReal_add hJi hJi, ← ENNReal.ofReal_add (add_nonneg hJi hJi) hJi,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hJi hJi) hJi) (mul_nonneg hCDm hJi)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : J⁻¹ + J⁻¹ + J⁻¹ + CDm * J⁻¹ = (3 + CDm) * J⁻¹ := by ring
      rw [e, ← hinv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) (by linarith)
    have hpt : ∀ᵐ ω ∂P₁, ω ∉ bad1 ∪ bad2 ∪ bad3 ∪ bad4 →
        |auxMass sol E J (c', fun ι => W ι (timeOf J).toNNReal ω / √((timeOf J).toNNReal : ℝ)) 0 -
          avgField (centre (cube a n) (ellOf J)) E (c', fun ι => W ι 1 ω)| ≤
        (4 + Cmb) / v0 * J ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [hgood, hbd] with ω hg hb hω
      simp only [Set.mem_union, not_or] at hω
      obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hω
      obtain ⟨Φ₁, hΦ₁⟩ := hg.exists_calculus
      have hinput : cubeInputOf c' (fun ι => W ι (timeOf J).toNNReal ω / √((timeOf J).toNNReal : ℝ)) (cube a n)
          (timeOf J) = hermitianBM (walkMatrix c' (cube a n)) W (timeOf J).toNNReal ω := by
        have hs : 0 < (timeOf J).toNNReal := by
          have k : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
          exact Real.toNNReal_pos.2 (sub_pos.2 k)
        rw [QD.Lib.BrownianCubeInput.hermitianBM_eq_cubeInputOf_std c' (cube a n) W hs ω,
          Real.coe_toNNReal _ (Real.toNNReal_pos.1 hs).le]
      refine sample_bound hM0 hc0 hcf hdeg (μ := μe) hJ3 hCpr hν0 hνs ?_ hℓn hΛa hin hv00 (hv E hE).2
        haerr h7 hρ hform hsame hinput hsol (f1 ω w1).1 (f1 ω w1).2 ?_ (f2 ω w2) hg hΦ₁ ?_ ?_ (hb Φ₁ hΦ₁)
      · rw [hk0]
        exact Nat.cast_nonneg _
      · intro g hbr hb' hi ht Z hZ
        obtain ⟨gZ, h1, h2, -⟩ := hpar J hJh hJ0.le hc0 hc12 ⟨a, rfl⟩ hcf hdeg hM0 (f1 ω w1).1.1 hbr hb' hi ht hZ
        exact ⟨gZ, fun z hz => (h1 z hz).1, fun z hz => (h2 z hz).1⟩
      · intro y hy o
        have hfar : ∀ y' : Site, y' ∉ cube a n → J ^ (100 : ℕ) / 4 ≤ (supDist y.1 y' : ℝ) := by
          intro y' hy'
          by_contra hlt
          rw [not_le] at hlt
          refine hy' (hmem (supDist y' 0) y' ?_ le_rfl)
          have htri : supDist y' 0 ≤ supDist y.1 y' + supDist y.1 0 := by
            have h := QD.Lib.Walk.supDist_triangle y' y.1 0
            rwa [QD.Lib.SupDist.supDist_comm y' y.1] at h
          have hy0 : (supDist y.1 0 : ℝ) ≤ ellOf J := by exact_mod_cast mem_centre.1 hy
          have htriR : (supDist y' 0 : ℝ) ≤ supDist y.1 y' + supDist y.1 0 := by exact_mod_cast htri
          have : ((2 * supDist y' 0 + 3 : ℕ) : ℝ) ≤ n := by
            push_cast
            linarith
          exact_mod_cast this
        have key := f3 ω w3 Φ₁ hΦ₁ y o E (J ^ (-12 : ℝ)) (J ^ (100 : ℕ) / 4) (Real.rpow_pos_of_pos hJ0 _)
          (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)) (by positivity) hfar
        refine key.trans ?_
        rw [← e100, hn]
        exact hJcut M hM1le
      · intro y hy B hB
        exact f4 ω w4 y.1 (hX ▸ Finset.mem_image_of_mem _ hy) Φ₁ hΦ₁ E hE B hB
    have hav := field_average hW c' (sol := sol) (E := E) (J := J) (K := (4 + Cmb) / v0) (Kb := 3 + CDm) (Cm := Cm)
      (by linarith) (div_nonneg (by linarith) hv00.le) (by linarith) hCm hρ0 hρ1 hTne (hv00.trans_le (hv E hE).2) hintc
      hbad hpt hmom
    refine ⟨hgoodγ, hmomγ, hav.1, hav.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ0.le _))⟩
    have : Cm / vStarReal E ^ 2 ≤ Cm / v0 ^ 2 :=
      div_le_div_of_nonneg_left hCm (pow_pos hv00 2) (pow_le_pow_left₀ hv00.le (hv E hE).2 2)
    linarith
  -- integration over the conductances and transfer
  have hgoodμ : ∀ᵐ c' ∂μ, ∀ᵐ w ∂(stdGauss (LatticeDirection M)), QD.Lib.ResolventLimit.Good (noiseMatrix c' w) := by
    filter_upwards [hfield, (show Integrable (fun ω => auxMass sol E J ω 0)
      (μ.prod (stdGauss (LatticeDirection M))) from hint).prod_right_ae] with c' h1 h2
    exact (h1 h2).1
  obtain ⟨hb, hmass⟩ := integrate_fields hstat hTne hint (hfield.mono fun c' h hi => (h hi).2)
  obtain ⟨hBint, hBeq⟩ := transfer hM0 hgoodμ hb hPc hH hΦ hBf
  refine ⟨hBint, ?_⟩
  rw [hBeq, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hM0.ne')]
  exact hmass

end QD.M12Mass
