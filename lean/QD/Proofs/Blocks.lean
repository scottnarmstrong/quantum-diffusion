module

public import QD.Proofs.Blocks.Glue9
public import QD.Statements.M17.Blocks
public import QD.Statements.M17.Narrow
public import QD.Statements.M15.Tails
public import QD.Statements.M15.Freeze
public import QD.Statements.M12.PLimit
public import QD.Statements.M11.PHomog
public import QD.Statements.P1.Moments
public import QD.Statements.M10.M10Density
public import QD.Statements.M10.PPositivity
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.CoeffLimitTools
public import QD.Lib.RandomTwo.DiffMatrix
public import QD.Lib.AdmissibleB
public import QD.Lib.HolderContinuity

/-!
# Proof of Proposition 21.1 (Wide filters at two sites)  

## Structure
* `Window`, `Spectral`, `Quad`, `Heat`, `Tests`, `Mesh`, `Integrals`, `Cutoff`, `Events`, `Bridge`, `Step2`, `Chain`,
  `FreezeUse`, `Targ`, `Step2b`, `Step3`, `Far`, `Masses`: analytic lemmas (window `f`, spectral measures, heat flow of the
  cut-off character, test mesh, resolvent event from Proposition 1.1, far parts from Proposition 20.1, step 2 at one energy).
* `Core1`-`Core5`: the deterministic core `core_block` (steps 2-4 of the paper, sup over unit vectors).
* `Num`: the exponents with `z = r^{β/1200}`. `Glue1`: levels, `GoodDM` from Proposition 16.1. `Glue2`: entries from forms.
* `Glue3`: integrability of the integrand (`[a, b]`-supported, weight measurable through the Hölder pair of Proposition
  17.2).
* `Glue4`: the test list `Lf` (`k = 43`) of Proposition 21.4. `Glue5`: `block_final` (`core_block` + numerics).
* `Glue6`: common bounds over `L`, large `r`, admissibility for Proposition 20.1, level facts. `Glue7`: numerics of
  `δ' = r^{-2+β/2}`.
* `Glue8`: `det_datum` (one datum, from the event clauses). `Glue9`: `det_step` (the assertion on the three events).
* this file: the prefix (minima/maxima of the prefixes of Proposition 21.4, Proposition 17.2, Proposition 16.1), the events
  of Proposition 21.4
  (`[window]`, `Lf`), Proposition 20.1 (`L ++ [window]`, time `T + 1`, `νt = β/4`, `ε = β`, `m = 0`, `N = 10`, `D = 3`) and
  `resolvent_whp` (`κ = β/400` on `[(a₀+a)/2, (b+b₀)/2]`), the union bound, and `det_step`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral QD.Lib.DMGood QD.Blocks
open scoped ContDiff

/-- **Proposition 21.1**. -/
theorem QD.Blocks.proof : QD.M10Density.Stmt → QD.Freeze.Stmt → QD.PHomog.Stmt → QD.PLimit.Stmt → QD.Moments.Stmt →
    QD.Narrow.Stmt → QD.PPositivity.Stmt → QD.Tails.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → QD.Blocks.Stmt := by
  intro _ hFrz hPH hPL hMom hNar _ hTl hAlg hMeas μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  have hc0 : 0 < cstar := hlaw.2.1
  have hc1 : cstar ≤ 1 / 12 := hlaw.2.2.1
  obtain ⟨ν1, γ1, hν1, hγ1, Ce1, qs1, m1, hN⟩ := hNar μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν2, γ2, hν2, hγ2, Ce2, qs2, m2, hL⟩ := hPL cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν3, γ3, hν3, hγ3, Ce3, qs3, m3, hH⟩ := hPH cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨min ν1 (min ν2 ν3), min γ1 (min γ2 γ3), lt_min hν1 (lt_min hν2 hν3), lt_min hγ1 (lt_min hγ2 hγ3),
    fun u v w => max (Ce1 u v w) (max (Ce2 u v w) (Ce3 u v w)), fun u => max (qs1 u) (max (qs2 u) (qs3 u)),
    fun u => max (m1 u) (max (m2 u) (m3 u)), ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hpν hpγ Cemp hC hqs hqm hm
  have l1 : ∀ {x y z : ℝ}, x ≤ max x (max y z) := le_max_left _ _
  have l2 : ∀ {x y z : ℝ}, y ≤ max x (max y z) := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : ∀ {x y z : ℝ}, z ≤ max x (max y z) := (le_max_right _ _).trans (le_max_right _ _)
  have n1 : ∀ {x y z : ℝ}, min x (min y z) ≤ x := min_le_left _ _
  have n2 : ∀ {x y z : ℝ}, min x (min y z) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have n3 : ∀ {x y z : ℝ}, min x (min y z) ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cD, ν, hcD, hν, hNp⟩ := hN p hp hk1 hk2 hk3 hk4 (hpν.trans n1) (hpγ.trans n1) Cemp (l1.trans hC)
    (l1.trans hqs) hqm (l1.trans hm)
  obtain ⟨⟨CL, cL, αL, -, hαL, ML, hML⟩, huq⟩ := hL p hp hk1 hk2 hk3 hk4 (hpν.trans n2) (hpγ.trans n2) Cemp
    (l2.trans hC) (l2.trans hqs) hqm (l2.trans hm) μc Rdep hlaw
  obtain ⟨Mu, hMu⟩ := huq a₀ b₀ ha₀ hab₀ hb₀ p hp hk1 hk2 hk3 hk4 (hpν.trans n2) (hpγ.trans n2) Cemp
    (l2.trans hC) (l2.trans hqs) hqm (l2.trans hm)
  obtain ⟨CH, hCH⟩ := hH p hp hk1 hk2 hk3 hk4 (hpν.trans n3) (hpγ.trans n3) Cemp (l3.trans hC)
    (l3.trans hqs) hqm (l3.trans hm)
  obtain ⟨MH, hMH⟩ := hCH Rdep
  refine ⟨cD, ν, hcD, hν, ?_⟩
  intro ν₁ ν₂ σ β hrow hpow hbeta T Csupp hT hCs a b ha hab hb L hLs
  have hβ0 : 0 < β := hbeta.1
  have hβ1 : β < 1 / 10 := hbeta.2.1
  have hσ : 0 < σ := hpow.1
  have hB : 1 < p.B := QD.Lib.AdmissibleB.one_lt_B hp
  have hB0 : 0 ≤ p.B := by linarith
  obtain ⟨Lb, Cχ, Cd, hLb, hLbd⟩ := exists_list_bounds L hLs
  obtain ⟨Cz, hCz0, hCz⟩ := exists_bound_zeta
  have hgap0 : 0 < min (a - a₀) (b₀ - b) / 4 := by
    have := lt_min (sub_pos.2 ha) (sub_pos.2 hb)
    positivity
  set gap := min (a - a₀) (b₀ - b) / 4 with hgap
  have hgapa : gap ≤ (a - a₀) / 4 := by rw [hgap]; gcongr; exact min_le_left _ _
  have hgapb : gap ≤ (b₀ - b) / 4 := by rw [hgap]; gcongr; exact min_le_right _ _
  have hmargin : 0 < min (a₀ + 2) (2 - b₀) / 2 := by
    have := lt_min (show 0 < a₀ + 2 by linarith) (show 0 < 2 - b₀ by linarith)
    positivity
  set margin := min (a₀ + 2) (2 - b₀) / 2 with hmargindef
  have hma : margin ≤ (a₀ + 2) / 2 := by rw [hmargindef]; gcongr; exact min_le_left _ _
  have hmb : margin ≤ (2 - b₀) / 2 := by rw [hmargindef]; gcongr; exact min_le_right _ _
  obtain ⟨Rlf, hRlf⟩ := exists_le_rpow (Cz * 3 ^ 12) (ε := β / 80) (by positivity)
  obtain ⟨R4, hR4⟩ := exists_le_rpow (1 / gap) (ε := 2 - β / 2) (by linarith)
  obtain ⟨R5, hR5⟩ := exists_le_rpow (4 * Csupp) (ε := 2 * β) (by positivity)
  obtain ⟨R6, hR6⟩ := exists_le_rpow (2 * (1 + Csupp)) (ε := β) hβ0
  obtain ⟨R7, hR7⟩ := exists_le_rpow (cCore Lb Cχ Cd (cE2 T)) (ε := β / 48) (by positivity)
  obtain ⟨R8, hR8⟩ := exists_le_rpow T (ε := 40 * β) (by positivity)
  -- the test list of Proposition 21.4
  let Lf : ℕ → ℕ → List (R3 → ℝ) := fun _ r => if max Rlf 2 ≤ (r : ℝ) then
    testList ((r : ℝ) ^ (2 * β)) ((r : ℝ) ^ (-10 : ℝ)) ((r : ℝ) ^ (β / 80)) else []
  have hwin : ∀ χ ∈ [window], ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo (-1) 1 := by
    intro χ hχ
    rw [List.mem_singleton] at hχ
    subst hχ
    exact ⟨contDiff_window, tsupport_window_subset⟩
  obtain ⟨MN, hMN⟩ := hNp ν₁ ν₂ σ β hrow hpow hbeta a b ha hab hb Csupp 43 hCs (by norm_num) [window] hwin Lf (by
    intro M r j hj
    by_cases hr : max Rlf 2 ≤ (r : ℝ)
    · have hLfr : Lf M r = testList ((r : ℝ) ^ (2 * β)) ((r : ℝ) ^ (-10 : ℝ)) ((r : ℝ) ^ (β / 80)) := ite_eq_left hr
      rw [hLfr]
      have hr2' : (2 : ℝ) ≤ r := (le_max_right _ _).trans hr
      have hr2 : 2 ≤ r := by exact_mod_cast hr2'
      have hr1 : (1 : ℝ) ≤ r := by linarith
      have hy1 : 1 ≤ (r : ℝ) ^ (β / 80) := Real.one_le_rpow hr1 (by positivity)
      have hyr : (r : ℝ) ^ (β / 80) ≤ r := by
        calc (r : ℝ) ^ (β / 80) ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          _ = r := Real.rpow_one _
      refine ⟨length_testList_le hr2 hy1 hyr _, ?_⟩
      have hJσ := rpow_le_lengthJ_pow hB0 hbeta (Nat.cast_nonneg r) hj
      have hJ1 := one_le_lengthJ (M := M) hB0 j
      have h40 : ((r : ℝ) ^ (β / 80)) ^ 3200 = (r : ℝ) ^ (40 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        ring_nf
      have hρ1 : 1 ≤ (r : ℝ) ^ (2 * β) := Real.one_le_rpow hr1 (by positivity)
      have hρJ : (r : ℝ) ^ (2 * β) ≤ 3 * lengthJ M p.B j ^ σ := by
        have h1 : (r : ℝ) ^ (2 * β) ≤ (r : ℝ) ^ (40 * β) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        have h2 : 0 ≤ lengthJ M p.B j ^ σ := by positivity
        linarith
      intro f hf
      obtain ⟨h1, h2, h3, h4⟩ := testList_conditions hCz0 hCz hy1 (h40 ▸ hJσ) (hRlf _ ((le_max_left _ _).trans hr))
        hρ1 hρJ f hf
      refine ⟨h1, h2, h3, fun i hi u => (h4 i hi u).trans_eq ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      ring_nf
    · have hLfr : Lf M r = [] := ite_eq_right hr
      rw [hLfr]
      exact ⟨by simp only [List.length_nil, Nat.cast_zero]; positivity, fun f hf => absurd hf List.not_mem_nil⟩)
  -- Proposition 20.1 with the list `L ++ [window]`
  have hLb' : ∀ χ ∈ L ++ [window], ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-max Lb 1) (max Lb 1) := by
    intro χ hχ
    rcases List.mem_append.1 hχ with hχ | hχ
    · exact ⟨(hLs χ hχ).1,
        (hLbd χ hχ).1.trans (Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))⟩
    · rw [List.mem_singleton] at hχ
      subst hχ
      exact ⟨contDiff_window, tsupport_window_subset.trans (Set.Ioo_subset_Icc_self.trans
        (Set.Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)))⟩
  obtain ⟨MT, hMT⟩ := hTl μc cstar Rdep hlaw (T + 1) Csupp margin (max Lb 1) (by linarith) hCs.le hmargin
    (L ++ [window]) hLb' (β / 4) β 0 10 3 (by positivity) (by linarith) hβ0 le_rfl (by norm_num)
  -- the resolvent event on `[(a₀ + a)/2, (b + b₀)/2]`
  obtain ⟨MR, CR, hCR, hRes⟩ := resolvent_whp hMom hc0 hc1 (a := (a₀ + a) / 2) (b := (b + b₀) / 2)
    (by linarith) (by linarith) (by linarith) (κ := β / 400) (by positivity) hCs
  -- the threshold of Proposition 16.1
  obtain ⟨Rh, hRh⟩ := exists_le_rpow (2 * |CH|) (ε := 0.38) (by norm_num)
  refine ⟨max (max MN MT) (max ⌈MR⌉₊ (max ML (max Mu (max MH (max ⌈Rh⌉₊ 1))))), fun M hM => ?_⟩
  have hMN' : MN ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMT' : MT ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM2 := (le_max_right _ _).trans hM
  have hMR' : MR ≤ (M : ℝ) := (Nat.le_ceil MR).trans (by exact_mod_cast (le_max_left _ _).trans hM2)
  have hM3 := (le_max_right _ _).trans hM2
  have hML' : ML ≤ M := (le_max_left _ _).trans hM3
  have hM4 := (le_max_right _ _).trans hM3
  have hMu' : Mu ≤ M := (le_max_left _ _).trans hM4
  have hM5 := (le_max_right _ _).trans hM4
  have hMH' : MH ≤ M := (le_max_left _ _).trans hM5
  have hM6 := (le_max_right _ _).trans hM5
  have hRh' : Rh ≤ (M : ℝ) := (Nat.le_ceil Rh).trans (by exact_mod_cast (le_max_left _ _).trans hM6)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM6
  obtain ⟨CN, hCN⟩ := hMN M hMN'
  obtain ⟨CT, hCT⟩ := hMT M hMT'
  obtain ⟨aH, ρH, hlimH, -, -, -, -, KH, hHolH⟩ := hML M hML'
  have huM := hMu M hMu'
  -- the Hölder pair of Proposition 17.2 is continuous
  have hρc : ContinuousOn ρH (Set.Icc a₀ b₀) :=
      QD.Lib.HolderContinuity.continuousOn_of_norm_sub_le_rpow (K := KH) hαL fun s hs s' hs' => by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (QD.Lib.RandomLocalCore.matOpNorm_nonneg_re _)).trans (hHolH s hs s' hs')
  have haHc : ContinuousOn aH (Set.Icc a₀ b₀) := by
    obtain ⟨C', α', hα', hα1, h'⟩ := QD.Lib.CoeffLimitTools.holder_exponent_le_one (L := max 1 (b₀ - a₀))
      (le_max_left _ _) (fun s hs t ht => (abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩).trans
        (le_max_right _ _)) hαL (F := fun s t => matOpNorm (aH s - aH t)) (K := KH)
      (fun s hs t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hHolH s hs t ht))
    exact QD.Lib.RandomTwo.continuousOn_of_isHolderMatOn ⟨C', α', hα', hα1, h'⟩
  -- `GoodDM` from Proposition 16.1
  have hCM : CH * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ 1 / 2 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have h1 := hRh M hRh'
    have h2 : 0 < (M : ℝ) ^ (0.38 : ℝ) := by positivity
    rw [Real.rpow_neg hMpos.le]
    calc CH * ((M : ℝ) ^ (0.38 : ℝ))⁻¹ ≤ |CH| * ((M : ℝ) ^ (0.38 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ h2]
          linarith
  have hgood : ∀ s ∈ Set.Icc a b, ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B s aM ρM →
      GoodDM (diffusionMatrixOf (vStarReal s) ρM aM) := fun s hs aM ρM hlim =>
    goodDM_of_law hlaw (fun E hE j sol hsol => (hMH μc hlaw M hMH' E hE j sol hsol).2.2.1) hCM
      (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha₀ hb₀ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hlim
  -- the thresholds on `r`
  set Rthr : ℝ := max (max (max Rlf 2) (lengthJ M p.B 0 ^ (200 : ℝ))) (max (max R4 R5) (max (max R6 R7)
    (max R8 (max CN CT)))) with hRthr
  refine ⟨max Rthr (|CN| + |CT| + CR), fun Ω _ P c H hmod r hr => ?_⟩
  have hr0 : Rthr ≤ r := (le_max_left _ _).trans hr
  have hrA := (le_max_left _ _).trans hr0
  have hrB := (le_max_right _ _).trans hr0
  have hrlf : max Rlf 2 ≤ (r : ℝ) := (le_max_left _ _).trans hrA
  have hr2 : (2 : ℝ) ≤ r := (le_max_right _ _).trans hrlf
  have hrJ : lengthJ M p.B 0 ^ (200 : ℝ) ≤ r := (le_max_right _ _).trans hrA
  have hrC := (le_max_left _ _).trans hrB
  have hrD := (le_max_right _ _).trans hrB
  have hr4 := hR4 r ((le_max_left _ _).trans hrC)
  have hr5 := hR5 r ((le_max_right _ _).trans hrC)
  have hrE := (le_max_left _ _).trans hrD
  have hrF := (le_max_right _ _).trans hrD
  have hr6 := hR6 r ((le_max_left _ _).trans hrE)
  have hr7 := hR7 r ((le_max_right _ _).trans hrE)
  have hr8 := hR8 r ((le_max_left _ _).trans hrF)
  have hrG := (le_max_right _ _).trans hrF
  have hrN : CN ≤ r := (le_max_left _ _).trans hrG
  have hrT : CT ≤ r := (le_max_right _ _).trans hrG
  have hrpos : 0 < r := by exact_mod_cast (show (0 : ℝ) < r by linarith)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have h1 := hCN Ω P c H hmod r hrN
  have h2 := hCT Ω P c H hmod.1 hmod.2.1 hmod.2.2 r hrT
  have h3 := hRes M hMR' μc Rdep hlaw Ω P c H hmod.1 hmod.2.1 hmod.2.2 r hrpos
  have hsum := (measure_union_le (μ := P) _ _).trans
    (add_le_add ((measure_union_le (μ := P) _ _).trans (add_le_add h1 h2)) h3)
  refine (measure_mono ?_).trans (hsum.trans ?_)
  swap
  · have hx0 : (0 : ℝ) ≤ (r : ℝ) ^ (-3 : ℝ) := by positivity
    calc ENNReal.ofReal (CN * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (CT * (r : ℝ) ^ (-3 : ℝ)) +
          ENNReal.ofReal (CR * (r : ℝ) ^ (-3 : ℝ))
        ≤ ENNReal.ofReal (|CN| * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (|CT| * (r : ℝ) ^ (-3 : ℝ)) +
          ENNReal.ofReal (CR * (r : ℝ) ^ (-3 : ℝ)) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hx0))
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hx0))) le_rfl
      _ = ENNReal.ofReal ((|CN| + |CT| + CR) * (r : ℝ) ^ (-3 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal (max Rthr (|CN| + |CT| + CR) * (r : ℝ) ^ (-3 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  intro w hw
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  obtain ⟨⟨hNw, hTw⟩, hRw⟩ := hc
  exact hw (det_step hAlg hMeas hFrz ha₀ hb₀ ha hab hb hβ0 hβ1 hσ hB hB0 hbeta hT hCs hM1 hLs hLb hLbd hgap0 hgapa
    hgapb hma hmb hrpos hr1 hrJ hr4 hr5 hr6 hr7 hr8 (ite_eq_left hrlf) haHc hρc hlimH huM hgood hNw hTw hRw)
