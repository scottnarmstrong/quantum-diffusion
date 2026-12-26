module

public import QD.Statements.M1.M1Exit
public import QD.Statements.M6.Initial
public import QD.Statements.M6.Short
public import QD.Statements.M7.Everylength
public import QD.Statements.M7.Propagation
public import QD.Proofs.Everylength.Finish
public import QD.Proofs.Everylength.Events
public import QD.Proofs.Everylength.Grid

/-!
# Proposition 12.4 (The initial estimate at every length)

Paper: statement.

## Plan

A parameter is `(E, η)`, `η = 0` a real energy. Every case ends in the data `Pt` (`Everylength/Facts.lean`) of each branch solution
at `s_J`, on the singleton grid; Definition 10.2 and the further assertions follow from `Pt`.

* Constants. `C_emp` is chosen from the diagonal constants `c, C` of Proposition 10.1 ((10.3)), which precede every order and
  power. `q₀` is at least the threshold `10^13 (q_* + 1)` of Proposition 11.6, with `q_*` chosen there.
* Proposition 10.3 is used only through its first paragraph (all times with `h ≤ M^{100 b/ν₀ + 1}`), at `s_J` or at `s_{L_0}`. Its
  second
  paragraph is not used: there the threshold for `C_emp` may depend on `ν₀, b`, which the order of constants here does not allow;
  at `s_{L_0}` the initial estimate is assembled from the first paragraph and (10.3), as in Step 1.
* Step 1 (`J ≤ M^{100 b/ν₀ + 1}`, below `L_0^{100/ν₀}`): `Raw.pt` (`Everylength/Short.lean`); Schur's test on `p_h²`
  (`Everylength/Analysis.lean`).
* Step 2 (`J ≥ L_0^{100/ν₀}`): the initial estimate at `L_0 = M^b` (`init_of_raw`), then Proposition 11.6 from `s_{L_0}` with
  `A = Ω`, the further family of order `q₀` and `q₁ = q₀` (`long_run`), and `pt_of_run`. Proposition 11.6 carries the clauses of
  Proposition 11.1, so `QD.Propagation.Stmt` is not used.
* The norm of `H_{s_J}` in Step 2: `M7aBlockNetsClaim` on `[0, s_J]`.
* Step 3: Lemma 5.15 from the singleton grid to the prescribed grid (`grid_change`). Definition 10.2 at a real energy contains no
  opposite-sign distance, so Lemma 5.17 is not used.
* Union bound over four events of probability `(n+M)^{-D-1}` (`data_prob`).
* The events of Proposition 10.1 and Proposition 10.3 in terms of the branch (`short_event`), and the two assertions from the data
  at `s_J`
  (`upper_conclusion`, `real_conclusion`), are in `Everylength/Finish.lean`.
-/

public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate NNReal ENNReal

theorem QD.Everylength.proof : QD.M1Exit.Stmt → QD.M1Grid.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt →
    QD.Propagation.Stmt → QD.Short.Stmt → QD.M7aBlockNetsClaim.Stmt → QD.Everylength.Stmt := by
  intro _ hGrid hInit hLP _ hShort hNets cstar hc0 hc1 a b' ha hab hb
  obtain ⟨Cpr1, -, hS⟩ := hShort a b' ha hab hb cstar hc0 hc1 1 one_pos
  obtain ⟨Cpr2, -, hI⟩ := hInit.1 a b' ha hab hb cstar hc0 hc1 1 one_pos
  refine ⟨max (max Cpr1 Cpr2) 1, fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  obtain ⟨c₁, C₁, Ls, hc₁, hC₁, -, hS⟩ := hS Cpr ((le_max_left _ _).trans ((le_max_left _ _).trans hCpr))
  obtain ⟨C₂, -, hI⟩ := hI Cpr ((le_max_right _ _).trans ((le_max_left _ _).trans hCpr))
  refine ⟨max (C₁ + 1) (2 * c₁⁻¹), fun Cemp hCemp => ?_⟩
  have hemp : C₁ + 1 ≤ Cemp := (le_max_left _ _).trans hCemp
  have hemp' : 2 * c₁⁻¹ ≤ Cemp := (le_max_right _ _).trans hCemp
  obtain ⟨q₀₀, hL⟩ := QD.Everylength.long_run hLP hc0 hc1 ha hab hb hCpr1 (show 0 < Cemp by linarith)
  refine ⟨max q₀₀ 4, fun q₀ hq₀ ν₀ hν0 hν1 bexp hbexp D hD Cg hCg => ?_⟩
  have hq4 : (4 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (le_max_right _ _).trans hq₀
  have hν16 : ν₀ ≤ 1 / 10 ^ (16 : ℕ) := hν1.trans_eq (by
    rw [Real.rpow_neg (by norm_num), one_div]
    norm_num)
  have hν11 : ν₀ ≤ 1 := hν16.trans (by norm_num)
  have hbν : 10 ^ (3 : ℕ) < bexp * ν₀ := (div_lt_iff₀ hν0).1 hbexp
  have hbexp0 : 0 < bexp := lt_trans (div_pos (by norm_num) hν0) hbexp
  have hbig : (10 : ℝ) ^ (19 : ℕ) ≤ bexp := by
    have h1 : (10 : ℝ) ^ (19 : ℕ) * ν₀ ≤ 10 ^ (3 : ℕ) := by
      refine (mul_le_mul_of_nonneg_left hν16 (by positivity)).trans_eq ?_
      norm_num
    exact le_of_mul_le_mul_right (h1.trans hbν.le) hν0
  have hb1000 : (1000 : ℝ) ≤ bexp := le_trans (by norm_num) hbig
  have h3 : 1 ≤ bexp * (0.00003 : ℝ) :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_right hbig (by norm_num))
  obtain ⟨Cdist, C, μ₀, δ, M₁, ML, JL, hCdist, hC, hμ₀, hδ, hL⟩ :=
    hL q₀ ((le_max_left _ _).trans hq₀) ν₀ hν0 hν1
  set bs : ℝ := 100 * bexp / ν₀ + 1 with hbs
  have hbs0 : 0 < bs := by
    have : 0 ≤ 100 * bexp / ν₀ := div_nonneg (by linarith) hν0.le
    linarith
  have hq1 : (1 : ℝ) ≤ q₀ := by linarith
  obtain ⟨Cq, hCq, hI⟩ := hI bs hbs0 q₀ hq1
  obtain ⟨MI, hI⟩ := hI (D + 1) (by linarith)
  obtain ⟨_, _, hS⟩ := hS bs hbs0 q₀ hq1
  obtain ⟨MS, hS⟩ := hS (D + 1) (by linarith)
  obtain ⟨CN, cN, hCN, hcN, hN⟩ := QD.Everylength.norm_input hNets
  set K : ℝ := √((CN + 1) / cN) with hKdef
  have hK0 : 0 < K := Real.sqrt_pos.2 (div_pos (by linarith) hcN)
  have hK : cN * K ^ 2 = CN + 1 := by
    rw [hKdef, Real.sq_sqrt (div_nonneg (by linarith) hcN.le)]
    field_simp
  obtain ⟨c₀, Cm, hc₀, hCm, hG⟩ := QD.Everylength.grid_change hGrid hc0 hc1 hCg
  set A₀ : ℝ := max |a| |b'| with hA₀
  have hA2 : A₀ < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  set κ : ℝ := √((4 - A₀ ^ 2) / 64) with hκdef
  have hκ : 0 < κ := by
    have h0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
    have : A₀ ^ 2 < 4 := (pow_lt_pow_left₀ hA2 h0 two_ne_zero).trans_eq (by norm_num)
    exact Real.sqrt_pos.2 (by linarith)
  have hlarge : ∀ᶠ M : ℕ in atTop, QD.Everylength.Large M bexp ν₀ Cpr q₀ D Cq C₂ c₁ C₁ K Cdist C μ₀ (δ (1 / 6))
      (c₀ * κ) Cg c₀ Cm CN :=
    QD.Everylength.eventually_large Cpr q₀ Cq C₂ C₁ K Cdist C Cg c₀ Cm CN hbexp0 hν0 hD hc₁ hμ₀
      (hδ _ (by norm_num)) (mul_pos hc₀ hκ)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop hbexp0).comp hcast
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (hlarge.and ((eventually_ge_atTop MI).and ((eventually_ge_atTop MS).and
    ((hcast.eventually_ge_atTop ML).and ((hcast.eventually_ge_atTop (M₁ (1 / 6))).and
      ((hpow.eventually_ge_atTop JL).and (hpow.eventually_ge_atTop Ls)))))))
  refine ⟨N, fun M hM J hJ n hn hlog Λ hΛ c hcl hcd Ω mΩ P ℱ W hW sJ hsJ => ?_⟩
  intro S H err Extra
  obtain ⟨Lg, hMI, hMS, hML, hM₁, hJL, hLs⟩ := hN' M (Nat.cast_le.1 hM)
  simp only [Function.comp_apply] at hJL hLs
  have hM1 : 1 ≤ M := le_trans (by norm_num) Lg.M5
  have hM1' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM1
  have hL2 := Lg.L2
  have hJ2 : 2 ≤ J := hL2.trans hJ
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJn : J ≤ n :=
    ((Real.rpow_one J).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))).trans hn
  have hn0 : (0 : ℝ) < n := hJ0.trans_le hJn
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have hS0 : ∀ x y, 0 ≤ c x y := fun x y => hc0.le.trans (hcl x y)
  have hHh : ∀ (s : ℝ≥0) ω, (hermitianBM S W s ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian := by
    intro s ω
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  have hHr : ∀ (s : ℝ≥0) ω, IsRangeOne (hermitianBM S W s ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun s ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction S _
  have hsJ0 : 0 < sJ := by
    have : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    rw [← NNReal.coe_pos, hsJ, timeOf]
    linarith
  have hsJ1 : (sJ : ℝ) ≤ 1 := by
    rw [hsJ, timeOf]
    have := Real.rpow_nonneg hJ0.le (-2 : ℝ)
    linarith
  have core : ∀ E η : ℝ, E ∈ Set.Icc a b' → (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-10 : ℝ))) →
      P {ω | ¬ QD.Everylength.Data S Cpr q₀ ν₀ Cemp J sJ E η (H ω)} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
    intro E η hE hη
    have hη0 : 0 ≤ η := hη.elim (fun h => h.ge) fun h => (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h.1
    have hηJ : η ≤ J ^ (-10 : ℝ) := hη.elim (fun h => h ▸ Real.rpow_nonneg hJ0.le _) And.right
    have hηI : η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1) :=
      hη.imp_right fun h => ⟨h.1, h.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))⟩
    refine QD.Everylength.data_prob (H := fun s ω => hermitianBM S W s ω) (sJ := sJ) (η := η) (E := E) hHh hHr Lg
      hb1000 h3 hν0 hν11 hCpr1 hq4 hD hCq hc₁ hC hCN hK hemp hemp' hM₁ hlog hJ hJn hsJ hη ?_ ?_ ?_
    · intro l sl hl hlJ hlbs hsl
      have hl2 : 2 ≤ l := hL2.trans hl
      have hl0 : 0 < l := by linarith
      have hηl : η ≤ l ^ (-10 : ℝ) := hηJ.trans (Real.rpow_le_rpow_of_nonpos hl0 hlJ (by norm_num))
      have h1 := hI M hMI n hlog Λ hΛ c hcl hcd E hE.1 hE.2 η hηI Ω mΩ P ℱ W hW
      have h2 := (hS M hMS n hlog Λ hΛ c hcl hcd E hE.1 hE.2 η hηI Ω mΩ P ℱ W hW).2 l (hLs.trans hl) sl hsl
        (hηl.trans (le_mul_of_one_le_left (Real.rpow_nonneg hl0.le _) one_le_two))
      exact QD.Everylength.short_event hη0 hl2 hηl hsl hlbs (hlJ.trans hJn) h1 h2
    · intro s₀ hs₀ hs₀J
      have hsF : (sJ : ℝ) ≤ M7.finalTime n η := by
        unfold M7.finalTime
        split_ifs
        · rw [hsJ, timeOf]
          have : (n : ℝ) ^ (-2 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hJ0 hJn (by norm_num)
          linarith
        · exact hsJ1
      have hsetup : M6.IsInitialSetup ν₀ ((M : ℝ) ^ bexp) n M :=
        QD.Everylength.isInitialSetup_base Lg.M5 hL2 hν0 hν1 hbν.le hJ hn hlog
      have hμ : 0 < (M : ℝ) ^ (-0.48 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hηL : η = 0 ∨ (0 < η ∧ (n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ ((M : ℝ) ^ bexp) ^ (-10 : ℝ)) := by
        refine hη.imp_right fun h => ⟨(Real.rpow_pos_of_pos hn0 _).trans_le h.1, h.1, h.2.trans ?_⟩
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hJ (by norm_num)
      exact hL M hML _ hJL n hsetup Λ hΛ c hcl hcd E η hE hηL _ hμ Lg.init Ω mΩ P ℱ W hW s₀ sJ hs₀ hs₀J hsF
    · refine (hN n Λ hΛ c hS0 hcd M hM1 Ω mΩ P ℱ W hW sJ hsJ0 hsJ1 K hK0).trans le_rfl
  have hErr : (M : ℝ) ^ (-0.475 : ℝ) ≤ err := Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)
  have herr : 0 ≤ err := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC0 : 0 ≤ Cpr := zero_le_one.trans hCpr1
  have hq0 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  refine ⟨fun z hz hzre => ?_, fun E hE 𝒢 hbox hdiam => ?_⟩
  · obtain ⟨-, η, hl, hu, him, -⟩ := hz
    have hzim : z.im = η := him z (List.mem_singleton_self _)
    have hη0 : 0 < z.im := hzim ▸ (Real.rpow_pos_of_pos hn0 _).trans_le hl
    exact QD.Everylength.upper_conclusion (A := fun ω => H ω) hη0 (hHh sJ) (hHr sJ) hsJ hJ1 hν0.le hC0 hq0 hErr herr
      (core z.re z.im hzre (Or.inr ⟨hzim ▸ hl, hzim ▸ hu⟩))
  · have hE' : |E| ≤ A₀ := abs_le_max_abs_abs hE.1 hE.2
    have hEb : -2 < E ∧ E < 2 := abs_lt.1 (hE'.trans_lt hA2)
    refine QD.Everylength.real_conclusion (A := fun ω => H ω) (hHh sJ) (hHr sJ) hsJ hJ1 hν0.le hC0 hq0 hErr herr 𝒢
      (fun ω g hg Pg => ?_) (core E 0 hE (Or.inl rfl))
    have hκm : κ ≤ (mscBoundary E).im :=
      (QD.Lib.PairBounds.msc_bounds (η := 0) hE' hA2 le_rfl zero_le_one _ (ite_eq_right (lt_irrefl (0 : ℝ))).symm).1
    have hμ0 : 0 ≤ (M : ℝ) ^ (-0.475 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hrel := hG Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1) c hcl hcd M Cpr q₀ ν₀ Cemp J _ κ E _ g
      (hHh sJ ω) hJ2 hEb.1 hEb.2 hκ hκm hμ0 Lg.g1 hg Pg 𝒢 hbox hdiam
    refine hrel.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ Lg.g2))
    exact QD.Everylength.grid_error_le hM1 hb1000 hJ (mul_nonneg (mul_nonneg hCm.le (zero_le_one.trans hCg)) hc₀.le)
