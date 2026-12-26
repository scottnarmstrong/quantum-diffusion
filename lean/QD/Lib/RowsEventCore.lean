module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level
public import QD.Statements.M7.Columns
public import QD.Statements.M7.Longprofile
public import QD.Statements.M9.Induction
public import QD.Statements.M9.M9UsesClaim
public import QD.Lib.RowsEventCore.Cited
public import QD.Lib.RowsEventCore.Lemmas
public import QD.Lib.M9TransportShared

/-!
# Library: the union bound of `RowsEventClaim` before the choice of `D₀` (§18.1)

For each prescribed entry: Theorem 3.3 with a given `D₀` gives the good datum at `s_J` outside probability `n^{-D₀}`;
a good datum gives the initial estimate (`M9UsesClaim` at upper parameters, (G1)-(G3) at a real reference); on the
initial estimate Proposition 11.6, whose event contains that of Proposition 11.1, holds from `s_J` and from every
comparison time, and Proposition 11.7 holds at each parameter separately. A union bound over the entries, the comparison
times and the parameters bounds the failure of the event of §18 by
`|𝓛| (n^{-D₀} + (|T_a| + 3) exp(-J^{0.00003}))`, for every `D₀` above the threshold of Theorem 3.3.

The cited statements are hypotheses. This is not one of the statements: `D₀` is still free and the failure is not summed;
"We increase `D₀` … for the sizes of the lists and the desired confidence" (§18.1) is left to the users.

`union_bound` is the general form of the proof of `QD.RowsEventClaim.proof`, in which `D₀ = max D₀min (k + 3)` was
chosen and the sum bounded by `2 r^{-3}`; its steps are moved unchanged.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix NNReal ENNReal

namespace QD.Lib.RowsEventCore

/-- **The union bound of `RowsEventClaim`** (§18.1) for every `D₀` above the threshold of Theorem 3.3, in the order of
the constants of `QD.RowsEventClaim.Stmt`. -/
theorem union_bound (hCol : QD.Columns.Stmt) (hLP : QD.Longprofile.Stmt) (hInd : QD.Induction.Stmt)
    (hUses : QD.M9UsesClaim.Stmt) :
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ qN q₀N : ℕ, (qN : ℝ) = p.qStar → (q₀N : ℝ) = p.q₀ →
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ (Cd : ℝ) (further : List (ℕ × ℝ)) (q₁ : ℕ) (Cprop Cdist : ℝ) (δ M₁ : ℝ → ℝ) (Cm : ℝ)
    (Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (μ₀ : ℝ), 0 < μ₀ ∧
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ → ∃ Ca Ce : ℝ,
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ ν₁ : ℝ, 0 < ν₁ →
  let J := lengthJ M p.B j
  let n := ⌈r ^ 4⌉₊
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n → ∀ (𝒢 : Finpartition Λ) (E : ℝ),
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0), (∀ sa ∈ Ta, timeOf J ≤ sa) →
    (∀ e ∈ 𝓛, M13.IsRowsEntry J E r ν₁ n e.1 e.2.1 e.2.2 ∧
      IsDatumAtLevel (Set.Icc a₀ b₀) M p.B Cbulk j Λ n e.1 𝒢 (if e.2.1 = 0 then [] else e.2.2)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let κ : M13.RowsConstants := ⟨Cpr, Cemp, CG, Ca, Ce, qN, q₀N, Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh⟩
    P {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ≤
      ENNReal.ofReal ((𝓛.length : ℝ) * ((n : ℝ) ^ (-D₀) +
        ((Ta.card : ℝ) + 3) * Real.exp (-(J ^ (0.00003 : ℝ))))) := by
  intro a₀ b₀ ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₀, Cbulk₀, hI1⟩ := hInd a₀ b₀ ha hab hb cstar hc0 hc1
  refine ⟨max Cpr₀ 1, max Cbulk₀ 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  have hCb0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCbulk
  obtain ⟨ν₀max, γ₂max, hνmax, hγmax, Cemp₀, qStar₀, m₀, hI2⟩ :=
    hI1 Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCbulk)
  -- the compact interval for the real parts
  set A : ℝ := max |a₀| |b₀| with hAdef
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hAbd : ∀ x ∈ Set.Icc a₀ b₀, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set b' : ℝ := 3 / 2 + A / 4 with hb'def
  have hb'2 : b' < 2 := by linarith
  have hb'l : -2 < -b' := by linarith
  have hb'ab : -b' ≤ b' := by linarith
  set δb : ℝ := 1 / 2 - A / 4 with hδbdef
  have hδb : 0 < δb := by linarith
  set v₀ : ℝ := √(4 - b' ^ 2) / 2 with hv₀def
  have hb'sq : b' ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hb'2 (by linarith) two_ne_zero
  have hv₀ : 0 < v₀ := div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
  choose qsL hL using fun (x : ℝ) (hx : 0 < x) =>
    longprofile_event hLP hc0 hc1 hb'l hb'ab hb'2 hCpr1 (show (0 : ℝ) < 6 by norm_num) hx
  choose qsC hC using fun (x : ℝ) (hx : 0 < x) =>
    columns_event hCol hc0 hc1 hb'l hb'ab hb'2 hCpr1 (show (0 : ℝ) < 6 by norm_num) hx
  refine ⟨ν₀max, γ₂max, hνmax, hγmax, fun u v w => max (Cemp₀ u v w) 1,
    fun x => max (qStar₀ x) (if h : 0 < x then ((max (qsL x h) (qsC x h) : ℕ) : ℝ) else 0), m₀,
    fun p hp hqi hmi hq₀i hqmi hpν hpγ Cemp hCemp hqs hqm hm qN q₀N hqN hq₀N => ?_⟩
  have hCemp0 : 0 < Cemp := one_pos.trans_le ((le_max_right _ _).trans hCemp)
  have hqsN : max (qsL Cemp hCemp0) (qsC Cemp hCemp0) ≤ qN := by
    have h := (le_max_right _ _).trans hqs
    rw [dite_eq_left hCemp0, ← hqN] at h
    exact_mod_cast h
  obtain ⟨CG₀, hI3⟩ := hI2 p hp hqi hmi hq₀i hqmi hpν hpγ Cemp ((le_max_left _ _).trans hCemp)
    ((le_max_left _ _).trans hqs) hqm hm
  obtain ⟨hν0, hν16, -, hb3, hq₀, -, -, -, -, -, -, -, hB, -, -⟩ := id hp
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    refine hν16.trans_eq ?_
    rw [← Real.rpow_intCast]
    norm_num
  have hB2 : 2 ≤ p.B := by
    have h : 1000 * p.b₃ < p.B := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB
    linarith
  have hB1 : 1 ≤ p.B := by linarith
  have hq13 : (10 : ℝ) ^ (13 : ℕ) * ((qN : ℝ) + 1) < q₀N := by
    rw [hq₀N, hqN]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq₀
    linarith [le_max_left p.qStar p.m]
  obtain ⟨Cd, further, q₁, Cprop, Cdist, δp, M₁, μL, hμL, M₀L, J₀L, hLev⟩ :=
    hL Cemp hCemp0 qN ((le_max_left _ _).trans hqsN) q₀N hq13 p.ν₀ hν0 hν16'
  obtain ⟨Cm, Csh, μC, hμC, M₀C, J₀C, hCev⟩ :=
    hC Cemp hCemp0 qN ((le_max_right _ _).trans hqsN) q₀N hq13 p.ν₀ hν0 hν16'
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨D₀min, hI4⟩ := hI3 CG hCG
  refine ⟨Cd, further, q₁, Cprop, Cdist, δp, M₁, Cm, Csh, min μL μC, lt_min hμL hμC, D₀min, fun D₀ hD₀ => ?_⟩
  obtain ⟨Ca, Ce, M₀I, hI5⟩ := hI4 D₀ hD₀
  refine ⟨Ca, Ce, fun μ hμ hμμ => ?_⟩
  obtain ⟨M₀U, hU⟩ := hUses Cpr p.ν₀ Cemp (q₀N : ℝ) p.B p.γ₃ CG Cbulk (Set.Icc a₀ b₀) hν0.le (by linarith)
  have hlengths := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
    (eventually_rows_length (800 * p.B + 2) 1 J₀L J₀C hν0
      (show (0 : ℝ) < 0.00003 by norm_num) (half_pos hδb))
  have hMpow := QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0
  have hsmall := eventually_rows_small (ε₁ := min μ (v₀ / 2)) (ε₂ := min (1 / 2) (δb / (4 * (Cbulk + 1))))
    (lt_min hμ (half_pos hv₀)) (lt_min (by norm_num) (div_pos hδb (by linarith)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (((((((eventually_ge_atTop M₀I).and (eventually_ge_atTop M₀U)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀L)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀C)).and (eventually_ge_atTop 1)).and hsmall).and
    (hlengths.and hMpow))
  refine ⟨M₀, fun M hM c hc hdeg j r hlev ν₁ _ => ?_⟩
  intro J n Λ _ hΛ 𝒢 E 𝓛 Ta hTa h𝓛 Ω mΩ P ℱ W hW κ
  obtain ⟨⟨⟨⟨⟨⟨hMI, hMU⟩, hML⟩, hMC⟩, hM1⟩, hMs, hMe⟩, hMJ, hMν⟩ := hM₀ M hM
  obtain ⟨hJL, hJC, hJ4, hJlog, -, hℓJ, hℓ, hJ10⟩ := hMJ j
  have hJdef : J = lengthJ M p.B j := rfl
  rw [← hJdef] at hJL hJC hJ4 hJlog hℓJ hℓ hJ10
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨hsetup, -, -, hJn⟩ :=
    initialSetup_level (M := M) hJ4 hB1 hlev.1 hlev.2 hν0 hν16' (hMν j) hJlog
  have hc' : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  set sJ : ℝ≥0 := (timeOf J).toNNReal with hsJdef
  have htime : 0 ≤ timeOf J :=
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have henl : bulkEnlargement M p.B Cbulk j ≤ δb / 2 := enlargement_le hB2 hCb0 hδb hMe
  have hentry : ∀ e ∈ 𝓛, P {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 [e] Ta
        (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D₀) +
        ((Ta.card : ℝ) + 3) * Real.exp (-(J ^ (0.00003 : ℝ)))) := by
    rintro ⟨E', η, U⟩ he
    obtain ⟨hrows, hdatum⟩ := h𝓛 _ he
    dsimp only at hrows hdatum
    obtain ⟨hshape, hre, hlen, hE'b⟩ := entry_shape hrows hdatum
      (QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAbd hdatum.2.2.2.1) henl hJ10
      (show b' = 1 + A / 2 + δb by rw [hb'def, hδbdef]; ring) hJ0 hJn
    have hfin : timeOf J ≤ M7.finalTime n η := by
      unfold M7.finalTime timeOf
      split_ifs
      · exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hJ0 hJn (by norm_num)) 1
      · exact sub_le_self 1 (Real.rpow_nonneg hJ0.le _)
    set sF : ℝ≥0 := (M7.finalTime n η).toNNReal with hsFdef
    have hsF : (sF : ℝ) = M7.finalTime n η := Real.coe_toNNReal _ (htime.trans hfin)
    obtain ⟨hPG, haA, heE⟩ := hI5 M hMI c hc hdeg Ω mΩ P ℱ W hW j Λ n E' 𝒢 _ hdatum
    rw [← hq₀N] at hPG
    have hsae : ∀ sa ∈ insert sJ Ta, sJ ≤ sa := by
      intro sa hsa
      rcases Finset.mem_insert.1 hsa with rfl | h
      · exact le_rfl
      · exact Real.toNNReal_le_iff_le_coe.2 (hTa sa h)
    have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J :=
      QD.Lib.M9TransportShared.gridDiameter_le_six_mul hJ1 hdatum.2.2.2.2.1
    have hbound := entry_le (P := P) (c := c) (𝒢 := 𝒢) (n := n) p κ μ
      (fun ω s => hermitianBM (walkMatrix c Λ) W s ω) Ta E' η U hJdef hsJdef hsFdef
      (Real.toNNReal_le_toNNReal hfin) hPG
      (fun H hG => initAt_of_good (hU M hMU j c Λ n E' 𝒢) hdatum hG hJdef hc' hdeg hJ1 hℓ hℓJ hν0.le
        (zero_le_one.trans hCpr1) (Nat.cast_nonneg _) hE'b hb'2 hM1 (hMs.trans (min_le_left _ _))
        (hMs.trans (min_le_right _ _)) haA heE)
      (fun sa hsa hsaF => hLev M hML J hJL n hsetup Λ hΛ c hc hdeg 𝒢 hdiam E' η U hshape hre μ hμ
        (hμμ.trans (min_le_left _ _)) Ω mΩ P ℱ W hW sJ sF sa hsJ hsF (hsae sa hsa) hsaF)
      (fun z hz => hCev M hMC J hJC n hsetup Λ hΛ c hc hdeg 𝒢 hdiam E' η z (shape_singleton hshape hz) (hre z hz) μ hμ
        (hμμ.trans (min_le_right _ _)) Ω mΩ P ℱ W hW sJ sF hsJ hsF)
      hlen
    refine hbound.trans_eq (ofReal_add_natCast_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le _)
  have hsub : {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ⊆
      ⋃ e ∈ 𝓛.toFinset, {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 [e] Ta
        (fun s => hermitianBM (walkMatrix c Λ) W s ω)} := by
    intro ω hω
    by_contra h
    exact hω ((rowsEvent_iff _ _ _ _ _ _ _ _).2 fun e he => by_contra fun hn =>
      h (Set.mem_biUnion (List.mem_toFinset.2 he) hn))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun e he => hentry e (List.mem_toFinset.1 he)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (List.toFinset_card_le 𝓛)) ?_)
  exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.exp_pos _).le)

end QD.Lib.RowsEventCore
