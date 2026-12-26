module

public import QD.Lib.RowsEventCore.Initial
public import QD.Lib.LengthLarge
public import QD.Lib.BulkInterval

/-!
# Library: the union bound and the sizes of `RowsEventClaim` (§18.1)

The event of §18 for a list is the intersection of the events for its entries; the union bound for one entry; the setting of
Definition 10.2 at a level of `r`; the conditions on the lengths and on `M`; the shape of an entry; the good datum gives the
initial estimate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix NNReal ENNReal

namespace QD.Lib.RowsEventCore

/-- The event of §18 for a list is the intersection of the events for its entries. -/
lemma rowsEvent_iff {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {M j n : ℕ} (p : M9.Params) (κ : M13.RowsConstants)
    (μ : ℝ) (c : Cond) (𝒢 : Finpartition Λ) (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0)
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta Hs ↔ ∀ e ∈ 𝓛, M13.RowsEvent p κ μ c M j Λ n 𝒢 [e] Ta Hs := by
  simp only [M13.RowsEvent, List.mem_singleton, forall_eq]

/-- The union bound for one entry: the good datum, one failure for every comparison time and one for every parameter. -/
lemma measure_entry_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {Good Init Long Ev : Ω → Prop}
    {Cont : ℝ≥0 → Ω → Prop} {InitC Col : ℂ → Ω → Prop} {T : Finset ℝ≥0} {sJ sF : ℝ≥0} {U : List ℂ} {a x : ℝ≥0∞}
    (hsJ : sJ ∈ T) (hsJF : sJ ≤ sF) (hGood : P {ω | ¬ Good ω} ≤ a) (hInit : ∀ ω, Good ω → Init ω)
    (hInitC : ∀ ω, Init ω → ∀ z ∈ U, InitC z ω)
    (hCont : ∀ sa ∈ T, sa ≤ sF → P {ω | Init ω ∧ ¬ (Cont sa ω ∧ Long ω)} ≤ x)
    (hCol : ∀ z ∈ U, P {ω | InitC z ω ∧ ¬ Col z ω} ≤ x)
    (hEv : ∀ ω, Good ω → Init ω → (∀ sa ∈ T, sa ≤ sF → Cont sa ω) → Long ω → (∀ z ∈ U, Col z ω) → Ev ω) :
    P {ω | ¬ Ev ω} ≤ a + ((T.card + U.length : ℕ) : ℝ≥0∞) * x := by
  have hsub : {ω | ¬ Ev ω} ⊆ {ω | ¬ Good ω} ∪
      ((⋃ sa ∈ T.filter (· ≤ sF), {ω | Init ω ∧ ¬ (Cont sa ω ∧ Long ω)}) ∪
        ⋃ z ∈ U.toFinset, {ω | InitC z ω ∧ ¬ Col z ω}) := by
    intro ω hω
    by_contra h
    have hG : Good ω := by_contra fun hn => h (Or.inl hn)
    have hI := hInit ω hG
    have hC : ∀ sa ∈ T, sa ≤ sF → Cont sa ω ∧ Long ω := fun sa h1 h2 => by_contra fun hn =>
      h (Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨h1, h2⟩) ⟨hI, hn⟩)))
    have hZ : ∀ z ∈ U, Col z ω := fun z hz => by_contra fun hn =>
      h (Or.inr (Or.inr (Set.mem_biUnion (List.mem_toFinset.2 hz) ⟨hInitC ω hI z hz, hn⟩)))
    exact hω (hEv ω hG hI (fun sa h1 h2 => (hC sa h1 h2).1) (hC sJ hsJ hsJF).2 hZ)
  have h1 : P (⋃ sa ∈ T.filter (· ≤ sF), {ω | Init ω ∧ ¬ (Cont sa ω ∧ Long ω)}) ≤ (T.card : ℝ≥0∞) * x := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ x fun sa hsa => ?_).trans ?_
    · exact hCont sa (Finset.mem_filter.1 hsa).1 (Finset.mem_filter.1 hsa).2
    · rw [nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.2 (Finset.card_filter_le _ _)) x
  have h2 : P (⋃ z ∈ U.toFinset, {ω | InitC z ω ∧ ¬ Col z ω}) ≤ (U.length : ℝ≥0∞) * x := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ x fun z hz => hCol z (List.mem_toFinset.1 hz)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.2 (List.toFinset_card_le U)) x
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hGood ?_))
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [Nat.cast_add, add_mul]

/-- The setting of Definition 10.2 for the cube of side `⌈r⁴⌉` at a level of `r`. -/
lemma initialSetup_level {J r B ν : ℝ} {M : ℕ} (hJ : 4 ≤ J) (hB : 1 ≤ B) (hlo : J ^ (200 : ℝ) ≤ r)
    (hhi : r < J ^ (200 * B)) (hν : 0 < ν) (hν16 : ν ≤ 10 ^ (-16 : ℝ)) (hM : (M : ℝ) ≤ J ^ ν)
    (hlog : (800 * B + 2) * Real.log J ≤ J ^ ν) :
    M6.IsInitialSetup ν J ⌈r ^ 4⌉₊ M ∧ 1 ≤ r ∧ r ≤ ⌈r ^ 4⌉₊ ∧ J ≤ ⌈r ^ 4⌉₊ := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h90 : J ^ (90 : ℝ) ≤ r := (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hlo
  have hJr : J ≤ r := by
    refine le_trans ?_ h90
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
  have hr1 : 1 ≤ r := hJ1.trans hJr
  have hr4 : r ≤ r ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have hrn : r ≤ ⌈r ^ 4⌉₊ := hr4.trans (Nat.le_ceil _)
  have hn1 : (⌈r ^ 4⌉₊ : ℝ) ≤ r ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h800 : r ^ 4 ≤ J ^ (800 * B) := by
    refine (pow_le_pow_left₀ (by linarith) hhi.le 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    congr 1
    push_cast
    ring
  have hJ800 : J ≤ J ^ (800 * B) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 800 * B by linarith)
  have hMJ : (M : ℝ) ≤ J := by
    refine hM.trans ?_
    have : ν ≤ 1 := hν16.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 10 by norm_num)
        (show (-16 : ℝ) ≤ 0 by norm_num))
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 this
  have hsum : (⌈r ^ 4⌉₊ : ℝ) + M ≤ J ^ (800 * B + 2) := by
    have h3 : (⌈r ^ 4⌉₊ : ℝ) + M ≤ 3 * J ^ (800 * B) := by linarith
    refine h3.trans ?_
    rw [Real.rpow_add hJ0, mul_comm (J ^ (800 * B))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ0.le _)
    rw [Real.rpow_two]
    exact le_trans (show (3 : ℝ) ≤ 4 ^ 2 by norm_num) (pow_le_pow_left₀ (by norm_num) hJ 2)
  have hpos : (0 : ℝ) < ⌈r ^ 4⌉₊ + M :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by linarith) hrn) (Nat.cast_nonneg M)
  refine ⟨⟨by linarith, hν, hν16, h90.trans hrn, max_le hM ?_⟩, hr1, hrn, hJr.trans hrn⟩
  refine (Real.log_le_log hpos hsum).trans ?_
  rw [Real.log_rpow hJ0]
  exact hlog

/-- The conditions on the lengths, for all large `J`. -/
lemma eventually_rows_length (a₁ a₂ b₁ b₂ : ℝ) {ν c δ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ J : ℝ in atTop, b₁ ≤ J ∧ b₂ ≤ J ∧ 4 ≤ J ∧ a₁ * Real.log J ≤ J ^ ν ∧ a₂ * Real.log J ≤ J ^ c ∧
      (ellOf J : ℝ) ≤ J ∧ 0 < ellOf J ∧ J ^ (-10 : ℝ) ≤ δ := by
  filter_upwards [eventually_ge_atTop b₁, eventually_ge_atTop b₂, eventually_ge_atTop 4,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow a₁ hν,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow a₂ hc,
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 10 by norm_num)).eventually_le_const hδ]
    with J h1 h2 h4 h5 h6 h7 h8
  have hJ0 : 0 < J := by linarith
  have hx : 0 < J ^ Numbers.cellExp := Real.rpow_pos_of_pos hJ0 _
  refine ⟨h1, h2, h4, h5, h6, ?_, Nat.ceil_pos.2 hx, h8⟩
  have hceil : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 := (Nat.ceil_lt_add_one hx.le).le
  have hmul : J ^ Numbers.cellExp * J ^ (0.4 : ℝ) = J := by
    rw [← Real.rpow_add hJ0, Numbers.cellExp]
    norm_num
  have h2x := mul_le_mul_of_nonneg_left h7 hx.le
  rw [hmul] at h2x
  linarith

/-- The initial estimate at parameters `[z]` of an entry, from the shape of the entry. -/
lemma shape_singleton {J E η : ℝ} {n : ℕ} {U : List ℂ}
    (h : (η = 0 ∧ U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) {z : ℂ} (hz : z ∈ U) :
    (η = 0 ∧ z = E) ∨ (0 < η ∧ M6.IsInitialParams J n [z] ∧ z.im = η) := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, ⟨-, η', h1, h2, h3, h4⟩, him⟩
  · exact Or.inl ⟨h0, List.mem_singleton.1 hz⟩
  · have key : ∀ w ∈ [z], w ∈ U := fun w hw => by
      rwa [List.mem_singleton.1 hw]
    exact Or.inr ⟨h0, ⟨Or.inl rfl, η', h1, h2, fun w hw => h3 w (key w hw),
      fun w hw w' hw' => h4 w (key w hw) w' (key w' hw')⟩, him z hz⟩

/-- The union bound for one entry of the lists. -/
lemma entry_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ]
    {M j n : ℕ} {c : Cond} {𝒢 : Finpartition Λ} (p : M9.Params) (κ : M13.RowsConstants) (μ : ℝ)
    (Hs : Ω → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ta : Finset ℝ≥0) (E η : ℝ) (U : List ℂ) {J : ℝ}
    {sJ sF : ℝ≥0} {a x : ℝ≥0∞} (hJ : J = lengthJ M p.B j) (hsJ : sJ = (timeOf J).toNNReal)
    (hsF : sF = (M7.finalTime n η).toNNReal) (hsJF : sJ ≤ sF)
    (hGood : P {ω | ¬ GoodAtLevel κ.Cpr p.ν₀ κ.Cemp (κ.q₀ : ℝ) p.B p.γ₃ κ.CG c j E 𝒢 (if η = 0 then [] else U)
        (errorBoundA M p.B κ.Ca j) (errorBoundE M p.B κ.Ce p.γ₃ j) (Hs ω sJ)} ≤ a)
    (hInit : ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      GoodAtLevel κ.Cpr p.ν₀ κ.Cemp (κ.q₀ : ℝ) p.B p.γ₃ κ.CG c j E 𝒢 (if η = 0 then [] else U)
        (errorBoundA M p.B κ.Ca j) (errorBoundE M p.B κ.Ce p.γ₃ j) H →
      InitAt (walkMatrix c Λ) κ.Cpr p.ν₀ κ.Cemp κ.q₀ J μ 𝒢 E η U H)
    (hCont : ∀ sa ∈ insert sJ Ta, sa ≤ sF →
      P {ω | InitAt (walkMatrix c Λ) κ.Cpr p.ν₀ κ.Cemp κ.q₀ J μ 𝒢 E η U (Hs ω sJ) ∧
        ¬ (M13.PropagationGood (walkMatrix c Λ) 𝒢 κ.Cprop κ.Cdist κ.δ κ.M₁ μ J (J ^ p.ν₀) n η U κ.qStar κ.Cd
            κ.further sJ sF sa (Hs ω) ∧
          M13.LongprofileGood (walkMatrix c Λ) κ.Cpr κ.q₁ J η U sJ sF (Hs ω))} ≤ x)
    (hCol : ∀ z ∈ U, P {ω | InitAt (walkMatrix c Λ) κ.Cpr p.ν₀ κ.Cemp κ.q₀ J μ 𝒢 E η [z] (Hs ω sJ) ∧
        ¬ M13.ColumnsGood (walkMatrix c Λ) κ.Cm κ.Csh κ.qStar J n η [z] sJ sF (Hs ω)} ≤ x)
    (hlen : U.length ≤ 2) :
    P {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 [(E, η, U)] Ta (Hs ω)} ≤ a + ((Ta.card + 3 : ℕ) : ℝ≥0∞) * x := by
  have hbound := measure_entry_le P
    (Ev := fun ω => M13.RowsEvent p κ μ c M j Λ n 𝒢 [(E, η, U)] Ta (Hs ω))
    (Finset.mem_insert_self sJ Ta) hsJF hGood (fun ω => hInit (Hs ω sJ))
    (fun ω h z hz => InitAt.singleton h hz) hCont hCol
    (fun ω hG hI hPr hLo hCo => by
      subst hJ hsJ hsF
      unfold M13.RowsEvent
      intro S J' sJ' e he
      rw [List.mem_singleton.1 he]
      exact ⟨hG, hI, hPr, hLo, columnsGood_of_singletons hCo⟩)
  refine hbound.trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) x))
  have := Finset.card_insert_le sJ Ta
  omega

/-- A good datum of an entry gives its initial estimate: `M9UsesClaim` at upper parameters, (G1)-(G3) at a
real
reference. -/
lemma initAt_of_good {Λ : Finset (Fin 3 → ℤ)} {M j n : ℕ} {c : Cond} {𝒢 : Finpartition Λ} {p : M9.Params}
    {I : Set ℝ} {Cpr Cemp CG Cbulk q₀ J μ E η b aerr eerr : ℝ} {U : List ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hUses : ∀ Z : List ℂ, IsDatumAtLevel I M p.B Cbulk j Λ n E 𝒢 Z →
      ∀ (aerr eerr : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ),
        H.IsHermitian → IsRangeOne H → IsPositiveBranch H (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) E g →
        RegularClauses (walkMatrix c Λ) Cpr p.ν₀ Cemp q₀ p.γ₃ CG (lengthJ M p.B j) E 𝒢 aerr eerr H g →
        (∀ z ∈ Z, IsUpperSolution H (walkMatrix c Λ) (timeOf (lengthJ M p.B j)) z (gZ z)) →
        GoodClauses (walkMatrix c Λ) Cpr p.ν₀ Cemp q₀ CG (lengthJ M p.B j) E 𝒢 Z H g gZ →
        M6.InitialEstimateUpper (walkMatrix c Λ) Cpr p.ν₀ Cemp q₀ (lengthJ M p.B j) ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 Z H)
    (hdatum : IsDatumAtLevel I M p.B Cbulk j Λ n E 𝒢 (if η = 0 then [] else U))
    (hG : GoodAtLevel Cpr p.ν₀ Cemp q₀ p.B p.γ₃ CG c j E 𝒢 (if η = 0 then [] else U) aerr eerr H)
    (hJ : J = lengthJ M p.B j) (hc : ∀ x i, 0 ≤ c x i) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hJ1 : 1 ≤ J) (hℓ : 0 < ellOf J) (hℓJ : (ellOf J : ℝ) ≤ J) (hν : 0 ≤ p.ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hE : |E| ≤ b) (hb : b < 2) (hM : 1 ≤ M)
    (hsμ : (M : ℝ) ^ (-0.40 : ℝ) ≤ μ) (hsv : (M : ℝ) ^ (-0.40 : ℝ) ≤ √(4 - b ^ 2) / 2 / 2)
    (ha : aerr ≤ (M : ℝ) ^ (-Numbers.densityBoundExp)) (he : eerr ≤ (M : ℝ) ^ (-Numbers.formBoundExp)) :
    InitAt (walkMatrix c Λ) Cpr p.ν₀ Cemp q₀ J μ 𝒢 E η U H := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpow : ∀ e : ℝ, 0.40 ≤ e → (M : ℝ) ^ (-e) ≤ (M : ℝ) ^ (-0.40 : ℝ) := fun e h =>
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hE
  have hb2 : b ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hb hb0 two_ne_zero
  have hv : 0 < √(4 - b ^ 2) / 2 := div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
  subst hJ
  unfold InitAt
  unfold GoodAtLevel at hG
  split_ifs at hG hdatum ⊢ with h0
  · have har : (M : ℝ) ^ (-Numbers.densityBoundExp) ≤ (M : ℝ) ^ (-0.40 : ℝ) :=
      hpow _ (by unfold Numbers.densityBoundExp; norm_num)
    refine initialReal_of_good hc hdeg hG hdatum.2.2.2.2.1 hJ1 hℓ hℓJ hν hCpr hq₀ hE hb
      (Real.rpow_nonneg (Nat.cast_nonneg M) _) ha (har.trans hsμ) ?_
      (he.trans ((hpow _ (by unfold Numbers.formBoundExp; norm_num)).trans hsμ))
      ((hpow _ (by unfold Numbers.sameSignExp; norm_num)).trans hsμ)
    rw [div_lt_one hv]
    exact lt_of_le_of_lt (har.trans hsv) (half_lt_self hv)
  · obtain ⟨hH, hR, g, hbr, hreg, gZ, hsol, hgood⟩ := hG
    exact initialUpper_restrict (hUses U hdatum _ _ _ g gZ hH hR hbr hreg hsol hgood) (fun _ h => h) hsμ

/-- The shape of a prescribed entry: the alternative of Proposition 11.1, and the real parts lie in `[-b, b]`.
-/
lemma entry_shape {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} {𝒢 : Finpartition Λ} {B J E r ν₁ E' η A enl δ b : ℝ}
    {Ij : Set ℝ} {U : List ℂ} (hrows : M13.IsRowsEntry J E r ν₁ n E' η U)
    (hdatum : IsDatum B J Ij Λ n E' 𝒢 (if η = 0 then [] else U)) (hE' : |E'| ≤ 1 + A / 2 + enl)
    (henl : enl ≤ δ / 2) (hJ10 : J ^ (-10 : ℝ) ≤ δ / 2) (hb : b = 1 + A / 2 + δ) (hJ0 : 0 < J) (hJn : J ≤ n) :
    ((η = 0 ∧ U = [(E' : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) ∧
      (∀ z ∈ U, z.re ∈ Set.Icc (-b) b) ∧ U.length ≤ 2 ∧ |E'| ≤ b := by
  have hJp : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hE'b : |E'| ≤ b := by linarith
  have hshape : (η = 0 ∧ U = [(E' : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η) := by
    rcases hrows.2 with h | ⟨hlo, -, hUz, hpar, -⟩
    · exact Or.inl h
    · have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hJ0 hJn
      exact Or.inr ⟨(Real.rpow_pos_of_pos hn0 _).trans_le hlo, hpar, fun z hz => (hUz z hz).1⟩
  obtain ⟨-, -, -, -, -, hZlen, η₀, -, -, hZ⟩ := id hdatum
  refine ⟨hshape, fun z hz => Set.mem_Icc.2 (abs_le.1 ?_), ?_, hE'b⟩
  · rcases hshape with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.mem_singleton.1 hz, Complex.ofReal_re]
      exact hE'b
    · have h := (hZ z (by rw [ite_eq_right h0.ne']; exact hz)).2
      rw [Numbers.paramExp] at h
      have h' := abs_sub_abs_le_abs_sub z.re E'
      linarith
  · rcases hshape with ⟨-, rfl⟩ | ⟨h0, -⟩
    · exact one_le_two
    · rwa [ite_eq_right h0.ne'] at hZlen

/-- The enlargement of the bulk interval is small once `J₀^{-2}` is. -/
lemma enlargement_le {M j : ℕ} {B Cbulk δ : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (hδ : 0 < δ)
    (h : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ min (1 / 2) (δ / (4 * (Cbulk + 1)))) :
    bulkEnlargement M B Cbulk j ≤ δ / 2 := by
  refine (QD.Lib.BulkInterval.bulkEnlargement_le hB hC j (h.trans (min_le_left _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) zero_le_two)
    hC).trans ?_
  have hC1 : 0 < Cbulk + 1 := by linarith
  have e : Cbulk * (2 * (δ / (4 * (Cbulk + 1)))) = δ / 2 * (Cbulk / (Cbulk + 1)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_of_le_one_right (half_pos hδ).le ((div_le_one hC1).2 (by linarith))

/-- The bound of one entry as one real number. -/
lemma ofReal_add_natCast_mul {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (t : ℕ) :
    ENNReal.ofReal a + ((t + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (a + ((t : ℝ) + 3) * x) := by
  have ht : (0 : ℝ) ≤ (t : ℝ) + 3 := add_nonneg (Nat.cast_nonneg t) (by norm_num)
  rw [ENNReal.ofReal_add ha (mul_nonneg ht hx), ENNReal.ofReal_mul ht, ← ENNReal.ofReal_natCast, Nat.cast_add,
    Nat.cast_ofNat]

/-- The conditions on `M`: `M^{-0.4}` and `J₀^{-2}` are small. -/
lemma eventually_rows_small {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) :
    ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-0.40 : ℝ) ≤ ε₁ ∧
      Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ ε₂ := by
  have hx : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop)
  exact (((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.40 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_le_const h₁).and
    (((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp hx).eventually_le_const h₂)

/-- `4 r^m ≤ exp(J^c)` at a level of `r`. -/
lemma four_pow_le_exp {J r B c : ℝ} {m : ℕ} (hJ : 4 ≤ J) (hr : 1 ≤ r) (hhi : r < J ^ (200 * B))
    (hlog : (200 * B * m + 1) * Real.log J ≤ J ^ c) : 4 * r ^ m ≤ Real.exp (J ^ c) := by
  have hJ0 : 0 < J := by linarith
  have hrJ : r ^ m ≤ J ^ (200 * B * m) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hr) hhi.le _).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
  refine (mul_le_mul hJ hrJ (pow_nonneg (zero_le_one.trans hr) _) hJ0.le).trans ?_
  have h : J * J ^ (200 * B * m) = J ^ (200 * B * m + 1) := by
    rw [Real.rpow_add hJ0, Real.rpow_one, mul_comm]
  rw [h, Real.rpow_def_of_pos hJ0, mul_comm (Real.log J), Real.exp_le_exp]
  exact hlog

end QD.Lib.RowsEventCore
