module

public import QD.Defs.M13.RowsEvent
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.Columns
public import QD.Lib.LongRun
public import QD.Lib.RowsEventCore.Initial

/-!
# Library: Proposition 11.6 and Proposition 11.7 for `RowsEventClaim`, on the Brownian path from zero (§18.1)

The two cited propositions, for one prescribed entry of the lists and with the events of §18: outside an event of
probability `exp(-J^{0.00003})`, the initial estimate at `s_J` implies the event of Proposition 11.1 (from one
comparison time) together with that of Proposition 11.6, and, at one upper parameter, the event of Proposition 11.7.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Lib.RowsEventCore

/-- **Proposition 11.6 for one entry**: the orders `q_*, q₀` and `ν₀` fix the constants of Proposition 11.1; then
`M, J`
large. -/
lemma longprofile_event (hLP : QD.Longprofile.Stmt) {cstar a b Cpr Cgrid Cemp : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hCpr : 1 ≤ Cpr) (hCg : 0 < Cgrid)
    (hCemp : 0 < Cemp) :
    ∃ qs : ℕ, ∀ qN : ℕ, qs ≤ qN → ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qN : ℝ) + 1) < q₀ →
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ (Cd : ℝ) (further : List (ℕ × ℝ)) (q₁ : ℕ) (C Cdist : ℝ) (δ M₁ : ℝ → ℝ) (μ₀ : ℝ), 0 < μ₀ ∧
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
    ∀ (E η : ℝ) (U : List ℂ),
      ((η = 0 ∧ U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
      (∀ z ∈ U, z.re ∈ Set.Icc a b) →
    ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF sa : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η → sJ ≤ sa → sa ≤ sF →
      let S := walkMatrix c Λ
      let Hs : Ω → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S W s ω
      P {ω | InitAt S Cpr ν₀ Cemp q₀ J μ 𝒢 E η U (Hs ω sJ) ∧
          ¬ (M13.PropagationGood S 𝒢 C Cdist δ M₁ μ J (J ^ ν₀) n η U qN Cd further sJ sF sa (Hs ω) ∧
            M13.LongprofileGood S Cpr q₁ J η U sJ sF (Hs ω))} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qs, h1⟩ := hLP cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCg Cemp hCemp
  refine ⟨max qs (10 ^ 15), fun qN hqN q₀ hq₀ ν₀ hν0 hν1 => ?_⟩
  have hq15 : 10 ^ 15 ≤ qN := (le_max_right _ _).trans hqN
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qN := by
    have h : ((10 ^ 15 : ℕ) : ℝ) ≤ qN := Nat.cast_le.2 hq15
    push_cast at h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num
  obtain ⟨Cd0, h2⟩ := h1 qN ((le_max_left _ _).trans hqN) hq8
  set Cd : ℝ := max Cd0 100 with hCd
  obtain ⟨μ₀, hμ0, -, Cfam0, h3⟩ := h2 Cd (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  set Cfam : ℝ := max Cd (Cfam0 qN) with hCfam
  have hfur : ∀ F ∈ [(qN, Cfam)], qN ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam0 F.1 ≤ F.2 := by
    intro F hF
    rw [List.mem_singleton.1 hF]
    exact ⟨le_rfl, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, -, δ, M₁, -, h4⟩ := h3 [(qN, Cfam)] hfur ν₀ hν0 hν1
  have h2q : 1 + 2 ≤ 2 * qN := by omega
  obtain ⟨M₀, J₀, h5⟩ := h4 1 le_rfl qN Cfam (List.mem_singleton_self _) h2q
  refine ⟨Cd, [(qN, Cfam)], 1, C, Cdist, δ, M₁, μ₀, hμ0, M₀, J₀, ?_⟩
  intro M hM J hJ n hn Λ _ hΛ c hcl hcd 𝒢 hdiam E η U hU hre μ hμ hμμ Ω mΩ P ℱ W hW sJ sF sa hsJ hsF hsa hsaF S Hs
  have := hW.1
  have hU' : (η = 0 ∧ ∃ E' : ℝ, U = [(E' : ℂ)]) ∨
      (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η) :=
    hU.imp_left fun h => ⟨h.1, E, h.2⟩
  have hrange : ∀ ω, IsRangeOne (hermitianBM S W sJ ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction S _
  have hmain := h5 M hM J hJ n hn Λ hΛ c hcl hcd 𝒢 hdiam η U hU' hre μ hμ hμμ Ω mΩ P ℱ W hW sJ sF hsJ hsF
    (fun s ω => hermitianBM S W s ω) (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW S sJ sF) hrange sa hsa hsaF
    Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hInit, hnot⟩
  refine ⟨?_, fun hG => hnot ⟨hG.1, hG.2⟩⟩
  dsimp only [InitAt, Set.mem_ofPred_eq] at hInit ⊢
  split_ifs at hInit ⊢ with h0
  · rcases hU with h | h
    · exact ⟨E, h.2, hInit⟩
    · exact absurd h0 h.1.ne'
  · exact hInit

/-- **Proposition 11.7 for one upper parameter**. -/
lemma columns_event (hCol : QD.Columns.Stmt) {cstar a b Cpr Cgrid Cemp : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hCpr : 1 ≤ Cpr) (hCg : 0 < Cgrid)
    (hCemp : 0 < Cemp) :
    ∃ qs : ℕ, ∀ qN : ℕ, qs ≤ qN → ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qN : ℝ) + 1) < q₀ →
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ (Cm : ℝ) (Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (μ₀ : ℝ), 0 < μ₀ ∧
    ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
    ∀ (E η : ℝ) (z : ℂ),
      ((η = 0 ∧ z = E) ∨ (0 < η ∧ M6.IsInitialParams J n [z] ∧ z.im = η)) → z.re ∈ Set.Icc a b →
    ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
      let S := walkMatrix c Λ
      let Hs : Ω → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S W s ω
      P {ω | InitAt S Cpr ν₀ Cemp q₀ J μ 𝒢 E η [z] (Hs ω sJ) ∧
          ¬ M13.ColumnsGood S Cm Csh qN J n η [z] sJ sF (Hs ω)} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨qs, h1⟩ := hCol cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCg Cemp hCemp
  refine ⟨max qs (10 ^ 15), fun qN hqN q₀ hq₀ ν₀ hν0 hν1 => ?_⟩
  have hq15 : 10 ^ 15 ≤ qN := (le_max_right _ _).trans hqN
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qN := by
    have h : ((10 ^ 15 : ℕ) : ℝ) ≤ qN := Nat.cast_le.2 hq15
    push_cast at h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num
  obtain ⟨Cd0, h2⟩ := h1 qN ((le_max_left _ _).trans hqN) hq8
  obtain ⟨μ₀, hμ0, -, Cfam0, h3⟩ := h2 (max Cd0 100) (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  obtain ⟨Cm, -, Csh, -, M₀, J₀, h4⟩ := h3 [] (List.forall_mem_nil _) ν₀ hν0 hν1
  refine ⟨Cm, Csh, μ₀, hμ0, M₀, J₀, ?_⟩
  intro M hM J hJ n hn Λ hΛ c hcl hcd 𝒢 hdiam E η z hz hre μ hμ hμμ Ω mΩ P ℱ W hW sJ sF hsJ hsF S Hs
  have := hW.1
  have hU : (η = 0 ∧ ∃ E' : ℝ, [z] = [(E' : ℂ)]) ∨
      (0 < η ∧ M6.IsInitialParams J n [z] ∧ ∀ w ∈ [z], w.im = η) := by
    rcases hz with h | h
    · exact Or.inl ⟨h.1, E, by rw [h.2]⟩
    · exact Or.inr ⟨h.1, h.2.1, fun w hw => by rw [List.mem_singleton.1 hw]; exact h.2.2⟩
  have hre' : ∀ w ∈ [z], w.re ∈ Set.Icc a b := fun w hw => by
    rwa [List.mem_singleton.1 hw]
  have hrange : ∀ ω, IsRangeOne (hermitianBM S W sJ ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction S _
  have hmain := h4 M hM J hJ n hn Λ hΛ c hcl hcd 𝒢 hdiam η [z] hU hre' rfl μ hμ hμμ Ω mΩ P ℱ W hW sJ sF hsJ hsF
    (fun s ω => hermitianBM S W s ω) (QD.Lib.LongRun.isBrownianInterval_hermitianBM hW S sJ sF) hrange
    Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hInit, hnot⟩
  refine ⟨?_, fun hG => hnot hG⟩
  dsimp only [InitAt, Set.mem_ofPred_eq] at hInit ⊢
  split_ifs at hInit ⊢ with h0
  · rcases hz with h | h
    · exact ⟨E, by rw [h.2], hInit⟩
    · exact absurd h0 h.1.ne'
  · exact hInit

end QD.Lib.RowsEventCore
