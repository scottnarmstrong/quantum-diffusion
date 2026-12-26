module

public import QD.Statements.M8.M8PersistClaim
public import QD.Proofs.M8PersistClaim.Reduce
public import QD.Lib.M8Lengths

/-!
# The frame of the proof of `M8PersistClaim` (§13.5)

`Shape bad` is the form of the claim with the set of failing samples replaced by those where the sample-path predicate `bad`
holds (with the constants chosen in the order of the paper, as in the statement). The statement is `Shape` of the
target predicate (`stmt_iff`). The steps of the proof are `Shape` of `BadReached` (stopped reached sides, outside the
exceptions of the inputs) and of `BadOpen` (right-openness). `Shape.of_two` is the union bound: it combines the constants of
two shapes and splits `ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8PersistClaim

/-- A predicate on one sample path of the comparison: the data `S, 𝒬, C_pr, q_in, μ₀, μ, E, ℓ, ℓ_in, Λ_obs, q_pol, q_*`, the path
`Ĥ`, the corrections `Ỹ'`, the initial trace fields `g₀` and the final time. -/
abbrev BadPred : Type :=
  ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}, Matrix Λ Λ ℝ → Matrix Λ Λ ℂ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ →
    Finset (Fin 3 → ℤ) → ℕ → ℕ → (ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) →
    (ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → (ℕ → Λ → ℂ) → ℝ → Prop

/-- The claim with the failing samples given by `bad`. -/
def Shape (bad : BadPred) : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let sFin := M8.finTime ℓ
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    P[|F] {ω | bad S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω)
      (g₀ ω) sFin} ≤ ENNReal.ofReal ε

/-- The target predicate: a successful initialization that does not reach `s_fin` without a failure. -/
def target : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sFin =>
  M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ (M8.startTime ℓin) ∧
    ¬ (M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sFin ∧
      M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar Hhat Ytilde g₀ sFin)

/-- The statement is the shape of the target predicate. -/
theorem stmt_of_shape (h : Shape target) : Stmt := h

/-- The initial time is at most the final time. -/
lemma startTime_le_finTime {M : ℕ} {b₁ b₂ cbox Θ ℓ : ℝ} (hM : 1 ≤ M) (h : M8.IsSetup M b₁ b₂ cbox Θ ℓ) :
    M8.startTime (M8.ellIn M Θ) ≤ M8.finTime ℓ := by
  obtain ⟨h1, h2, -⟩ := QD.Lib.M8Lengths.ellIn_bounds hM h
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < M8.ellIn M Θ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) h1
  have := Real.rpow_le_rpow_of_nonpos hpos h2 (by norm_num : (-2 : ℝ) ≤ 0)
  rw [M8.startTime, M8.finTime]
  linarith

/-- The union bound: two shapes whose predicates cover the target (when `s₀ ≤ s_fin`) give the target's shape. -/
theorem Shape.of_two {p₁ p₂ t : BadPred} (h₁ : Shape p₁) (h₂ : Shape p₂)
    (hsub : ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ)
      (Λobs : Finset (Fin 3 → ℤ)) (qpol qStar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (g₀ : ℕ → Λ → ℂ) (sF : ℝ), M8.startTime ℓin ≤ sF →
      t S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF →
      p₁ S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF ∨
        p₂ S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF) :
    Shape t := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨m₁, hm₁, hm₁', k₁⟩ := h₁ cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨m₂, hm₂, -, k₂⟩ := h₂ cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, (min_le_left _ _).trans hm₁', fun μ hμ hμle => ?_⟩
  obtain ⟨n₁, hn₁, hn₁', l₁⟩ := k₁ μ hμ (hμle.trans (min_le_left _ _))
  obtain ⟨n₂, hn₂, -, l₂⟩ := k₂ μ hμ (hμle.trans (min_le_right _ _))
  refine ⟨min n₁ n₂, lt_min hn₁ hn₂, (min_le_left _ _).trans_lt hn₁',
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨q₁, r₁⟩ := l₁ μ₀ hμ₀ (hμ₀le.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨q₂, r₂⟩ := l₂ μ₀ hμ₀ (hμ₀le.trans (min_le_right _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨max q₁ q₂, fun qStar hq qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  obtain ⟨M₁, u₁⟩ := r₁ qStar (le_of_max_le_left hq) qin cbox hcbox Cgrid hCgrid (ε / 2) (half_pos hε)
  obtain ⟨M₂, u₂⟩ := r₂ qStar (le_of_max_le_right hq) qin cbox hcbox Cgrid hCgrid (ε / 2) (half_pos hε)
  refine ⟨max (max M₁ M₂) 1, fun M hM Θ ℓ hset hcell E hE Λ inst hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have e₁ := u₁ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc
    hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have e₂ := u₂ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc
    hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hs := startTime_le_finTime hM1 hset
  calc _ ≤ P[|F] ({ω | p₁ S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
          (Ytilde ω) (g₀ ω) sFin} ∪ {ω | p₂ S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar
          (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) (g₀ ω) sFin}) :=
        measure_mono fun ω hω => hsub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hω
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add e₁ e₂
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf

/-- `BadReached` as a predicate of the frame. -/
def badReached : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  BadReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF

/-- `BadOpen` as a predicate of the frame. -/
def badOpen : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  BadOpen S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF

/-- Step 6: the two steps give the statement (no first crossing, and the union bound). -/
theorem stmt_of_steps (h₁ : Shape badReached) (h₂ : Shape badOpen) : Stmt :=
  stmt_of_shape (Shape.of_two h₁ h₂ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs h => bad_cases hs h.1 h.2)

end QD.M8PersistClaim
