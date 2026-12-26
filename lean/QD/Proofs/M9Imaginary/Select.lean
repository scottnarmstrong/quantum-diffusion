module

public import QD.Statements.M9.M9Selection
public import QD.Proofs.M9Imaginary.Numbers

/-!
# Lemma 14.7: the correction of Lemma 14.6 at two parameters

proof of Lemma 14.7: Lemma 14.6 with `u = Θ` for the two single parameters `E_* + iη_i` gives one correction
`V` supported on at most `J_-^{B_s}` sites, outside probability `e^{-4u}`, such that `H - V` satisfies the initial estimates of
both parameters (`selection`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Imaginary

/-- The strict family of Lemma 14.6 at the proof of Lemma 14.8 for the single parameter `z`, as in the statement of Lemma 14.7.
-/
def Strict {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J : ℝ) (𝒢 : Finpartition Λ) (z : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧ ∃ g : Λ → ℂ, IsUpperSolution H' S (timeOf J) z g ∧
    CrudeBoundsCore Cpr q₀ J (J ^ (0.8 * ν₀)) H' (shiftedResolvent H' S (timeOf J) z g) ∧
    (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
      ExcessesAtMost Cemp ((M : ℝ) ^ (-0.40 : ℝ)) Q (shiftedResolvent H' S (timeOf J) z g) g) ∧
    distFromWalk S (cellAverage 𝒢) (timeOf J) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
        (twoRes (shiftedResolvent H' S (timeOf J) z g) (shiftedResolvent H' S (timeOf J) z g)ᴴ) ≤
      ENNReal.ofReal ((M : ℝ) ^ (-0.40 : ℝ)) ∧
    distSame (tauOf J) z.im (twoRes (shiftedResolvent H' S (timeOf J) z g) (shiftedResolvent H' S (timeOf J) z g))
        (walkKernel S (timeOf J) (scStieltjes z) (scStieltjes z)) ≤ (M : ℝ) ^ (-0.40 : ℝ) ∧
    ∀ i, displacementError (tauOf J) z.im i
        (twoRes (shiftedResolvent H' S (timeOf J) z g) (shiftedResolvent H' S (timeOf J) z g)ᴴ)
        (walkKernel S (timeOf J) (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 5

/-- **Lemma 14.6 at two single parameters** (proof of Lemma 14.7). -/
lemma selection (h : QD.M9Selection.Stmt) (a b : ℝ) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (cstar : ℝ)
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∃ u₀ J₀ : ℝ, ∀ Jm : ℝ, J₀ ≤ Jm → ∀ u : ℝ, u₀ ≤ u → u ≤ Jm →
    ∀ (n M : ℕ), M6.IsInitialSetup p.ν₀ Jm n M →
    20 ≤ Jm → 2 ≤ Jm ^ (0.2 * p.ν₀) → 1 ≤ M → (M : ℝ) ≤ Jm ^ p.ν₀ → 2 * (M : ℝ) ^ (-0.40 : ℝ) ≤ μ₀ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢 →
    ∀ z₁ z₂ : ℂ, M6.IsInitialParams Jm n [z₁] → M6.IsInitialParams Jm n [z₂] →
      z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    let S := walkMatrix c Λ
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W (timeOf Jm).toNNReal ω
    1 / 4 < P {ω | Strict S Cpr p.ν₀ Cemp p.q₀ Jm 𝒢 z₁ (H ω) ∧ Strict S Cpr p.ν₀ Cemp p.q₀ Jm 𝒢 z₂ (H ω)} →
    ∃ Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Measurable Vsel ∧
      P {ω | ¬ ((Vsel (H ω)).IsHermitian ∧ IsRangeOne (Vsel (H ω)) ∧
          (M6.InitialEstimateUpper S Cpr p.ν₀ Cemp p.q₀ Jm (2 * (M : ℝ) ^ (-0.40 : ℝ)) 𝒢 [z₁] (H ω - Vsel (H ω)) ∧
            M6.InitialEstimateUpper S Cpr p.ν₀ Cemp p.q₀ Jm (2 * (M : ℝ) ^ (-0.40 : ℝ)) 𝒢 [z₂] (H ω - Vsel (H ω))) ∧
          ∃ A : Finset (Fin 3 → ℤ), (∀ x y : Λ × Fin M, Vsel (H ω) x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A) ∧
            (A.card : ℝ) ≤ Jm ^ p.Bs ∧ matOpNorm (Vsel (H ω)) ≤ 2 * Jm)} ≤
        ENNReal.ofReal (Real.exp (-4 * u)) := by
  obtain ⟨Cpr₀, Cbulk₀, h1⟩ := h a b ha hab hb cstar hc0 hc1
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h2⟩ := h1 Cpr Cbulk hCpr hCbulk
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp i1 i2 i3 i4 hpν hpγ Cemp hCemp hq1 hq2 hq3 => ?_⟩
  obtain ⟨μ₀, hμ₀, -, u₀, J₀, h3⟩ := h2 p hp i1 i2 i3 i4 hpν hpγ Cemp hCemp hq1 hq2 hq3
  refine ⟨μ₀, hμ₀, u₀, J₀, fun Jm hJ u hu huJ n M hsetup h20 h2ν hM hMJ hμ c hc hd Ω mΩ P ℱ W hW Λ hΛ 𝒢 h𝒢 z₁ z₂
    hp1 hp2 hr1 hr2 => ?_⟩
  intro S H hprob
  have hν0 : 0 < p.ν₀ := hp.1
  have hν1 : p.ν₀ ≤ 1 := hp.2.1.trans (by norm_num)
  have hJ1 : 1 ≤ Jm := by linarith
  have hB : 1 ≤ p.B := by
    have h26 : 26000 * (10 : ℝ) ^ (16 : ℕ) < p.b₃ := hp.2.2.2.1
    have hmax := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h4 : 1000 * p.b₃ ≤ p.B := ((le_max_left _ _).trans ((le_max_right _ _).trans hmax.le))
    have h5 : (1 : ℝ) ≤ (10 : ℝ) ^ (16 : ℕ) := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨hR, hinv, hRR, hμμ, hδ⟩ := margins (M := M) h20 hν0 hν1 h2ν hM hMJ
  have h90 : 0 ≤ Jm ^ (-90 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hm0 : 0 ≤ (M : ℝ) ^ (-0.40 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 := h3 Jm hJ u hu huJ n M hsetup c hc hd Ω mΩ P ℱ W hW Λ hΛ 𝒢 h𝒢 [[z₁], [z₂]] []
    (fun U hU => by
      rcases List.mem_pair.1 hU with rfl | rfl
      exacts [hp1, hp2])
    (fun U hU z hz => by
      rcases List.mem_pair.1 hU with rfl | rfl
      · rwa [List.mem_singleton.1 hz]
      · rwa [List.mem_singleton.1 hz])
    (fun E hE => absurd hE List.not_mem_nil) false Jm le_rfl
    ((Real.rpow_one Jm).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ1 hB))
    (Jm ^ (0.8 * p.ν₀)) ((M : ℝ) ^ (-0.40 : ℝ)) ((M : ℝ) ^ (-0.40 : ℝ)) ((M : ℝ) ^ (-0.40 : ℝ)) (1 / 5) 0 0
    (Jm ^ p.ν₀) (2 * (M : ℝ) ^ (-0.40 : ℝ)) (2 * (M : ℝ) ^ (-0.40 : ℝ)) (2 * (M : ℝ) ^ (-0.40 : ℝ)) (1 / 4)
    (Jm ^ (-90 : ℝ)) (Jm ^ (-90 : ℝ)) hR le_rfl hinv hRR hμμ hμμ hμμ hδ (sub_zero _).ge (sub_zero _).ge hm0 hμ hμ hμ
    le_rfl
  have hstrict : ∀ (z : ℂ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Strict S Cpr p.ν₀ Cemp p.q₀ Jm 𝒢 z H' →
      ∃ gU : ℂ → Λ → ℂ, (∀ w ∈ [z], IsUpperSolution H' S (timeOf Jm) w (gU w)) ∧
        (∀ w ∈ [z], CrudeBoundsCore Cpr p.q₀ Jm (Jm ^ (0.8 * p.ν₀)) H'
          (shiftedResolvent H' S (timeOf Jm) w (gU w))) ∧
        (∀ w ∈ [z], ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q →
          ExcessesAtMost Cemp ((M : ℝ) ^ (-0.40 : ℝ)) Q (shiftedResolvent H' S (timeOf Jm) w (gU w)) (gU w)) ∧
        (∀ w₁ ∈ [z], ∀ w₂ ∈ [z],
          distFromWalk S (cellAverage 𝒢) (timeOf Jm) w₁ (conj w₂) (scStieltjes w₁) (scStieltjes (conj w₂)) (gU w₁)
              (fun x => conj (gU w₂ x))
              (twoRes (shiftedResolvent H' S (timeOf Jm) w₁ (gU w₁))
                (shiftedResolvent H' S (timeOf Jm) w₂ (gU w₂))ᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.40 : ℝ)) ∧
          distSame (tauOf Jm) w₁.im
              (twoRes (shiftedResolvent H' S (timeOf Jm) w₁ (gU w₁)) (shiftedResolvent H' S (timeOf Jm) w₂ (gU w₂)))
              (walkKernel S (timeOf Jm) (scStieltjes w₁) (scStieltjes w₂)) ≤ (M : ℝ) ^ (-0.40 : ℝ)) ∧
        ∀ w ∈ [z], ∀ i, displacementError (tauOf Jm) w.im i
            (twoRes (shiftedResolvent H' S (timeOf Jm) w (gU w)) (shiftedResolvent H' S (timeOf Jm) w (gU w))ᴴ)
            (walkKernel S (timeOf Jm) (scStieltjes w) (scStieltjes (conj w))) ≤ 1 / 5 := by
    rintro z H' ⟨-, -, g, h1, h2, h3, h4, h5, h6⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨fun _ => g, h1, h2, h3, ⟨h4, h5⟩, h6⟩
  obtain ⟨Vsel, hm, hbad⟩ := h4 (lt_of_lt_of_le hprob (measure_mono fun ω hω =>
    ⟨hω.1.1, hω.1.2.1, fun U hU => by
      rcases List.mem_pair.1 hU with rfl | rfl
      exacts [hstrict _ _ hω.1, hstrict _ _ hω.2], fun E hE => absurd hE List.not_mem_nil⟩))
  refine ⟨Vsel, hm, (measure_mono fun ω => mt fun hgood => ?_).trans hbad⟩
  obtain ⟨g1, g2, ⟨g3, g4, gU, -⟩, g5⟩ := hgood
  obtain ⟨gU₁, h11, h12, h13, h14, h15⟩ := gU [z₁] List.mem_cons_self
  obtain ⟨gU₂, h21, h22, h23, h24, h25⟩ := gU [z₂] (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨g1, g2, ⟨⟨g3, g4, gU₁, h11, h12, h13, h14, h15⟩, ⟨g3, g4, gU₂, h21, h22, h23, h24, h25⟩⟩, g5⟩

end QD.M9Imaginary
