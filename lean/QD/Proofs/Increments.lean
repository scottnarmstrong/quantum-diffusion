module

public import QD.Statements.M3.Increments
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.Stability
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M3.M3Drift
public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Residual
public import QD.Statements.M3.M3Trace
public import QD.Statements.M3.M3Ward
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.Increments.Tails
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.SiteFacts

/-!
# Proposition 7.1 

The increments of `𝒴`, `C°_{τ'}` and `𝒞_{τ'}` are read from their coefficients: at each time of the stopped interval the
lemmas of §7 bound the noise and the drift over a group of roots (`QD.Increments.scaled_bounds`), and the maximal
inequality gives the increments. The block changes come from the representation of the resolvent and nets of the unit sphere.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.Increments

/-- The branch of the stability lemma, as the solution of (5.1) of the right kind. -/
lemma branch_cases {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} {H : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    {S : Matrix σ σ ℝ} {s E η : ℝ} {g : σ → ℂ} (h : M4.IsStabilityBranch H S s ⟨E, η⟩ g) :
    (if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g) ∧
      SolvesShifted H S s ⟨E, η⟩ g := by
  rcases h with h | ⟨h0, h⟩
  · have hpos : 0 < η := h.1
    exact ⟨by rwa [ite_eq_left hpos], h.2.1⟩
  · have h0' : η = 0 := h0
    have e : (⟨E, η⟩ : ℂ) = (E : ℂ) := by
      rw [h0']
      rfl
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right (by rw [h0']; exact lt_irrefl 0)]
      exact h
    · rw [e]
      exact h.2.1

end QD.Increments

open QD QD.Increments QD.Lib.TransformLine QD.Lib.ContinuationInverses QD.Lib.CoeffContinuity QD.Lib.Coeff
open QD.Lib.SiteFacts

theorem QD.Increments.proof : QD.M1Recover.Stmt → QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.M2Maximal.Stmt →
    QD.M3Drift.Stmt → QD.M3Noise.Stmt → QD.M3Residual.Stmt → QD.M3Trace.Stmt → QD.M3Ward.Stmt → QD.Stability.Stmt →
    QD.M2NetsClaim.Stmt → QD.ItoIntegralExists.Stmt → QD.Increments.Stmt := by
  intro _ _ hIto hMax hDrift hNoise hRes hTrace hWard _ hNets _ cstar hc0 hc1 a b ha hab hb
  obtain ⟨CD, LD, εD, hCD, hLD, hεD, hDrift'⟩ := hDrift cstar hc0 hc1 a b ha hab hb
  obtain ⟨_, _, hDrift⟩ := hDrift' 1 one_pos
  obtain ⟨CN, LN, hCN, -, hNoise⟩ := hNoise cstar hc0 hc1 a b ha hab hb
  obtain ⟨_, CR, LR, εR, -, hCR, -, hεR, hRes⟩ := hRes a b ha hab hb cstar hc0 hc1
  obtain ⟨CT, LT, εT, hCT, -, hεT, hTrace⟩ := hTrace cstar hc0 hc1 a b ha hab hb
  obtain ⟨CW, LW, εW, -, -, hεW, hWard⟩ := hWard cstar hc0 hc1 a b ha hab hb
  set A₀ : ℝ := max |a| |b| with hA₀
  have hA2 : A₀ < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hAE : ∀ E ∈ Set.Icc a b, |E| ≤ A₀ := fun E hE => abs_le_max_abs_abs hE.1 hE.2
  set c₀ : ℝ := √((4 - A₀ ^ 2) / 64) with hc₀def
  have hc₀ : 0 < c₀ := by
    refine Real.sqrt_pos.2 (div_pos ?_ (by norm_num))
    have h0 : 0 ≤ A₀ := le_trans (abs_nonneg a) (le_max_left _ _)
    nlinarith
  set K := sizeC CN CR CT CD c₀ with hKdef
  have hK : 0 < K := (sizeC_facts hCN hCR hCD hc₀).1
  set C : ℝ := 2 * (K + 1) + 16 * (CD + CT + 1) + 40 with hCdef
  have hC1 : 2 * (K + 1) ≤ C := by rw [hCdef]; linarith
  have hC2 : 16 * (CD + CT + 1) ≤ C := by rw [hCdef]; linarith
  have hC3 : 40 ≤ C := by rw [hCdef]; linarith
  set L₀ : ℝ := max LD (max LN (max LR (max LT LW))) with hL₀
  set ε₂₀ : ℝ := min εD (min εR (min εT (min εW (min (1 / 256) c₀)))) with hε₂₀
  refine ⟨C, 1 / 2, L₀, ε₂₀, lt_of_lt_of_le (by norm_num) hC3, by norm_num, hLD.trans (le_max_left _ _),
    lt_min hεD (lt_min hεR (lt_min hεT (lt_min hεW (lt_min (by norm_num) hc₀)))), ?_⟩
  intro ν₀ hν hν' L hL ε₂ hε hε' n Λ hΛ c hc hdeg M hM E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup 𝒢 sIn s' h₀ hss hs1
    hs0 hheight Ω mΩ P ℱ W hW σ hσ hσ0 H' gf υ υstar S Wc R 𝒬 h ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ g₁ g₂ X realPair vR σ'
    live hHm hHh hHrep hgf hυm hυs hdata w hw bnd big
  -- the constants at this scale
  have hLD' : LD ≤ L := (le_max_left _ _).trans hL
  have hL1 : max LN (max LR (max LT LW)) ≤ L := (le_max_right _ _).trans hL
  have hLN' : LN ≤ L := (le_max_left _ _).trans hL1
  have hL2 : max LR (max LT LW) ≤ L := (le_max_right _ _).trans hL1
  have hLR' : LR ≤ L := (le_max_left _ _).trans hL2
  have hL3 : max LT LW ≤ L := (le_max_right _ _).trans hL2
  have hLT' : LT ≤ L := (le_max_left _ _).trans hL3
  have hLW' : LW ≤ L := (le_max_right _ _).trans hL3
  have hεD' : ε₂ ≤ εD := hε'.trans (min_le_left _ _)
  have e1 : ε₂ ≤ min εR (min εT (min εW (min (1 / 256) c₀))) := hε'.trans (min_le_right _ _)
  have hεR' : ε₂ ≤ εR := e1.trans (min_le_left _ _)
  have e2 : ε₂ ≤ min εT (min εW (min (1 / 256) c₀)) := e1.trans (min_le_right _ _)
  have hεT' : ε₂ ≤ εT := e2.trans (min_le_left _ _)
  have e3 : ε₂ ≤ min εW (min (1 / 256) c₀) := e2.trans (min_le_right _ _)
  have hεW' : ε₂ ≤ εW := e3.trans (min_le_left _ _)
  have e4 : ε₂ ≤ min (1 / 256) c₀ := e3.trans (min_le_right _ _)
  have hε256 : ε₂ ≤ 1 / 256 := e4.trans (min_le_left _ _)
  have hεc : ε₂ ≤ c₀ := e4.trans (min_le_right _ _)
  have hR : 1 ≤ R := Real.one_le_rpow (le_trans (le_trans one_le_two (hLD.trans hLD')) le_rfl) hν.le
  replace hDrift := hDrift ν₀ hν hν' L hLD' ε₂ hε hεD' n Λ hΛ c hc hdeg M hM
  replace hNoise := hNoise ν₀ hν hν' L hLN' n Λ hΛ c hc hdeg M hM
  replace hRes := hRes ν₀ hν hν' L hLR' ε₂ hε hεR' n Λ hΛ c hc hdeg M hM
  replace hTrace := hTrace ν₀ hν hν' L hLT' ε₂ hε hεT' n Λ hΛ c hc hdeg M hM
  replace hWard := hWard ν₀ hν hν' L hLW' ε₂ hε hεW' n Λ hΛ c hc hdeg M hM
  -- the walk and the grid
  have hsymm : ∀ x y, S x y = S y x := Lib.Walk.walkMatrix_symm
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS0 : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hsymm hS0 Lib.Walk.walkMatrix_row_sum
  set Q₀ := Lib.realAverage 𝒢 with hQ₀
  have e𝒬 : 𝒬 = cplx Q₀ := Lib.cellAverage_eq_cplx 𝒢
  have hQt : (cplx Q₀)ᵀ = cplx Q₀ := by
    rw [hQ₀, ← Lib.cellAverage_eq_cplx]
    exact Lib.cellAverage_transpose 𝒢
  have hQsymm : ∀ x y, Q₀ x y = Q₀ y x := by
    intro x y
    have h1 := congrFun (congrFun hQt y) x
    exact Complex.ofReal_injective h1
  have hQ0 : ∀ x y, 0 ≤ Q₀ x y := Lib.realAverage_nonneg 𝒢
  have hQrow : ∀ x, ∑ y, Q₀ x y = 1 := Lib.realAverage_row_sum 𝒢
  have hQn : ‖cplx Q₀‖ ≤ 1 := Lib.Walk.norm_cplx_le_one_of_symm_stochastic Q₀ hQsymm hQ0 hQrow
  -- the times
  obtain ⟨h₀0, hk, htime⟩ := time_facts hss hs1 hη hs0 hheight
  have hσ' : ∀ ω, σ' ω ≤ s' := fun ω => min_le_right _ _
  have hζ₁ : ζ₁ ∈ ({ζ₁, ζ₂} : Set ℂ) := Set.mem_insert _ _
  have hζ₂ : ζ₂ ∈ ({ζ₁, ζ₂} : Set ℂ) := Set.mem_insert_of_mem _ rfl
  -- the semicircle values
  have ha₁ : ‖mζ ζ₁‖ ≤ 1 ∧ ‖mζ ζ₁‖ ^ 2 * (1 + η) ≤ 1 ∧ c₀ ≤ (mζ ζ₁).im :=
    msc_facts hA2 (hAE E₁ hE₁) hη hη1 rfl
  have ha₂ : ‖mζ ζ₂‖ ≤ 1 ∧ ‖mζ ζ₂‖ ^ 2 * (1 + η) ≤ 1 ∧ c₀ ≤ (mζ ζ₂).im :=
    msc_facts hA2 (hAE E₂ hE₂) hη hη1 rfl
  have hm₁n : ‖m₁‖ = ‖mζ ζ₁‖ := by
    change ‖if up₁ then mζ ζ₁ else starRingEnd ℂ (mζ ζ₁)‖ = _
    cases up₁ <;> simp
  have hm₂n : ‖m₂‖ = ‖mζ ζ₂‖ := by
    change ‖if up₂ then mζ ζ₂ else starRingEnd ℂ (mζ ζ₂)‖ = _
    cases up₂ <;> simp
  have hm0 : ∀ m : ℂ, c₀ ≤ m.im → ‖m‖ ≠ 0 := by
    intro m hm h0
    rw [norm_eq_zero.1 h0, Complex.zero_im] at hm
    exact absurd hm (not_le.2 hc₀)
  have hm₁0 : m₁ ≠ 0 := fun h0 => hm0 _ ha₁.2.2 (by rw [← hm₁n, h0, norm_zero])
  have hm₂0 : m₂ ≠ 0 := fun h0 => hm0 _ ha₂.2.2 (by rw [← hm₂n, h0, norm_zero])
  -- the signs of an opposite pair
  have hopposite : up₁ ≠ up₂ → up₁ = true ∧ up₂ = false := by
    intro hne
    cases h1 : up₁
    · exact absurd ((hup h1).trans h1.symm) hne.symm
    · cases h2 : up₂
      · exact ⟨rfl, rfl⟩
      · exact absurd (h1.trans h2.symm) hne
  -- the facts at one time of the stopped interval
  have point : ∀ t ω, live t ω →
      (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ),
        (if 0 < η then IsUpperSolution (H' t ω) S t ζ (gf ζ t ω)
          else IsPositiveBranch (H' t ω) S t ζ.re (gf ζ t ω)) ∧
        SolvesShifted (H' t ω) S t ζ (gf ζ t ω) ∧
        IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (Gf ζ t ω) (Gf ζ t ω) * cplx S)) ∧
        (∀ x y : Λ, ∀ u u' : Fin M → ℂ, M3.IsUnitVec u → M3.IsUnitVec u' →
          ∑ ι, ‖star u ⬝ᵥ (block (resolventNoise S t (Gf ζ t ω) ι) x y *ᵥ u')‖ ^ 2 ≤
            4 * CT * υstar ω ^ 2 / M * h₀ ^ 2) ∧
        ∀ x y : Λ, ‖block (M3.resolventDriftOn S t (Gf ζ t ω) Finset.univ) x y‖ ≤
          4 * CD * R ^ 200 * υstar ω * h₀ ^ 2) ∧
      IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (G₁ t ω) (G₁ t ω) * cplx S)) ∧
      IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (G₂ t ω) (G₂ t ω) * cplx S)) ∧
      ∀ 𝒮 : Finset (Root Λ),
        (IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (X t ω * cplx S)) ∧
          IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (cplx S * X t ω))) ∧
        (familyVariance (onRoots 𝒮 (fun ι => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) •
              M7.contNoise S t s' (G₁ t ω) (G₂ t ω) ι)) ≤ K * R ^ 2000 * υstar ω * h₀ ^ 2 ∧
          ‖(((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • ∑ r ∈ 𝒮, M7.contRootDrift S t s' (G₁ t ω) (G₂ t ω) r‖ ≤
            K * R ^ 2000 * υstar ω * h₀ ^ 2) ∧
        (up₁ ≠ up₂ →
          (familyVariance (onRoots 𝒮 (M7.centredCircNoise S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s'
                (G₁ t ω) (G₂ t ω))) ≤ K * R ^ 2000 * υstar ω * h₀ ^ 2 ∧
            ‖∑ r ∈ 𝒮, M7.centredCircRootDrift S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) r‖ ≤
              K * R ^ 2000 * υstar ω * h₀ ^ 2) ∧
          (realPair → IsUnit (facM S (1 - s') (M7.contPoint S t s' (G₁ t ω) (G₂ t ω))) ∧
            familyVariance (onRoots 𝒮 (M7.comparisonNoise S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω))) ≤
              K * R ^ 2000 * υstar ω * h₀ ^ 2 ∧
            ‖∑ r ∈ 𝒮, M7.comparisonRootDrift S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) r‖ ≤
              K * R ^ 2000 * υstar ω * h₀ ^ 2)) := by
    intro t ω hlive
    have htI : sIn ≤ t := hlive.1
    have hts' : t ≤ s' := hlive.2.trans (hσ' ω)
    obtain ⟨hpos, hδH, hh2, hh0⟩ := htime t htI hts'
    have hh2' := (hheight t htI hts').2
    have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
    have htsR : (t : ℝ) ≤ s' := NNReal.coe_le_coe.2 hts'
    have ht1 : (t : ℝ) ≤ 1 := htsR.trans hs1
    have hH : (H' t ω).IsHermitian := isHermitian_of_repr (hHh ω) _ (hHrep t ω htI)
    obtain ⟨hυ0, hυle, hpar, hsame, hopp, -⟩ := hdata t ω hlive
    have hυ1 : υ t ω ≤ 1 := hυle.trans (hυs ω).2
    have hυstar0 : 0 ≤ υstar ω := (hυs ω).1.le
    have hh4 : heightLength (1 - (t : ℝ)) η ^ 2 ≤ 4 * h₀ ^ 2 := by
      have := pow_le_pow_left₀ hh0.le hh2' 2
      linear_combination this
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    -- the lemmas at one parameter
    have param : ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ),
        (((if 0 < η then IsUpperSolution (H' t ω) S t ζ (gf ζ t ω)
            else IsPositiveBranch (H' t ω) S t ζ.re (gf ζ t ω)) ∧
          SolvesShifted (H' t ω) S t ζ (gf ζ t ω)) ∧ M4.IsStabilityBranch (H' t ω) S t ζ (gf ζ t ω)) ∧
        (M3.FourthPowerHyp (υ t ω) (h t) (Gf ζ t ω) ∧
          M3.DataBounds S t η (mζ ζ) n L R ε₂ (Gf ζ t ω) (gf ζ t ω)) ∧
        ∀ G' ∈ ({Gf ζ t ω, (Gf ζ t ω)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
          (IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes G' G' * cplx S)) ∧ matOpNorm (traceSolve S t G') ≤ 2) ∧
          (∀ 𝒮 : Finset (Root Λ), (∀ x, ‖M3.traceDriftOn S t G' 𝒮 x‖ ≤ CD * R ^ 140 * υ t ω * h t ^ 2) ∧
            ∀ x y, matOpNorm (block (M3.resolventDriftOn S t G' 𝒮) x y) ≤ CD * R ^ 200 * υ t ω * h t ^ 2) ∧
          (∀ 𝒮 : Finset (Root Λ), ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G' (direction S ι)) ι x‖ ^ 2 ≤
            (CT * R ^ 30 * υ t ω * h t) ^ 2) ∧
          ∀ (x y : Λ) (u u' : Fin M → ℂ), M3.IsUnitVec u → M3.IsUnitVec u' →
            ∑ ι, ‖star u ⬝ᵥ (block (resolventNoise S t G' ι) x y *ᵥ u')‖ ^ 2 ≤
              CT * (M : ℝ)⁻¹ * υ t ω ^ 2 * h t ^ 2 := by
      intro ζ hζ
      obtain ⟨E, hE, rfl⟩ : ∃ E ∈ Set.Icc a b, ζ = ⟨E, η⟩ := by
        rcases hζ with h1 | h1
        · exact ⟨E₁, hE₁, h1⟩
        · exact ⟨E₂, hE₂, h1⟩
      obtain ⟨hbr, hfour, hdb, -⟩ := hpar _ hζ
      refine ⟨⟨branch_cases hbr, hbr⟩, ⟨hfour, hdb⟩, fun G' hG' => ?_⟩
      have hD := (hDrift (H' t ω) hH t ht0 ht1 E η hE hη hη1 (gf ⟨E, η⟩ t ω) hbr (υ t ω) hυ0 hυ1 hfour hdb).1 G' hG'
      have hWs := (hWard (H' t ω) hH t ht0 ht1 E η hE hη hη1 (gf ⟨E, η⟩ t ω) hbr).2.1 hdb G' hG'
      have hT := hTrace (H' t ω) hH t ht0 ht1 E η hE hη hη1 (gf ⟨E, η⟩ t ω) hbr (υ t ω) hυ0 hυ1 hfour hdb G' hG'
      refine ⟨⟨hD.1, hWs.2.1⟩, fun 𝒮 => ⟨(hD.2 𝒮).2.1, (hD.2 𝒮).2.2.2.2⟩, fun 𝒮 x => ?_, fun x y u u' hu hu' => ?_⟩
      · refine sum_sq_onRoots_of_sqrt
          (mul_nonneg (mul_nonneg (mul_nonneg hCT.le (pow_nonneg hR0 _)) hυ0.le) hh0.le) x fun r hr => ?_
        exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ((hT.2 𝒮 r hr).1 x)
      · have h1 := (hT.2 Finset.univ (Sum.inl x) (Finset.mem_univ _)).2.2 x y u u' hu hu'
        refine le_trans (le_of_eq ?_) h1
        exact (Finset.sum_fiberwise Finset.univ (fun ι : CubeDirection Λ M => ι.root) _).symm
    have hGmem : ∀ (up : Bool) (F : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        (if up then F else Fᴴ) ∈ ({F, Fᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
      intro up F
      cases up
      · exact Set.mem_insert_of_mem _ rfl
      · exact Set.mem_insert _ _
    obtain ⟨⟨⟨hbr₁, hS₁⟩, hB₁⟩, ⟨hF₁, hDB₁⟩, hP₁⟩ := param ζ₁ hζ₁
    obtain ⟨⟨⟨hbr₂, hS₂⟩, hB₂⟩, ⟨hF₂, hDB₂⟩, hP₂⟩ := param ζ₂ hζ₂
    have hG₁ := hP₁ (G₁ t ω) (hGmem up₁ _)
    have hG₂ := hP₂ (G₂ t ω) (hGmem up₂ _)
    refine ⟨fun ζ hζ => ?_, hG₁.1.1, hG₂.1.1, ?_⟩
    · obtain ⟨⟨⟨hbr, hSo⟩, -⟩, -, hP⟩ := param ζ hζ
      have hG := hP (Gf ζ t ω) (Set.mem_insert _ _)
      refine ⟨hbr, hSo, hG.1.1, fun x y u u' hu hu' => ?_, fun x y => ?_⟩
      · refine (hG.2.2.2 x y u u' hu hu').trans ?_
        have h1 : υ t ω ^ 2 ≤ υstar ω ^ 2 := pow_le_pow_left₀ hυ0.le hυle 2
        have h2 : CT * (M : ℝ)⁻¹ * υ t ω ^ 2 * h t ^ 2 ≤ CT * (M : ℝ)⁻¹ * υstar ω ^ 2 * (4 * h₀ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCT.le (inv_nonneg.2 (Nat.cast_nonneg _)))) hh4
            (sq_nonneg _) (mul_nonneg (mul_nonneg hCT.le (inv_nonneg.2 (Nat.cast_nonneg _))) (sq_nonneg _))
        refine h2.trans (le_of_eq ?_)
        ring
      · refine ((hG.2.1 Finset.univ).2 x y).trans ?_
        have h2 : CD * R ^ 200 * υ t ω * h t ^ 2 ≤ CD * R ^ 200 * υstar ω * (4 * h₀ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hυle (mul_nonneg hCD.le (pow_nonneg hR0 _))) hh4 (sq_nonneg _)
            (mul_nonneg (mul_nonneg hCD.le (pow_nonneg hR0 _)) hυstar0)
        refine h2.trans (le_of_eq ?_)
        ring
    -- the noise and the residual drift of the pair
    have hbrs : ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), M4.IsStabilityBranch (H' t ω) S t ζ (gf ζ t ω) :=
      fun ζ hζ => (param ζ hζ).1.2
    have hN : ∀ D : Finset (CubeDirection Λ M), ∀ f : Λ → ℂ,
        ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S t (G₁ t ω) (G₂ t ω) ι *ᵥ f) +
          M3.euclidNormSq ((pairNoise S t (G₁ t ω) (G₂ t ω) ι)ᵀ *ᵥ f)) ≤
          CN * R ^ 12 * υ t ω * h t ^ 6 * M3.euclidNormSq f := by
      intro D f
      refine (hNoise (H' t ω) hH t ht0 ht1 E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup (fun z => gf z t ω) (υ t ω) hυ0 hυ1
        hbrs (fun ζ hζ => ?_) D).1 f
      obtain ⟨-, ⟨hfour, hdb⟩, hP⟩ := param ζ hζ
      have hG := hP (Gf ζ t ω) (Set.mem_insert _ _)
      exact ⟨hdb.2.2.1, hdb.2.2.2.1, hdb.2.2.2.2.1, hG.1.1, hG.1.2, hfour⟩
    have hres : ∀ 𝒮 : Finset (Root Λ),
        ‖M3.residualDrift S t (G₁ t ω) (G₂ t ω) 𝒮‖ ≤ CR * R ^ 1000 * υ t ω * h t ^ 4 := by
      intro 𝒮
      rcases isEmpty_or_nonempty Λ with hΛ0 | ⟨⟨x⟩⟩
      · have e : M3.residualDrift S t (G₁ t ω) (G₂ t ω) 𝒮 = 0 := Matrix.ext fun i => isEmptyElim i
        rw [e, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCR.le (pow_nonneg hR0 _)) hυ0.le) (pow_nonneg hh0.le _)
      have h1 := (hRes (H' t ω) hH t ht0 ht1 E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup (fun z => gf z t ω) (υ t ω) hυ0 hυ1
        hbrs (fun ζ hζ => (param ζ hζ).2.1)).2.1 𝒮 x x
      refine le_trans ?_ h1
      rw [add_assoc]
      exact le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    -- the distances
    have hK : ‖walkKernel S t m₁ m₂‖ ≤ (1 - t + η)⁻¹ :=
      norm_walkKernel_le hSn ht0 hpos hη (by rw [hm₁n]; exact ha₁.2.1) (by rw [hm₂n]; exact ha₂.2.1) hm₁0 hm₂0
    have hg₁ : siteTraces (G₁ t ω) = g₁ t ω := siteTraces_pair hS₁.2 up₁
    have hg₂ : siteTraces (G₂ t ω) = g₂ t ω := siteTraces_pair hS₂.2 up₂
    have hdist : up₁ ≠ up₂ →
        ‖Matrix.diagonal (fun x => traceGap (siteTraces (G₁ t ω)) (siteTraces (G₂ t ω)) x - vStarPair m₁ m₂) *
          cplx Q₀‖ ≤ ε₂ ∧ (1 - t + ‖specGap z₁ z₂‖) * ‖X t ω - walkKernel S t m₁ m₂‖ ≤ ε₂ := by
      intro hne
      have h1 := hopp hne
      unfold distFromWalk distOpp at h1
      have h2 := (le_add_right le_rfl).trans h1
      have h3 := (le_add_right le_rfl).trans h2
      have h4 := (le_add_left le_rfl).trans h2
      rw [ENNReal.ofReal_le_ofReal_iff hε.le] at h3 h4
      rw [hg₁, hg₂, ← e𝒬]
      refine ⟨?_, ?_⟩
      · rwa [matOpNorm, ← Matrix.cstar_norm_def] at h3
      · rwa [matOpNorm, ← Matrix.cstar_norm_def] at h4
    have hX : ‖X t ω - walkKernel S t m₁ m₂‖ ≤ ε₂ * (1 - t + η)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      by_cases heq : up₁ = up₂
      · have h1 := hsame heq
        unfold distSame at h1
        rwa [matOpNorm, ← Matrix.cstar_norm_def] at h1
      · obtain ⟨e1, e2⟩ := hopposite heq
        have hΔ : η ≤ ‖specGap z₁ z₂‖ := by
          have h1 := (opposite_facts (E₁ := E₁) (E₂ := E₂) hη ha₁.2.2 ha₂.2.2 ha₁.1 ha₂.1).2.1
          have ez₁ : z₁ = ζ₁ := by simp only [z₁, e1, ite_true]
          have ez₂ : z₂ = starRingEnd ℂ ζ₂ := by simp only [z₂, e2, Bool.false_eq_true, ite_false]
          rw [ez₁, ez₂]
          exact h1
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hdist heq).2
        linarith
    intro 𝒮
    have hb := scaled_bounds (ε := ε₂) (c := c₀) (R := R) (υ := υ t ω) (υs := υstar ω) (h := h t) (h₀ := h₀)
      (CN := CN) (CR := CR) (CT := CT) (CD := CD) (η := η) (t := t) (s' := s') (G₁ := G₁ t ω) (G₂ := G₂ t ω)
      (K := walkKernel S t m₁ m₂) hS0 hsymm hSn hQ0 hQrow hQn hQt ht0 htsR hs1 hη hpos hδH hh2 hh0 h₀0 hh2' hR hυ0
      hυle (hυs ω).2 hCN hCR hCT hCD hε256 hε.le hc₀ hεc hK hX hN hres
      (hG₁.2.2.1) (hG₂.2.2.1) (fun 𝒮 => (hG₁.2.1 𝒮).1) (fun 𝒮 => (hG₂.2.1 𝒮).1) 𝒮
    obtain ⟨hunit, hY, hC⟩ := hb
    refine ⟨hunit, hY, fun hne => ?_⟩
    obtain ⟨e1, e2⟩ := hopposite hne
    have ez₁ : z₁ = ζ₁ := by simp only [z₁, e1, ite_true]
    have ez₂ : z₂ = starRingEnd ℂ ζ₂ := by simp only [z₂, e2, Bool.false_eq_true, ite_false]
    have em₁ : m₁ = mζ ζ₁ := by simp only [m₁, e1, ite_true]
    have em₂ : m₂ = starRingEnd ℂ (mζ ζ₂) := by simp only [m₂, e2, Bool.false_eq_true, ite_false]
    have hof := opposite_facts (E₁ := E₁) (E₂ := E₂) hη ha₁.2.2 ha₂.2.2 ha₁.1 ha₂.1
    have hΔv : 0 ≤ (specGap z₁ z₂).re ∧ c₀ ≤ (vStarPair m₁ m₂).re ∧ ‖vStarPair m₁ m₂‖ ≤ 1 := by
      rw [ez₁, ez₂, em₁, em₂]
      exact ⟨hof.1, hof.2.2.1, hof.2.2.2⟩
    obtain ⟨hcirc, hreal⟩ := hC _ _ hΔv.1 hΔv.2.1 hΔv.2.2 (hdist hne).1
    rw [e𝒬]
    refine ⟨hcirc, fun hrp => ?_⟩
    obtain ⟨hη0, hEE, -, -⟩ := hrp
    have hs'1 : (s' : ℝ) < 1 := hs0 hη0
    have eζ : ζ₂ = ζ₁ := by simp only [ζ₁, ζ₂, hEE]
    have eζc : starRingEnd ℂ ζ₁ = ζ₁ := by
      refine Complex.conj_eq_iff_im.2 ?_
      exact hη0
    have eΔ : specGap z₁ z₂ = 0 := by
      rw [ez₁, ez₂, eζ, eζc]
      unfold specGap
      rw [sub_self, zero_div]
    have ea : mζ ζ₁ = mscBoundary E₁ := by
      change (if 0 < η then scStieltjes ζ₁ else mscBoundary ζ₁.re) = _
      rw [ite_eq_right (by rw [hη0]; exact lt_irrefl 0)]
    have em₁' : m₁ = mscBoundary E₁ := em₁.trans ea
    have em₂' : m₂ = starRingEnd ℂ (mscBoundary E₁) := by rw [em₂, eζ, ea]
    have ev : vStarPair m₁ m₂ = vR := by
      rw [em₁', em₂']
    have eK : walkKernel S t m₁ m₂ = walkKernel S t 1 1 := by
      rw [em₁', em₂']
      exact walkKernel_conj_pair (norm_mscBoundary ((hAE E₁ hE₁).trans_lt hA2))
    have hK1 : ‖walkKernel S t 1 1‖ ≤ (1 - (t : ℝ))⁻¹ := by
      rw [← eK]
      refine hK.trans (le_of_eq ?_)
      rw [hη0, add_zero]
    have h1 := hreal hη0 hs'1 (by rw [eK, sub_self, norm_zero]) hK1
    rwa [eΔ, ev] at h1
  -- the paths
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => G₁ t ω) (Set.Icc sIn (σ' ω)) ∧
      ContinuousOn (fun t => G₂ t ω) (Set.Icc sIn (σ' ω)) := by
    have hWcont : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => Wc ι t ω :=
      ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
    filter_upwards [hWcont] with ω hω
    have hH : ContinuousOn (fun t => H' t ω) (Set.Icc sIn (σ' ω)) := by
      have h1 : Continuous fun t => H' sIn ω +
          ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι :=
        continuous_const.add (continuous_finsetSum _ fun ι _ =>
          (Complex.continuous_ofReal.comp ((hω ι).sub continuous_const)).smul continuous_const)
      exact h1.continuousOn.congr fun t ht => hHrep t ω ht.1
    have hG : ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), ContinuousOn (fun t => Gf ζ t ω) (Set.Icc sIn (σ' ω)) := by
      intro ζ hζ
      exact continuousOn_shiftedResolvent S ζ hH ((hgf ζ hζ).2 ω) NNReal.continuous_coe.continuousOn
        fun t ht => ((point t ω ht).1 ζ hζ).2.1.1
    have hpick : ∀ (up : Bool) (F : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        ContinuousOn F (Set.Icc sIn (σ' ω)) →
          ContinuousOn (fun t => if up then F t else (F t)ᴴ) (Set.Icc sIn (σ' ω)) := by
      intro up F hF
      cases up
      · exact continuousOn_conjTranspose hF
      · exact hF
    exact ⟨hpick up₁ _ (hG ζ₁ hζ₁), hpick up₂ _ (hG ζ₂ hζ₂)⟩
  have hWc : IsBrownianFamily P ℱ Wc := Lib.ItoTools.brownian_subfamily hW Lib.toLattice_injective
  have hdrift : ∀ 𝒮 : Finset (Root Λ), ∀ᵐ ω ∂P,
      ContinuousOn (fun t : ℝ≥0 => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) •
          ∑ r ∈ 𝒮, M7.contRootDrift (M := M) S t s' (G₁ t ω) (G₂ t ω) r) (Set.Icc sIn (σ' ω)) ∧
        ContinuousOn (fun t : ℝ≥0 => ∑ r ∈ 𝒮, M7.centredCircRootDrift (M := M) S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂)
          t s' (G₁ t ω) (G₂ t ω) r) (Set.Icc sIn (σ' ω)) ∧
        (realPair → up₁ ≠ up₂ → ContinuousOn (fun t : ℝ≥0 => ∑ r ∈ 𝒮,
          M7.comparisonRootDrift (M := M) S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) r) (Set.Icc sIn (σ' ω))) := by
    intro 𝒮
    filter_upwards [hpath] with ω hω
    have h1 := drift_continuity S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) s' h₀ 𝒮 hω.1 hω.2
      (fun t ht => (point t ω ht).2.1) (fun t ht => (point t ω ht).2.2.1)
      (fun t ht => ((point t ω ht).2.2.2 𝒮).1.1) (fun t ht => ((point t ω ht).2.2.2 𝒮).1.2)
    have h2 := drift_continuity S 𝒬 0 vR s' h₀ 𝒮 hω.1 hω.2
      (fun t ht => (point t ω ht).2.1) (fun t ht => (point t ω ht).2.2.1)
      (fun t ht => ((point t ω ht).2.2.2 𝒮).1.1) (fun t ht => ((point t ω ht).2.2.2 𝒮).1.2)
    exact ⟨h1.1, h1.2.1, fun hrp hne => h2.2.2 fun t ht => ((((point t ω ht).2.2.2 𝒮).2.2 hne).2 hrp).1⟩
  -- the maximal inequality
  have hcard : Fintype.card Λ = n ^ 3 := card_of_isCubeOfSide hΛ
  set v : Ω → ℝ := fun ω => K * R ^ 2000 * υstar ω with hv
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hvm : Measurable[ℱ sIn] v := hυm.const_mul (K * R ^ 2000)
  have hv0 : ∀ ω, 0 < v ω := fun ω =>
    mul_pos (mul_pos hK (pow_pos (lt_of_lt_of_le one_pos hR) _)) (hυs ω).1
  have hbnd : ∀ ω, 2 * √(w * v ω) + 2 * v ω ≤ bnd ω := fun ω => size_bnd hC1 hR hK (hυs ω).1.le
  have group : ∀ 𝒮 : Finset (Root Λ), ∀ N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      ∀ D I : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ' N D I →
      (∀ t ω, live t ω → familyVariance (onRoots 𝒮 fun ι => N ι t ω) ≤ v ω * h₀ ^ 2 ∧ ‖D t ω‖ ≤ v ω * h₀ ^ 2) →
      (∀ᵐ ω ∂P, ContinuousOn (fun t => D t ω) (Set.Icc sIn (σ' ω))) →
      ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
        P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(1 / 2 * w))) * P A := by
    intro 𝒮 N D I hI hb hcont A hA
    have h1 := group_tail hMax hWc hss hσ' hI hvm hv0 (sq_nonneg h₀) hk (fun t ω ht ht' => (hb t ω ⟨ht, ht'⟩).1)
      (fun t ω ht ht' => (hb t ω ⟨ht, ht'⟩).2) hcont (lt_of_lt_of_le one_pos hw) hbnd A hA
    exact h1.trans (mul_le_mul_left (group_prob (le_trans (by norm_num) hC3) hcard) _)
  refine ⟨fun t ω hlive => ⟨((point t ω hlive).2.2.2 ∅).1.1, fun hrp => ?_⟩, fun 𝒮 => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hne : up₁ ≠ up₂ := by
      rw [hrp.2.2.1, hrp.2.2.2]
      decide
    exact ((((point t ω hlive).2.2.2 ∅).2.2 hne).2 hrp).1
  · intro I hI A hA
    exact group 𝒮 _ _ I hI (fun t ω hlive => ⟨((point t ω hlive).2.2.2 𝒮).2.1.1, ((point t ω hlive).2.2.2 𝒮).2.1.2⟩)
      ((hdrift 𝒮).mono fun ω h => h.1) A hA
  · intro hne I hI A hA
    exact group 𝒮 _ _ I hI (fun t ω hlive => (((point t ω hlive).2.2.2 𝒮).2.2 hne).1)
      ((hdrift 𝒮).mono fun ω h => h.2.1) A hA
  · intro hrp I hI A hA
    have hne : up₁ ≠ up₂ := by
      rw [hrp.2.2.1, hrp.2.2.2]
      decide
    exact group 𝒮 _ _ I hI (fun t ω hlive => ((((point t ω hlive).2.2.2 𝒮).2.2 hne).2 hrp).2)
      ((hdrift 𝒮).mono fun ω h => h.2.2 hrp hne) A hA
  · intro ζ hζ x y A hA
    obtain ⟨E, hE, eζ⟩ : ∃ E ∈ Set.Icc a b, ζ = ⟨E, η⟩ := by
      rcases hζ with h1 | h1
      · exact ⟨E₁, hE₁, h1⟩
      · exact ⟨E₂, hE₂, h1⟩
    have hpt : ∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' → _ := fun t ω ht ht' => (point t ω ⟨ht, ht'⟩).1 ζ hζ
    subst eζ
    exact block_change hIto hMax hNets hc0 hc1 ha hab hb hΛ hc hdeg hM hE hη hη1 hW hWc hss hs1 hσ hHm hHh
      hHrep hυm (fun ω => (hυs ω).1) hk hR hCD hCT hC2 hC3
      (fun t ω ht ht' => ⟨(hpt t ω ht ht').1, (hpt t ω ht ht').2.2⟩) hw x y A hA
