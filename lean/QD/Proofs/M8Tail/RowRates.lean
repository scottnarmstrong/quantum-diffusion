module

public import QD.Proofs.M8Tail.RowGood
public import QD.Proofs.M8Tail.RowDual
public import QD.Proofs.M8Tail.RowLarge

/-!
# The rates on the live sets of the stretches, and the size of the dual vector (proof of Lemma 13.9), plan item (P4)

`rates_on`: `live_rates` on `liveSet … t₀ t₁` with `[t₀, t₁] ⊆ [s₀, s']`, for states whose reference is a fixed Hermitian
`H_r` with upper solution `g_r` at `s₀`: the noise and residual rates with `h(t) ≤ h(s')` (`height_mono`), and the Ward rate
with weight `Im g_r`. `gd_bound`: almost surely the dual vector `f + (s' - r)·gd` of `all_stretches` (`gd = firstDir …`) has
`‖·‖_∞ ≤ 1 + R⁴(1 - s₁)/(1 - s')` on `[s₁, s']` (`dual_facts` on `A₀`, `gd = 0` off it): the `hgd` of `row_event`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

/-- **The rates on the live sets.** -/
theorem rates_on (hNoise : QD.M3Noise.Stmt) (hRes : QD.M3Residual.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
      ∀ s₀ s' B t₀ t₁ : ℝ, 0 ≤ s₀ → s₀ ≤ t₀ → t₁ ≤ s' → s' < 1 →
        L ^ (-0.01 : ℝ) ≤ (M8.radius L ^ 2)⁻¹ / 6 → Real.log ((n : ℝ) + M) ≤ M8.radius L →
        (∀ r, s₀ ≤ r → r ≤ s' → L / 2 ≤ heightLength (1 - r) z.im) →
      ∀ Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Hr.IsHermitian → ∀ gr : Λ → ℂ,
        IsUpperSolution Hr (walkMatrix cd Λ) s₀ z gr → ∀ op : Bool,
      ∀ p ∈ liveSet (walkMatrix cd Λ) z (scStieltjes z) s₀ (M8.radius L) ε₂ (L ^ (-(4 / 100 : ℝ)))
          (L ^ (-0.01 : ℝ)) B t₀ t₁,
        p.2.1.IsHermitian → p.2.2 = Hr → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
          G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
          G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
        (∀ (v : Λ → ℂ) (Ku : ℝ), 0 < Ku → (∀ x, ‖v x‖ ≤ Ku) → ∀ x : Λ,
          ∑ ι, ‖(opM op (pairNoise (walkMatrix cd Λ) p.1 G₁ G₂ ι) *ᵥ v) x‖ ^ 2 ≤
              C * M8.radius L ^ 12 * L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') z.im ^ 6 * Ku ^ 2 ∧
            ‖(opM op (M3.residualDrift (walkMatrix cd Λ) p.1 G₁ G₂ Finset.univ) *ᵥ v) x‖ ≤
              C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s') z.im ^ 4 * Ku) ∧
        ∀ y, ∑ x, ‖(opM op (twoRes G₁ G₂) * cplx (walkMatrix cd Λ)) y x‖ * (gr x).im ≤
          2 / (1 - p.1) * (gr y).im := by
  obtain ⟨C, L₀, ε₂₀, hC, hL₀, hε, hlr⟩ := live_rates hNoise hRes hc0 hc1 ha hab hb
  refine ⟨C, L₀, ε₂₀, hC, hL₀, hε, ?_⟩
  intro L hL ε₂ hε2 hε2' n Λ hΛ cd hcl hcd M hM z hz hz0 hz1 s₀ s' B t₀ t₁ hs₀ ht₀ ht₁ hs' hb' hlog hhalf Hr hHr
    gr hgr op p hp hH hpr G₁ G₂ hcl'
  have hL0 : 0 < L := by linarith
  have hυ : 0 < L ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hυ1 : L ^ (-(4 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have ht := time_of_live hp
  have hp0 : s₀ ≤ p.1 := ht₀.trans ht.1
  have hp1 : p.1 ≤ s' := ht.2.trans ht₁
  subst hpr
  have hs₀1 : s₀ ≤ 1 := by linarith
  have h := hlr L hL ε₂ hε2 hε2' n Λ hΛ cd hcl hcd M hM z hz hz0 hz1 _ hυ hυ1 s₀ _ B t₀ t₁ p hp hH hHr
    (hs₀.trans hp0) (by linarith) hs₀ hs₀1 hb' hlog (hhalf _ hp0 hp1) G₁ G₂ hcl' gr hgr op
  have hmono : heightLength (1 - p.1) z.im ≤ heightLength (1 - s') z.im := height_mono (by linarith) hp1
  have hh0 : 0 ≤ heightLength (1 - p.1) z.im := Real.rpow_nonneg (by linarith) _
  have hR : 0 < M8.radius L := Real.rpow_pos_of_pos hL0 _
  refine ⟨fun v Ku hKu hv x => ⟨(h.1 v Ku hKu hv x).1.trans ?_, (h.1 v Ku hKu hv x).2.trans ?_⟩, h.2⟩
  · gcongr
  · gcongr

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The size of the dual vector of `all_stretches`.** -/
theorem gd_bound (hM : 0 < M) {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {z : ℂ}
    (hz : 0 < z.im) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c₀ c₁ : ℝ≥0} {Hc₀ Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {F₀ : Set (LiveState Λ M)} {f : Λ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {s' : ℝ} (hss : (c₀ : ℝ) ≤ s') (hs' : s' < 1)
    {tr : Bool} {τf : Ω → ℝ≥0} {G₁f G₂f : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ndf : ℝ≥0 → Ω → Λ → ℂ}
    (hSf : StretchConcl P ℱ W (walkMatrix cd Λ) z c₀ c₁ Hc₀ Hr F₀ f 0 s' tr τf G₁f G₂f Ndf)
    (hHerm : ∀ ω, (Hc₀ ω).IsHermitian)
    (hFup : ∀ p ∈ F₀, ∃ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g) {R : ℝ} (hR : 0 < R)
    (him : ∀ p ∈ F₀, p.2.1.IsHermitian → ∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
      ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, c₀ ≤ r → r ≤ s' → ∀ x, ‖(f + (s' - r) • firstDir (walkMatrix cd Λ) c₀ s' tr G₁f G₂f f
      {ω | stretchState (walkMatrix cd Λ) W c₀ Hc₀ Hr c₀ ω ∈ F₀} ω) x‖ ≤
        1 + R ^ 4 * ((1 - c₀) / (1 - s')) := by
  filter_upwards [hSf.ae] with ω hω r hr1 hr2 x
  have hQ : 0 ≤ R ^ 4 * ((1 - c₀) / (1 - s')) := by
    have : 0 ≤ (1 - (c₀ : ℝ)) / (1 - s') := div_nonneg (by linarith) (by linarith)
    positivity
  by_cases hA : stretchState (walkMatrix cd Λ) W c₀ Hc₀ Hr c₀ ω ∈ F₀
  · rw [firstDir_of_mem (show ω ∈ {ω' | stretchState (walkMatrix cd Λ) W c₀ Hc₀ Hr c₀ ω' ∈ F₀} from hA)]
    obtain ⟨-, hall⟩ := hω hA
    obtain ⟨hF, hcl, -, -⟩ := hall c₀ le_rfl (hSf.2.1 ω).1
    obtain ⟨g, hg⟩ := hFup _ hF
    have hb := him _ hF (isHermitian_stretchState (hHerm ω)) g hg
    rw [stretchState_start] at hcl hg
    rw [clause_twoRes hcl hg]
    exact (dual_facts hM hcf hdeg (hHerm ω) (NNReal.coe_nonneg c₀) hss hs' hz hg hR (fun x => (hb x).1)
      (fun x => (hb x).2) tr).2.2 f hf r hr1 hr2 x
  · rw [firstDir_of_not_mem (show ω ∉ {ω' | stretchState (walkMatrix cd Λ) W c₀ Hc₀ Hr c₀ ω' ∈ F₀} from hA),
      smul_zero, add_zero]
    linarith [hf x]

end QD.M8Tail
