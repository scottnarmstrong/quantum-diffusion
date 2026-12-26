module

public import QD.Proofs.FContinuation.BStep1Out
public import QD.Proofs.FContinuation.BStep2LiveProb
public import QD.Proofs.FContinuation.BMeshMove
public import QD.Lib.FContState.BStep2LiveInt

/-!
# Proposition 11.5, Step 2 at one doubling interval and one mesh point

On one doubling interval `[s_a, s_b]` (stop `τ`, input `Ht`, condition `okFC` up to `τ`, the
setting of `step1_groups`), the mesh point `s' ∈ [s_a, s_b]`, the opposite-sign pair `(ζ₁, ζ̄₂)` (`l = true`) and
`Φ ∈ {C°_{τ'}, 𝒞_{τ'} (η = 0)}`: the increments of `Φ(p)` over the blocks of the cube (`step1_groups` with the grouping
`blockOf 0 L`), their zero sums (Lemma 11.3 through `PhiCoefOK`, every path, except at `t = s_b`), their tails on
an event `E` up to `T ≤ τ ∧ s'` (`PhiCoefOK` on `E`), and `relNorm_blocks` give `step2_mesh`.

## Interface (namespace `QD.FContinuation`)

* `localAt_of_okFC` (`BStep2Live.lean`): from Lemma 11.3,
  `∃ ε₂₀ > 0, ∀ ε₂ ∈ (0, ε₂₀], ∀ N, ∃ J₀, ∀ M J ≥ J₀, ∀ n (IsInitialSetup) Λ [Nonempty Λ] (cube) c 𝒢 (diameter) η E₁ E₂ U …
  k sa sb sb' s s' … (hdbl : doublingStart(h(s_J), h(s_fin), h(s)) = doublingStart(h(s_J), h(s_b'), h(s))) H H₀,
  okFC c n J (J^ν₀) ε₂ η U 𝒢 (timeOf J) sb' qStar Cd further s H H₀ → IsRangeOne H → IsRangeOne H₀ →
  LocalAt (walkMatrix c Λ) (cellAverage 𝒢) n M N η (h(s_a)) ⟨E₁, η⟩ ⟨E₂, η⟩ s s' (selR c s ⟨E₁, η⟩ H) (selR c s ⟨E₂, η⟩ H)ᴴ`
  (hypotheses: Lemma 11.3's `cstar`, `a b`, `Cgrid`, `10⁸ < 10⁻⁶ q_*`, `C_d ≥ 100`, `further`, `ν₀`; at `η = 0`:
  `E₁ = E₂ ∧ E₁² < 4 ∧ 3ε₂ < Im m(E₁) ∧ ε₂ + 2(1 - timeOf J) < 1`).
  Every path, `s_a ≤ t < s_b`: `sb' = s_b`, `hdbl` by `doublingStart_eq_of_lt`. On the event of the statement, `t ≤ σ`:
  `sb' = s_fin`, `hdbl = rfl`, `okFC` by `okFC_of_hyp` with `sb := s_fin`.
* `phiCoefOK_circ : LocalAt … → PhiCoefOK … (centredCircMap …) …` and
  `phiCoefOK_comp : LocalAt … → η = 0 → PhiCoefOK … (comparisonMap … (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)))) …`
  (this file): the hypotheses `hLive`, `hEv` of `step2_mesh`.
* `step2_mesh` (this file): after the binders of `step1_groups` (with `l = true`), for `w ≥ 1`, `Φ` as in `step1_groups`
  (`l = true`), `N`, the side `L > 0` of the blocks, radii `R₁ ≤ R₂` (`n'/100 ≤ R₁`, `n''/100 ≤ R₂`), a form `ℰ` with floor `r`
  (`r ≤ L + 2R₁`) and `relNorm ℰ Z ≤ Kg‖Z‖` on zero sums, `hLive` (every `ω`, `s_a ≤ t ≤ τ ∧ s'`, `t ≠ s_b`), an event `E` and
  `T ≤ τ ∧ s'` with `hEv` (on `E`, `s_a ≤ t ≤ T`), thresholds `u_i, v_i > 0` with the block-local variances
  `4L³ · 2M² · ((L + 2R₂)⁶ ε₁²) (s_b - s_a) ≤ v₁` and `4L³ · 2M² · (|Λ|² ε₂²) (s_b - s_a) ≤ v₂` (`ε₁ = h_a^{-10⁵}`,
  `ε₂ = (n + M)^{-N}`), and `A ∈ ℱ_{s_a}`:
  `P(A ∩ E ∩ {∃ s_a ≤ s₁ ≤ s₂ ≤ T, ofReal (step2Bound C₂ r L R₁ R₂ Kg |Λ| b δ₁ δ₂) < relNorm ℰ (Φ(p_{s₂}) - Φ(p_{s₁}))})
    ≤ |Λ| (ofReal pr + ofReal (2|Λ| e^{-u₁²/(2v₁)}) + ofReal (2|Λ| e^{-u₂²/(2v₂)})) P(A)`,
  `δ_i = 2(u_i + 4L³ ε_i (s_b - s_a))`, `b`, `pr` those of `step1_groups`, `p_t = contPoint S t s' (selR c t ζ₁ (Ht t ω))
  (selR c t ζ₂ (Ht t ω))ᴴ`. With `Φ = centredCircMap` and `ℰ = energyForm S (1 - s') ‖Δ‖` the difference is
  `circDiff S 𝒬 (1 - s') Δ v_* v₂ 𝒴₂ v₁ 𝒴₁` of `distOppCirc` (`centredCircMap_sub`), the third term of `hopp` of
  `bErr_of_mesh`; with `Φ = comparisonMap` and `ℰ = energyForm S (1 - s') 0` it is the first term of `realDataDiff` in `hreal`
  (`comparisonMap_sub`). `step2Bound` is in `BStep2LiveBlk.lean`. The floor: `isEnergyFloor_energyForm` (`r = h_a`); `Kg = 2K`:
  `relNorm_energyForm_le` with `cube_gap`. The other terms of `hopp`/`hsame`/`hreal` (`‖diag(v₂ - v₁)𝒬‖`, the weighted
  `‖𝒴₂ - 𝒴₁‖` from `linMap`, `T`, `𝓕`) come from `step1_groups` (`K = Unit`) and clause (a).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Zero sums and localization of the noise coefficients and root drifts of `Φ(p)` at the time `t`, horizon `s'`. -/
def PhiCoefOK (n M N : ℕ) (h₀ : ℝ) (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) (S : Matrix Λ Λ ℝ) (t s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  CoefOK n M N h₀ (fun ι => Matrix.of (M7.itoNoise Φ (M7.contPoint S t s' G₁ G₂) (M7.contPointNoise S t s' G₁ G₂ ι)))
    (fun r => Matrix.of (M7.itoRootDrift Φ (M7.contPoint S t s' G₁ G₂) (M7.contPointRootDrift S t s' G₁ G₂ r)
      (M7.directionSet r) (fun ι => M7.contPointNoise S t s' G₁ G₂ ι)))

lemma phiCoefOK_circ {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {n N : ℕ} {η h₀ : ℝ} {ζ₁ ζ₂ : ℂ} {t s' : ℝ}
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : LocalAt S 𝒬 n M N η h₀ ζ₁ ζ₂ t s' G₁ G₂) :
    PhiCoefOK n M N h₀ (M7.centredCircMap S 𝒬 (1 - s') (specGap ζ₁ (conj ζ₂)) (vStarPair (mscF ζ₁) (conj (mscF ζ₂))))
      S t s' G₁ G₂ :=
  h.1

lemma phiCoefOK_comp {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {n N : ℕ} {η h₀ : ℝ} {ζ₁ ζ₂ : ℂ} {t s' : ℝ}
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : LocalAt S 𝒬 n M N η h₀ ζ₁ ζ₂ t s' G₁ G₂) (h0 : η = 0) :
    PhiCoefOK n M N h₀ (M7.comparisonMap S 𝒬 (1 - s') 0 (vStarPair (mscBoundary ζ₁.re) (conj (mscBoundary ζ₁.re))))
      S t s' G₁ G₂ :=
  h.2 h0

lemma farSmall_near {n N : ℕ} {h₀ : ℝ} {R : ℕ} (hR : M7.radiusNear h₀ / 100 ≤ R) {r : Root Λ} {K : Matrix Λ Λ ℂ}
    (h : LocalEntries n M N h₀ r K) : FarSmall R (h₀ ^ (-(10 : ℝ) ^ (5 : ℕ))) r K := fun x y hxy =>
  (h x y).1 (hxy.imp (fun h' => hR.trans_lt (by exact_mod_cast h')) fun h' => hR.trans_lt (by exact_mod_cast h'))

lemma farSmall_far {n N : ℕ} {h₀ : ℝ} {R : ℕ} (hR : M7.radiusFar h₀ / 100 ≤ R) {r : Root Λ} {K : Matrix Λ Λ ℂ}
    (h : LocalEntries n M N h₀ r K) : FarSmall R (((n : ℝ) + M) ^ (-(N : ℝ))) r K := fun x y hxy =>
  (h x y).2 (hxy.imp (fun h' => hR.trans_lt (by exact_mod_cast h')) fun h' => hR.trans_lt (by exact_mod_cast h'))

/-- **Step 2 at one doubling interval and one mesh point.** -/
theorem step2_mesh (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hrc : QD.BrownianRightCont.Stmt) (hlocz : QD.M2Localization.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (qStar : ℕ) (hq : 1 ≤ qStar) (Cd : ℝ) (hCd : 1 ≤ Cd) (further : List (ℕ × ℝ))
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ C c' L₀ ε₂₀ C₂ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < ε₂₀ ∧ 0 < C₂ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ J ^ ν₀ →
    ∀ E₁ E₂ η : ℝ, E₁ ∈ Icc a b → E₂ ∈ Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ δ : ℝ, 0 < δ → 2 * ε₂ < δ → 1 / 2 + δ ≤ ‖(mscBoundary E₁ * mscBoundary E₁)⁻¹ - 1 / 2‖ →
      1 / 2 + δ ≤ ‖(mscBoundary E₂ * mscBoundary E₂)⁻¹ - 1 / 2‖ →
    ∀ (U : List ℂ) (𝒢 : Finpartition Λ), (⟨E₁, η⟩ : ℂ) ∈ U → (⟨E₂, η⟩ : ℂ) ∈ U →
    ∀ sJ sa s' sb : ℝ≥0, 1 / 2 ≤ (sJ : ℝ) → timeOf J ≤ sJ → sJ < sb → sJ ≤ sa → sa ≤ s' → s' ≤ sb → (sb : ℝ) ≤ 1 →
      (η = 0 → (sb : ℝ) < 1) →
      (∀ t : ℝ≥0, sa ≤ t → t ≤ sb →
        heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - (t : ℝ)) η ∧
          heightLength (1 - (t : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η) →
      0 < heightLength (1 - timeOf J) η → heightLength (1 - timeOf J) η ≤ heightLength (1 - (sa : ℝ)) η →
      J / 2 ≤ heightLength (1 - (sa : ℝ)) η →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ τ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, sa ≤ τ ω) →
    ∀ (Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ t, sa ≤ t → Measurable[ℱ t] (Ht t)) → (∀ ω, Continuous fun t => Ht t ω) →
      (∀ t ω, Ht t ω = Ht sa ω +
        ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) →
      (∀ ω t, sa ≤ t → t ≤ τ ω →
        okFC c n J (J ^ ν₀) ε₂ η U 𝒢 sJ sb qStar Cd further t (Ht t ω) (Ht₀ ω) ∧ IsRangeOne (Ht t ω)) →
    ∀ w : ℝ, 1 ≤ w →
    let S := walkMatrix c Λ
    let ζ₁ : ℂ := ⟨E₁, η⟩
    let ζ₂ : ℂ := ⟨E₂, η⟩
    let ha0 : ℝ := heightLength (1 - (sa : ℝ)) η
    let G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => selR c t ζ₁ (Ht t ω)
    let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => (selR c t ζ₂ (Ht t ω))ᴴ
    let bnd : ℝ := M3.incrementBound C (J ^ ν₀) w
      ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)))
    let pr : ℝ := C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))
    ∀ Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ,
      (Φ = M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ₁ (conj ζ₂)) (vStarPair (mscF ζ₁) (conj (mscF ζ₂))) ∨
        (η = 0 ∧ E₁ = E₂ ∧
          Φ = M7.comparisonMap S (cellAverage 𝒢) (1 - s') 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))))) →
    ∀ (N L R₁ R₂ : ℕ), 0 < L → R₁ ≤ R₂ → M7.radiusNear ha0 / 100 ≤ R₁ →
      M7.radiusFar ha0 / 100 ≤ R₂ →
    ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor S ℰ r (1 / 2) → r ≤ (L : ℝ) + 2 * R₁ →
    ∀ Kg : ℝ, 0 ≤ Kg → (∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z → relNorm ℰ Z ≤ ENNReal.ofReal (Kg * ‖Z‖)) →
    (∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → t ≠ sb → PhiCoefOK n M N ha0 Φ S t s' (G₁ t ω) (G₂ t ω)) →
    ∀ (E : Set Ω) (T : Ω → ℝ≥0), (∀ ω, T ω ≤ min (τ ω) s') →
      (∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ T ω → PhiCoefOK n M N ha0 Φ S t s' (G₁ t ω) (G₂ t ω)) →
    ∀ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ → 0 < u₂ → 0 < v₁ → 0 < v₂ →
      4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * (ha0 ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2) *
        ((sb : ℝ) - sa) ≤ v₁ →
      4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * ((Fintype.card Λ : ℝ) ^ 2 * (((n : ℝ) + M) ^ (-(N : ℝ))) ^ 2) *
        ((sb : ℝ) - sa) ≤ v₂ →
    ∀ A : Set Ω, MeasurableSet[ℱ sa] A →
      P (A ∩ E ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ T ω ∧
        ENNReal.ofReal (step2Bound C₂ r L R₁ R₂ Kg (Fintype.card Λ) bnd
          (2 * (u₁ + 4 * (L : ℝ) ^ 3 * ha0 ^ (-(10 : ℝ) ^ (5 : ℕ)) * ((sb : ℝ) - sa)))
          (2 * (u₂ + 4 * (L : ℝ) ^ 3 * ((n : ℝ) + M) ^ (-(N : ℝ)) * ((sb : ℝ) - sa)))) <
        relNorm ℰ (Matrix.of (Φ (M7.contPoint S s₂ s' (G₁ s₂ ω) (G₂ s₂ ω))) -
          Matrix.of (Φ (M7.contPoint S s₁ s' (G₁ s₁ ω) (G₂ s₁ ω))))}) ≤
        (Fintype.card Λ : ℝ≥0∞) * (ENNReal.ofReal pr +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂)))) * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hε₂₀, hP⟩ :=
    step1_groups hInc hob hstab hIF hito hcont hIE hc0 hc1 ha hab hb qStar hq Cd hCd further hfur
  obtain ⟨C₂, hC₂, hB⟩ := step2_prob hIE hmax hex haug hrc hlocz hc0 hc1
  refine ⟨C, c', max L₀ 2, ε₂₀, C₂, hC, hc', hε₂₀, hC₂, fun ν₀ hν0 hν1 J hJ ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM
    hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ hlam₁ hlam₂ U 𝒢 hU₁ hU₂ sJ sa s' sb hsJ2 hJs hJb hJa hs' hs'b hb1 hb1η hhh
    hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa Ht Ht₀ hHm hHc hform hok w hw => ?_⟩
  intro S ζ₁ ζ₂ ha0 G₁ G₂ bnd pr Φ hΦ N L R₁ R₂ hL hR hR₁ hR₂ ℰ r hr hfl hrL Kg hKg0 hKg hLive E T hT hEv
    u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hvv₁ hvv₂ A hA
  obtain ⟨hcl2, hB1⟩ := hP ν₀ hν0 hν1 J ((le_max_left _ _).trans hJ) ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ
    hlam₁ hlam₂ U 𝒢 hU₁ hU₂ sJ sa s' sb hsJ2 hJs hJb hJa hs' hs'b hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa
    Ht Ht₀ hHm hHc hform hok true w hw (Blocks Λ 0 L) (blockOf 0 L)
  have hΦ' : Φ = linMap Λ (ha0 ^ 2)⁻¹ ∨
      (true = true ∧ Φ = M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ₁ (conj ζ₂))
        (vStarPair (mscF ζ₁) (conj (mscF ζ₂)))) ∨
      (η = 0 ∧ E₁ = E₂ ∧ true = true ∧
        Φ = M7.comparisonMap S (cellAverage 𝒢) (1 - s') 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)))) := by
    rcases hΦ with h | ⟨h0, hE, h⟩
    exacts [Or.inr (Or.inl ⟨rfl, h⟩), Or.inr (Or.inr ⟨h0, hE, rfl, h⟩)]
  obtain ⟨I, hI, hbig, hsum⟩ := hB1 Φ hΦ'
  have hHerm : ∀ t ω, (Ht t ω).IsHermitian := fun t ω =>
    isHermitian_of_formula (hok ω sa le_rfl (hτa ω)).1.1 (hform t ω)
  have hE₁4 : E₁ ^ 2 ≤ 4 := (sq_le_sq' (ha.le.trans hE₁.1) (hE₁.2.trans hb.le)).trans_eq (by norm_num)
  have hE₂4 : E₂ ^ 2 ≤ 4 := (sq_le_sq' (ha.le.trans hE₂.1) (hE₂.2.trans hb.le)).trans_eq (by norm_num)
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (two_pos.trans_le ((le_max_right L₀ 2).trans hJ)) _
  have hSH := stateHyp_of hstab hc0 hc1 hbox hc hdeg hM hR0 hη0 hE₁4 hE₂4 hδ hlam₁ hlam₂ hεδ hU₁ hU₂ (W := W) hs' hs'b
    hb1 hb1η hτ hτa hHm hHc hform hok true fun ω t h1 h2 => by
      have htb : t ≤ sb := (h2.trans (min_le_right _ _)).trans hs'b
      rw [← (sideRes_clampSel (c := c) (z := ⟨E₁, η⟩) (hHerm t ω) h1 htb true).1,
        ← (sideRes_clampSel (c := c) (z := ⟨E₂, η⟩) (hHerm t ω) h1 htb true).2]
      exact (hcl2 ω t h1 h2).1
  have hσb : ∀ ω, min (τ ω) s' ≤ sb := fun ω => (min_le_right _ _).trans hs'b
  have hab' : sa ≤ sb := hs'.trans hs'b
  have hcl : ∀ ω t, sa ≤ t → t ≤ sb →
      shiftedResolvent (Ht t ω) S t ζ₁ (clampSel c sa sb ζ₁ Ht t ω) = G₁ t ω ∧
        sideRes (Ht t ω) S t true ζ₂ (clampSel c sa sb ζ₂ Ht t ω) = G₂ t ω := fun ω t h1 h2 =>
    ⟨(sideRes_clampSel (c := c) (z := ζ₁) (hHerm t ω) h1 h2 true).1,
      (sideRes_clampSel (c := c) (z := ζ₂) (hHerm t ω) h1 h2 true).2⟩
  have hΦa : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → ContDiffAt ℝ 2 Φ (M7.contPoint S t s'
      (shiftedResolvent (Ht t ω) S t ζ₁ (clampSel c sa sb ζ₁ Ht t ω))
      (sideRes (Ht t ω) S t true ζ₂ (clampSel c sa sb ζ₂ Ht t ω))) := by
    rcases hΦ with rfl | ⟨h0, hE, rfl⟩
    · exact fun _ _ _ _ => (QD.Lib.TransformLine.contDiff_centredCircMap S _ _ _ _).contDiffAt
    · exact fun ω t h1 h2 => QD.Lib.TransformLine.contDiffAt_comparisonMap S _ _ _ _ (m := 2)
        ((hcl2 ω t h1 h2).2 h0 hE rfl)
  have ha0pos : 0 < ha0 := hhJ0.trans_le hhJa
  have hbnd : 0 ≤ bnd := by
    have h1 : 0 ≤ ha0 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha0pos.le _
    have h2 : 0 ≤ (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) h1
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg hR0.le _)) (add_nonneg (Real.sqrt_nonneg _) h2)
  refine hB n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg0 hKg 0 L R₁ R₂ hL hR hrL M Ω mΩ P ℱ W hW sa sb
    (fun ω => min (τ ω) s') T hab' hσb hT _ _ (fun t ω => Matrix.of (Φ (M7.contPoint S t s' (G₁ t ω) (G₂ t ω)))) I hI
    ?_ sb ?_ (ae_of_all _ fun ω t ht r x y => hSH.rootDrift_intervalIntegrable hη0 hη0 Φ hΦa ω t ht r x y) bnd pr hbnd
    hbig E _ _ u₁ u₂ v₁ v₂ (Real.rpow_nonneg ha0pos.le _) (Real.rpow_nonneg (by positivity) _) hu₁ hu₂ hv₁ hv₂ hvv₁
    hvv₂ ?_ A hA
  · filter_upwards [hsum] with ω h t h1 h2
    have hc := hcl ω t h1 (h2.trans (hσb ω))
    have hc₀ := hcl ω sa le_rfl hab'
    rw [h t h1 h2, hc.1, hc.2, hc₀.1, hc₀.2]
  · intro ω t h1 h2 h3
    have hc := hcl ω t h1 (h2.trans (hσb ω))
    have := hLive ω t h1 h2 h3
    rw [← hc.1, ← hc.2] at this
    exact ⟨fun ι => (this.1 ι).1, fun r => (this.2 r).1⟩
  · intro ω hω t h1 h2
    have hc := hcl ω t h1 ((h2.trans (hT ω)).trans (hσb ω))
    have := hEv ω hω t h1 h2
    rw [← hc.1, ← hc.2] at this
    exact ⟨fun ι => ⟨farSmall_near hR₁ (this.1 ι).2, farSmall_far hR₂ (this.1 ι).2⟩,
      fun r => ⟨farSmall_near hR₁ (this.2 r).2, farSmall_far hR₂ (this.2 r).2⟩⟩

end QD.FContinuation
