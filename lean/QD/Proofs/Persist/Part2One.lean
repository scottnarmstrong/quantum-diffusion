module

public import QD.Proofs.Persist.BlockGood
public import QD.Proofs.Persist.Integrated
public import QD.Proofs.Persist.OkStart

/-!
# Persistence, part 2 (block): one multi-index

Proposition 8.11 (Steps 2-4 for the block test of one pair `(γ, k)`). `Setup.block_part` is
`Setup.block_good` with the deterministic hypotheses discharged: the positivity and monotonicity of `ξ` from the rate at one path
`ωo` with `ok` at `s_in`; the error `K ∫_{s_in}^t h² ≤ 2 K log n ≤ 2 K R` (`integral_hsq_le_exit`, `okAt_facts`); the variance
`v = K' h² 𝟙_{h ≤ n}` with `∫ v ≤ 2 K' R` (`integral_varCut_le`); and `|T_w| ≤ |T|` in the count.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- The variance bound `∫_{s_in}^w K' h² 𝟙_{h ≤ n} ≤ 2 K' R`. -/
lemma varCut_le_R {η sIn w K' R : ℝ} {n : ℕ} (hw : sIn ≤ w) (hpos : 0 < 1 - w + η) (hn : 1 ≤ n) (hK : 0 ≤ K')
    (hlog : Real.log n ≤ R) (h1 : 1 ≤ heightLength (1 - sIn) η) :
    IntervalIntegrable (fun s => if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0)
        volume sIn w ∧
      ∫ s in sIn..w, (if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0) ≤ 2 * K' * R := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hi, hle⟩ := integral_varCut_le (N := n) hw hpos hn0 hK
  refine ⟨hi, hle.trans ?_⟩
  have hl0 : 0 ≤ Real.log (heightLength (1 - sIn) η) := Real.log_nonneg h1
  have hn' : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have : max 0 (Real.log n - Real.log (heightLength (1 - sIn) η)) ≤ R := max_le (hn'.trans hlog) (by linarith)
  have h2 : 0 ≤ 2 * K' := by linarith
  nlinarith

/-- **The block test of one pair `(γ, k)` persists** on a window `[s_in, w]`. -/
theorem Setup.block_part (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) (hL2 : 2 ≤ L) {w : ℝ≥0} (hw : sIn < w) (hwF : w ≤ sFin)
    (hnets : QD.M2NetsClaim.Stmt) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hN : IsSphereNet M ε N) (k : Fin 3 → ℕ) (γ : ℝ → ℕ → ℝ) (bb : ℝ → ℝ)
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {ξ r Bd Bb : ℝ → ℝ} {K K' V x' : ℝ} (hK0 : 0 ≤ K) (hK'0 : 0 ≤ K')
    (hV0 : 0 < V) (hx0 : 0 < x') (hx : 16 * V ≤ x' ^ 2) (Q : ℝ≥0 → Prop) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let Y : Bool → Λ → Λ → (Fin M → ℂ) → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x y u u' t ω =>
      blockTest (M := M) k x y (oriL adj (G t ω), (u, u')) / (posFactor 1 * ξ t)
    let Ypre : Bool → Λ → Λ → (Fin M → ℂ) → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x y u u' t ω =>
      blockTest (M := M) k x y (oriL adj (Gpre t ω), (u, u')) / (posFactor 1 * ξ t)
    let Tw := T.filter fun u => sIn < u ∧ u ≤ w
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → ξ u = γ u (multiIndexAbs k) * bb u ∧ 0 < bb u) →
    (∃ ωo, ok ωo sIn) →
    (∀ ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable r volume t₁ t₂ ∧ ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁))) →
    (∀ (adj : Bool) (x y : Λ) ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) x y) ≤
        Bd t * ξ t ∧
      ∀ v v' : Fin M → ℂ, M3.IsUnitVec v → M3.IsUnitVec v' →
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t (G t ω) ι)ᴴ
          else resolventNoise S t (G t ω) ι)) x y *ᵥ v')‖ ^ 2 ≤ Bb t * ξ t ^ 2) →
    (∀ u ∈ Icc (sIn : ℝ) w, 0 ≤ r u) → ContinuousOn r (Icc (sIn : ℝ) w) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → Bd u ≤ K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → Bb u ≤ K' * hf u ^ 2) →
    K * (2 * R) ≤ 1 / 16 → 2 * K' * R ≤ V → 2 * x' * (T.card + 1) ≤ 1 / 16 →
    (∀ ω, BlockK (1 / 8) (bb sIn) (γ sIn) k (G sIn ω)) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t → ∀ (adj : Bool) (x y : Λ),
      ∀ u ∈ N, ∀ u' ∈ N, ∀ j : Fin 4, ∑ e ∈ Tw with e ≤ t,
        |Y adj x y u.ofLp (Complex.I ^ (j : ℕ) • u'.ofLp) e ω - Ypre adj x y u.ofLp (Complex.I ^ (j : ℕ) • u'.ofLp) e ω| ≤
          1 / 8) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ¬ BlockK (3 / 4) (bb t) (γ t) k (G t ω)}) ≤
      ((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
        (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A) := by
  intro S z hf G Gpre ok Y Ypre Tw hγb hωo hpos hbnd hr0 hr hBd hBb hKR hVR hxT hstart hjump
  obtain ⟨ωo, hok₁⟩ := hωo
  obtain ⟨hlogR, hLh, -⟩ := okAt_facts hok₁
  have hh1 : 1 ≤ hf sIn := by simp only [hf]; linarith
  have hn : 1 ≤ n := by
    have := (okAt_facts hok₁).2.2
    have h1 : (1 : ℝ) ≤ n := hh1.trans this
    exact_mod_cast h1
  have hlogn : Real.log n ≤ R := by
    refine le_trans (Real.log_le_log (by exact_mod_cast hn) ?_) hlogR
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith
  obtain ⟨hξ0, hrate⟩ := hpos ωo sIn le_rfl hw hok₁
  have hξ0' : ∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u := fun u h1 h2 => hξ0 u h1 h2
  have hξ : ∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u' := by
    intro u u' h1 h2 h3
    have h1' : (sIn : ℝ) ≤ u := h1
    have h2' : (u : ℝ) ≤ u' := h2
    have h3' : (u' : ℝ) ≤ w := h3
    have hi := (hrate u u' h1' h2' h3').2
    have hnn : 0 ≤ ∫ s in (u : ℝ)..u', r s :=
      intervalIntegral.integral_nonneg h2' fun s hs => hr0 s ⟨h1'.trans hs.1, hs.2.trans h3'⟩
    have hl : Real.log (ξ u) ≤ Real.log (ξ u') := by linarith
    exact (Real.log_le_log_iff (hξ0 u h1' (h2'.trans h3')) (hξ0 u' (h1'.trans h2') h3')).1 hl
  have hwpos : 0 < 1 - (w : ℝ) + η := hS.pos_of_le (by exact_mod_cast hwF)
  obtain ⟨hvi, hvV⟩ := varCut_le_R (η := η) (n := n) (show (sIn : ℝ) ≤ w from hw.le) hwpos hn hK'0 hlogn hh1
  have hF : ∀ (adj : Bool) (x y : Λ) ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable r volume t₁ t₂ ∧ ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) x y) ≤
        Bd t * ξ t ∧
      ∀ v v' : Fin M → ℂ, M3.IsUnitVec v → M3.IsUnitVec v' →
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t (G t ω) ι)ᴴ
          else resolventNoise S t (G t ω) ι)) x y *ᵥ v')‖ ^ 2 ≤ Bb t * ξ t ^ 2 :=
    fun adj x y ω t h1 h2 hok => ⟨(hpos ω t h1 h2 hok).1, (hpos ω t h1 h2 hok).2, hbnd adj x y ω t h1 h2 hok⟩
  have hBv : ∀ u, (sIn : ℝ) ≤ u → u ≤ w → hf u ≤ n →
      Bb u ≤ (fun s => if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0) u := by
    intro u h1 h2 h3
    simp only [hf] at h3 ⊢
    simp only [h3, ↓reduceIte]
    exact hBb u h1 h2
  have hv0 : ∀ s ∈ Icc (sIn : ℝ) w,
      0 ≤ (fun s => if heightLength (1 - s) η ≤ n then K' * heightLength (1 - s) η ^ 2 else 0) s := by
    intro s _
    simp only
    split_ifs
    · positivity
    · exact le_rfl
  have hint : ∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t →
      K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x' * (Tw.card + 1) ≤ 1 / 8 := by
    intro ω t ht1 ht2 htw _
    have htpos : 0 < 1 - (t : ℝ) + η := hS.pos_of_le (by exact_mod_cast htw.trans hwF)
    have hI := integral_hsq_le_exit (N := n) (by exact_mod_cast hn) (fun s hs => (okAt_facts hs).2.2)
      (NNReal.coe_lt_coe.2 ht1) ht2 htpos hh1
    have hKI : K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) ≤ K * (2 * R) :=
      mul_le_mul_of_nonneg_left (hI.trans (by linarith)) hK0
    have hTw : (Tw.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le T (fun u => sIn < u ∧ u ≤ w)
    have : 2 * x' * (Tw.card + 1) ≤ 2 * x' * (T.card + 1) := by gcongr
    linarith
  have hmain := hS.block_good hw hwF hnets hε0 hε hN k γ bb hA hK0 hV0 hx0 hx Q hγb hξ0' hξ hF hr0 hr hBd hBv hvi
    hv0 (hvV.trans (by linarith)) (fun ω _ => hstart ω) hjump hint
  refine hmain.trans ?_
  gcongr
  exact Finset.filter_subset _ T

end QD.Persist
