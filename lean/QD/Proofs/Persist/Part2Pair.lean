module

public import QD.Proofs.Persist.Part2Ok
public import QD.Proofs.Persist.Part2One
public import QD.Proofs.Persist.Part2Jump
public import QD.Proofs.Persist.Part2Aux
public import QD.Proofs.Persist.Budget
public import QD.Proofs.Persist.Count

/-!
# Persistence, part 2 (block): one family and one multi-index

Proposition 8.11 (Steps 1-4 for one pair `(γ_F, k)`). `QD.Persist.part2_pair`: in the setting
of `QD.Persist.PartsBound`, for a family `F` and a multi-index `k` tested by `F` at the times `< w` of a window
`(s_in, w]`, the event where the block test of `(γ_F, k)` fails at a time `t ≤ w` up to the exit has probability at most
`8 |Λ|² |N|² (|T| + 1) 2 e^{-x²/16V} P(A)`: `Setup.block_part` with Lemma 8.20 (`BlockAtBound`) at the `ok` times, the
coefficients bounded by `block_ratio_le`, the rate by `block_rate`, the jumps by `block_jumps` and the start by
`blockK_of_testPart`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- The coefficient bounds: `C_q υ/𝖻 ≤ C_Q Υ` for the drift and `C_q (υ/𝖻 + e) ≤ C_Q Υ` for the bracket. -/
lemma coeff_bounds {c CQ X e Υ R h : ℝ} {M : ℕ} (hc : 0 < c) (hcQ : c ≤ CQ) (hΥ : 0 ≤ Υ) (he : 0 ≤ e)
    (hX : X + e ≤ Υ) :
    c * R ^ 200 * X * h ^ 2 ≤ CQ * R ^ 200 * Υ * h ^ 2 ∧
      c * (M : ℝ)⁻¹ * R ^ 4 * h ^ 2 * (X + e) ≤ CQ * (M : ℝ)⁻¹ * R ^ 4 * Υ * h ^ 2 := by
  have h1 : c * X ≤ CQ * Υ :=
    (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (mul_le_mul_of_nonneg_right hcQ hΥ)
  have h2 : c * (X + e) ≤ CQ * Υ :=
    (mul_le_mul_of_nonneg_left hX hc.le).trans (mul_le_mul_of_nonneg_right hcQ hΥ)
  have e1 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ R ^ 200 * h ^ 2)
  have e2 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹ * R ^ 4 * h ^ 2)
  constructor
  · calc _ = c * X * (R ^ 200 * h ^ 2) := by ring
      _ ≤ CQ * Υ * (R ^ 200 * h ^ 2) := e1
      _ = _ := by ring
  · calc _ = c * (X + e) * ((M : ℝ)⁻¹ * R ^ 4 * h ^ 2) := by ring
      _ ≤ CQ * Υ * ((M : ℝ)⁻¹ * R ^ 4 * h ^ 2) := e2
      _ = _ := by ring

/-- **The block test of one family and one multi-index persists.** -/
theorem part2_pair (hnets : QD.M2NetsClaim.Stmt) {cstar a b ε₂₀ : ℝ} {Cq : ℕ → ℝ} (hCq : ∀ q, 0 < Cq q) {Cw : ℝ}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {L₀ : ℝ}
    (hB : BlockAtBound cstar a b ε₂₀ Cq Cw qpol qstar Cd further L₀) {CQ : ℝ} :
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → 2 ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (δ : ℝ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M →
    ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ),
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
      (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
      (Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gpre : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let tests : ℝ → ℝ≥0 → Ω → Prop := fun θ t ω => if cont then
        M4.ContinuationTests θ S (g₀ ω) (G₀ ω) (G t ω) n J η t sIn sFin qstar Cd further
      else M4.JumpTests θ S (g₀ ω) (G₀ ω) (G t ω) L η t qpol qstar (qmax t)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax
      (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let bf : ℝ → ℝ := fun u => if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L
    let Υ := (Real.sqrt |Cd| + 2) * R ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ))
    Setup cstar a b n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g gpre →
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    (cont = false → ∀ ω, M4.PersistP3 S (g₀ ω) (G₀ ω) L η qpol qstar qmax
      (T.filter fun t => (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω))
      (fun t => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (fun t => G t ω)) →
    (∀ ω, tests (1 / 8) sIn ω) →
    ∀ A : Set Ω, MeasurableSet[ℱ sIn] A → ∀ ωo, ok ωo sIn →
    ∀ N : Finset (EuclideanSpace ℂ (Fin M)), IsSphereNet M (1 / (100 * R ^ 2)) N →
    CQ * R ^ 200 * Υ * (2 * R) ≤ 1 / 16 → 2 * (CQ * (M : ℝ)⁻¹ * R ^ 4 * Υ) * R ≤ budgetV M L →
    16 * budgetV M L ≤ budgetX L ^ 2 → 2 * budgetX L * (T.card + 1) ≤ 1 / 16 →
    ∀ (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ), Cq (famOrd qstar F) ≤ CQ → ∀ w : ℝ≥0, sIn < w → w ≤ sFin →
    let Q : ℝ≥0 → Prop := fun t => (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧
      (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t)
    (∀ t, t < w → Q t) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ¬ BlockK (3 / 4) (bf t) (famGamma cont L J Cd η qstar F t) k (G t ω)}) ≤
      ((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
        (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) := by
  intro ν₀ hν0 hν1 L hL hL2 ε₂ hε2 hε2' δ n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W H₀ g₀ H' g Hpre
    gpre S z R m G₀ G tests ok bf Υ hS hset hcs hjs hP1 hP3 hstart A hA ωo hok₁ N hN hbud1 hbud2 hxV hxT F k hCQ w hw
    hwF Q hwQ
  have hL0 : 0 < L := by linarith
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  have hwF' : (w : ℝ) ≤ sFin := by exact_mod_cast hwF
  obtain ⟨hFv, hk1, hk2⟩ := hwQ sIn hw
  have hBt := fun ω (t : ℝ≥0) ht1 ht2 hok hk2' (adj : Bool) (x y : Λ) =>
    hB ν₀ L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W H₀ g₀ H' g hset hcs hjs hP1 F
      hFv k hk1 ω t ht1 ht2 hok hk2' adj x y
  obtain ⟨x₀, hx₀⟩ : Λ.Nonempty := Finset.card_pos.1 (by
    rw [QD.Lib.PersistShared.card_cube hS.hcube]
    have := (okAt_facts hok₁).2.2
    have hn : 0 < n := by
      have h1 : (0 : ℝ) < n := lt_of_lt_of_le (by linarith [(okAt_facts hok₁).2.1]) this
      exact_mod_cast h1
    positivity)
  have hΥ0 : 0 ≤ Υ := by positivity
  have hCQ0 : 0 ≤ CQ := (hCq _).le.trans hCQ
  have hpos : ∀ ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < famGamma cont L J Cd η qstar F u (multiIndexAbs k) * bf u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable (fun u => (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) *
          heightLength (1 - u) η ^ 2 else 0)) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * heightLength (1 - u) η ^ 2 else 0) ≤
          Real.log (famGamma cont L J Cd η qstar F t₂ (multiIndexAbs k) * bf t₂) -
            Real.log (famGamma cont L J Cd η qstar F t₁ (multiIndexAbs k) * bf t₁)) := by
    intro ω t ht1 htw hok
    obtain ⟨-, -, hk2'⟩ := hwQ t htw
    obtain ⟨p1, p2, -, -⟩ := hBt ω t ht1 (htw.le.trans hwF) hok hk2' false ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩
    exact ⟨fun u h1 h2 => p1 u h1 (h2.trans hwF'), fun t₁ t₂ h1 h2 h3 => p2 t₁ t₂ h1 h2 (h3.trans hwF')⟩
  have hξ1 := (hpos ωo sIn le_rfl hw hok₁).1
  have hcJ : ∀ u : ℝ, (sIn : ℝ) ≤ u → cont = true → 1 ≤ Cd ∧ L = J ∧ timeOf J ≤ u := by
    intro u hu hc
    obtain ⟨c1, c2, -, -, -, -, c7, -⟩ := (hcs hc).1 ωo
    exact ⟨c7, c1, c2.trans hu⟩
  have hcoef : ∀ u, (sIn : ℝ) ≤ u → u ≤ w →
      Cq (famOrd qstar F) * R ^ 200 * ((if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J
        (heightLength (1 - u) η) (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) /
          bf u) * heightLength (1 - u) η ^ 2 ≤ CQ * R ^ 200 * Υ * heightLength (1 - u) η ^ 2 ∧
      Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 4 * heightLength (1 - u) η ^ 2 *
        ((if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J
          (heightLength (1 - u) η) (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) /
            bf u + if cont = false ∧ qstar < multiIndexAbs k then L ^ (-20 : ℤ) else 0) ≤
        CQ * (M : ℝ)⁻¹ * R ^ 4 * Υ * heightLength (1 - u) η ^ 2 := by
    intro u h1 h2
    obtain ⟨-, hrat⟩ := block_ratio_le (k := multiIndexAbs k) (qstar := qstar) hL2 hR1
      (hS.pos_of_le (h2.trans hwF')) hS.hη (hcJ u h1)
    have hex : (0 : ℝ) ≤ if cont = false ∧ qstar < multiIndexAbs k then L ^ (-20 : ℤ) else 0 := by
      split_ifs
      · positivity
      · exact le_rfl
    exact coeff_bounds (hCq _) hCQ hΥ0 hex hrat
  have hk1' : cont = true → 1 ≤ multiIndexAbs k := by
    intro hc
    obtain ⟨-, -, -, -, -, c6, -, c8⟩ := (hcs hc).1 ωo
    rw [hk1 hc]
    rcases hFv with rfl | ⟨-, F', hF', rfl⟩
    · exact c6
    · exact c6.trans (c8 F' hF').1
  obtain ⟨hr0, hr⟩ := block_rate (a := sIn) (k := k) (hS.pos_of_le hwF') hk1'
  have hst : ∀ ω, BlockK (1 / 8) (bf sIn) (famGamma cont L J Cd η qstar F sIn) k (G sIn ω) :=
    fun ω => blockK_of_testPart (tests_iff_parts.1 (hstart ω) 2) F hFv k hk1 hk2
  have hFn : cont = false → F = none := by
    intro hc
    rcases hFv with h' | ⟨h', -⟩
    · exact h'
    · exact absurd (h'.symm.trans hc) (by decide)
  have hjmp := block_jumps (G := G) (Gpre := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω))
    (sEx := fun ω => M4.exitTime sIn sFin (ok ω)) (w := w) (k := k) (ξ := fun u =>
      famGamma cont L J Cd η qstar F u (multiIndexAbs k) * bf u) hN (fun hc => ((hcs hc).1 ωo).2.2.2.1) hP3
    (fun hc => (hS.hjump hc).2.2.2) hL0 hFn (fun u h1 h2 => ⟨rfl, hξ1 u h1 h2⟩)
  exact hS.block_part hL2 hw hwF hnets (by positivity) (by gcongr; nlinarith) hN k (famGamma cont L J Cd η qstar F)
    bf hA (K := CQ * R ^ 200 * Υ) (K' := CQ * (M : ℝ)⁻¹ * R ^ 4 * Υ) (mul_nonneg (mul_nonneg hCQ0 (by positivity)) hΥ0)
    (mul_nonneg (mul_nonneg (mul_nonneg hCQ0 (by positivity)) (by positivity)) hΥ0)
    (budgetV_pos hM hL0) (budgetX_pos hL0) hxV Q (fun u _ _ => ⟨rfl, (block_ratio_le (k := 0) (qstar := 0) hL2 hR1
      (hS.pos_of_le (by exact_mod_cast ‹u ≤ w›.trans hwF)) hS.hη (hcJ u (by exact_mod_cast ‹sIn ≤ u›))).1⟩)
    ⟨ωo, hok₁⟩ hpos
    (fun adj x y ω t ht1 htw hok => (hBt ω t ht1 (htw.le.trans hwF) hok (hwQ t htw).2.2 adj x y).2.2)
    hr0 hr (fun u h1 h2 => (hcoef u h1 h2).1) (fun u h1 h2 => (hcoef u h1 h2).2) hbud1 hbud2 hxT hst
    (fun ω t ht1 ht2 htw hQt => hjmp ω t ht1 ht2 htw hQt.2.2)

end QD.Persist
