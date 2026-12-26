module

public import QD.Proofs.Persist.Part3Ok
public import QD.Proofs.Persist.Part3Num
public import QD.Proofs.Persist.Part3Tests
public import QD.Proofs.Persist.SchattenMax
public import QD.Proofs.Persist.SetupMeas
public import QD.Proofs.Persist.Shared01Facts
public import QD.Proofs.Persist.OkStart

/-!
# Persistence, part 3 (Schatten): one window

Proposition 8.11 (Steps 1-3 for the Schatten test). `Setup.schatten_win`: in the setting of
`QD.Persist.PartsBound`, for a family `F`, a multi-index `k` with `|k| ≥ 1`, a box `Λ'` of `𝒦` at the times of a window
`[s₁, w]` and an orientation, the event of `schatten_max_window` (sides `sideL`/`sideR` of `Λ'`) with the normalization
`Ξ = γ_F² 𝖿² h⁴` of Lemma 8.18, the rate `r = (3/4)|k| h̃²`, the fraction `c_f = schattenCf C_S q |k|` (Step 1:
`C_S q h̃² ≤ c_f r`), `K = C_Q R^201 Υ_S` (Step 3, `schatten_coeff_le`) and the variance cut `v = K' h² 𝟙_{h ≤ n}`,
`K' = 2 C_Q M⁻¹ R⁶ L^{-8·10⁻⁵}`, has probability at most `(|T_w| + 1) · 2 · 2e^{-x²/16V} P(A)`. The positivity and the
monotonicity of `Ξ` come from Lemma 8.18 at a path with `ok` at `s_in`, on a box of `𝒦` at `s_in` (`exists_contBox`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- A cube of side `n ≥ 1` has a box of `𝒦(h₀)` for every `h₀ > 0`. -/
lemma exists_contBox {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hcube : IsCubeOfSide Λ n) (hn : 1 ≤ n) {h₀ : ℝ} (hh : 0 < h₀) :
    ∃ Λ', M4.IsContinuationBox Λ n h₀ Λ' := by
  obtain ⟨a, rfl⟩ := hcube
  set s := min n ⌈h₀ ^ 4⌉₊ with hs
  have hs1 : 1 ≤ s := le_min hn (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne')
  have hsn : s ≤ n := min_le_left _ _
  refine ⟨box (fun i => a i + 1) (fun i => a i + s), ?_, fun i => a i + 1, fun i => a i + s, ?_, rfl, fun i => ?_⟩
  · refine Finset.Icc_subset_Icc le_rfl fun i => ?_
    simp only
    exact_mod_cast (by omega : (a i + s : ℤ) ≤ a i + n)
  · intro i
    simp only
    omega
  · unfold boxSide
    simp only [hs]
    ring

/-- Step 1 and Step 3 for the drift: `C_S q h̃² + C_q R^201 υ 𝖿^{1.05} h² ≤ c_f r + C_Q R^201 Υ h²`. -/
lemma schatten_B_le {CS q kk ht h c CQ R X Υ e : ℝ} (hk : 1 ≤ kk) (hc : 0 < c) (hcQ : c ≤ CQ) (hR : 0 ≤ R)
    (hX : X ≤ Υ) (hΥ : 0 ≤ Υ) (he : 0 ≤ e) :
    CS * q * ht ^ 2 + c * R ^ 201 * X * h ^ 2 ≤ (CS * q / (3 / 4 * kk) + e) * (3 / 4 * kk * ht ^ 2) +
      CQ * R ^ 201 * Υ * h ^ 2 := by
  have hk0 : 0 < 3 / 4 * kk := by linarith
  have h1 : CS * q * ht ^ 2 = CS * q / (3 / 4 * kk) * (3 / 4 * kk * ht ^ 2) := by field_simp
  have h2 : 0 ≤ e * (3 / 4 * kk * ht ^ 2) := by positivity
  have h3 : c * X ≤ CQ * Υ :=
    (mul_le_mul_of_nonneg_left hX hc.le).trans (mul_le_mul_of_nonneg_right hcQ hΥ)
  have h4 : c * R ^ 201 * X * h ^ 2 ≤ CQ * R ^ 201 * Υ * h ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ R ^ 201 * h ^ 2)
    linarith
  rw [h1]
  nlinarith

/-- Step 3 for the variance: `C_q M⁻¹ R⁶ 𝖿^{-0.8} h² ≤ K' h²`. -/
lemma schatten_Bv_le {c CQ Mi R Y Y' h : ℝ} (hc : 0 < c) (hcQ : c ≤ CQ) (hMi : 0 ≤ Mi) (hY : Y ≤ Y')
    (hY0 : 0 ≤ Y') : c * Mi * R ^ 6 * Y * h ^ 2 ≤ CQ * Mi * R ^ 6 * Y' * h ^ 2 := by
  have h3 : c * Y ≤ CQ * Y' :=
    (mul_le_mul_of_nonneg_left hY hc.le).trans (mul_le_mul_of_nonneg_right hcQ hY0)
  have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ Mi * R ^ 6 * h ^ 2)
  linarith

/-- **The normalization of Lemma 8.18 is positive and nondecreasing** on `[s_in, s_fin]` (from a path with `ok` at `s_in`). -/
theorem schatten_xi {cstar a b ε₂₀ C : ℝ} {Cq : ℕ → ℝ} {CS Cw : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {L₀ : ℝ} (hSB : SchattenAtBound cstar a b ε₂₀ C Cq CS Cw qpol qstar Cd further L₀)
    {ν₀ L ε₂ : ℝ} (hL : L₀ ≤ L) (hL2 : 2 ≤ L) (hε2 : 0 < ε₂) (hε2' : ε₂ ≤ ε₂₀) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {M : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) {E η s₀ : ℝ} {sIn sFin : ℝ≥0} {cont : Bool} {J : ℝ} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ}
    {qmaxIn : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hset : M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L ⟨E, η⟩ s₀ sIn sFin H₀ g₀ H' T)
    (hcs : cont = true → (∀ ω, M4.ContinuationSystem J L (M3.lengthR L ν₀) sIn T (H' sIn ω) qstar Cd further) ∧
      100 ≤ Cd)
    (hjs : cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn)
    (hP1 : cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n (walkMatrix c Λ) (g₀ ω)) (hsIF : sIn ≤ sFin) {ωo : Ω}
    (hok : okAt cont n L (M3.lengthR L ν₀) ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩
      (walkMatrix c Λ) J sIn sFin qpol qstar Cd further qmax (g₀ ωo)
      (shiftedResolvent (H₀ ωo) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ωo)) (fun t => H' t ωo) (fun t => g t ωo) sIn)
    {F : Option (ℕ × ℝ)} (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) {k : Fin 3 → ℕ}
    (hk1 : cont = true → multiIndexAbs k = famOrd qstar F)
    (hk2 : cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax sIn) :
    let ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 *
      (if cont then M4.fCont (heightLength (1 - u) η) else M4.fJump L) ^ 2 * heightLength (1 - u) η ^ 4
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < ξ u) ∧ (∀ u u', (sIn : ℝ) ≤ u → u ≤ u' → u' ≤ sFin → ξ u ≤ ξ u') ∧
      ∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) *
          (if cont then heightLength (1 - u) η else heightLength (1 - u) 0) ^ 2 ≤ Real.log (ξ t₂) - Real.log (ξ t₁) := by
  intro ξ
  have hcube := hset.2.1
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', BoxAt cont Λ n η sIn sIn sFin Λ' := by
    cases cont
    · exact ⟨Λ, by simp [BoxAt]⟩
    · obtain ⟨Λ', h⟩ := exists_contBox hcube hn (h₀ := M4.doublingStart (heightLength (1 - sIn) η)
        (heightLength (1 - sFin) η) (heightLength (1 - sIn) η)) (by
          unfold M4.doublingStart
          have := (okAt_facts hok).2.1
          have h0 : 0 < heightLength (1 - (sIn : ℝ)) η := by linarith
          positivity)
      exact ⟨Λ', by simpa [BoxAt] using h⟩
  obtain ⟨hpos, hrate, -, -⟩ := hSB ν₀ L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W H₀
    g₀ H' g hset hcs hjs hP1 F hF k hk1 ωo sIn le_rfl hsIF hok hk2 false Λ' hΛ' false
  obtain ⟨h1, h2⟩ := pos_mono_of_rate (Ξ := ξ) (c := 1) one_pos (fun u _ _ => (one_mul _).symm) hpos
    (r := fun u => 3 / 4 * (multiIndexAbs k : ℝ) * (if cont then heightLength (1 - u) η else heightLength (1 - u) 0) ^ 2)
    (fun u => by positivity) (fun t₁ t₂ h1 h2 h3 => (hrate t₁ t₂ h1 h2 h3).2)
  exact ⟨h1, h2, fun t₁ t₂ h1 h2 h3 => (hrate t₁ t₂ h1 h2 h3).2⟩

/-- The bound of `QD.Persist.schatten_win` for the constant `C` of Lemma 6.7. -/
@[expose] def SchattenWinBound (C : ℝ) : Prop :=
    ∀ {cstar a b ε₂₀ : ℝ} {Cq : ℕ → ℝ} {CS Cw : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
      {further : List (ℕ × ℝ)} {L₀ : ℝ}, (∀ q, 0 < Cq q) → 0 ≤ CS →
      SchattenAtBound cstar a b ε₂₀ C Cq CS Cw qpol qstar Cd further L₀ →
    ∀ {ν₀ L ε₂ δ : ℝ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {M : ℕ} {E η s₀ : ℝ} {sIn sFin : ℝ≥0} {cont : Bool}
      {J : ℝ} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
      {g₀ : Ω → Λ → ℂ} {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ},
    0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → L₀ ≤ L → 2 ≤ L → 0 < ε₂ → ε₂ ≤ ε₂₀ → 1 ≤ M → 1 ≤ n →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let hf : ℝ → ℝ := fun u => heightLength (1 - u) η
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let q : ℕ := if cont then 10 ^ 9 else qpol
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    Setup cstar a b n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g gpre →
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    ∀ {A : Set Ω}, MeasurableSet[ℱ sIn] A → ∀ {ωo : Ω}, ok ωo sIn →
    ∀ {F : Option (ℕ × ℝ)} {k : Fin 3 → ℕ}, (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) →
    (cont = true → multiIndexAbs k = famOrd qstar F) → 1 ≤ multiIndexAbs k →
    ∀ {CQ : ℝ}, Cq (famOrd qstar F) ≤ CQ →
    ∀ {s₁ w : ℝ≥0}, sIn ≤ s₁ → s₁ < w → w ≤ sFin →
    (∀ t : ℝ≥0, t < w → cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) →
    ∀ {Λ' : Finset (Fin 3 → ℤ)}, (∀ t : ℝ≥0, s₁ ≤ t → t < w → BoxAt cont Λ n η t sIn sFin Λ') →
    ∀ (adj : Bool) {V x : ℝ}, 0 < V → 0 < x → 16 * V ≤ x ^ 2 →
    2 * (CQ * (M : ℝ)⁻¹ * R ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) * R ≤ V →
    let ff : ℝ → ℝ := fun u => if cont then M4.fCont (hf u) else M4.fJump L
    let ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * ff u ^ 2 * hf u ^ 4
    let K := CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ)))
    let cf := schattenCf CS q (multiIndexAbs k)
    let X : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ := fun i G' ω =>
      schattenNorm (2 * q) (sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k
        (Matrix.of (Matrix.of.symm (if adj then G'ᴴ else G'))) * sideR M Λ' i) ^ 2
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => max (X false (G t ω) ω / ξ t) (X true (G t ω) ω / ξ t)
    let Ypre : ℝ≥0 → Ω → ℝ := fun t ω => max (X false (Gpre t ω) ω / ξ t) (X true (Gpre t ω) ω / ξ t)
    let Tw := T.filter fun u => s₁ < u ∧ u ≤ w
    P (A ∩ {ω | ∃ t : ℝ≥0, s₁ ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ s₁ / ξ t * Y s₁ ω + cf * (1 - ξ s₁ / ξ t) + (K * (∫ s in (s₁ : ℝ)..t, hf s ^ 2) +
          2 * x * (Tw.card + 1) + ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) * P A

/-- **One window of the Schatten test.** -/
theorem schatten_win (hS2 : QD.M2Schatten.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) : ∃ C : ℝ, 0 < C ∧ SchattenWinBound C := by
  obtain ⟨C, hC, hW⟩ := schatten_max_window hS2 hM2 hIto hMax hEx
  refine ⟨C, hC, ?_⟩
  intro cstar a b ε₂₀ Cq CS Cw qpol qstar Cd further L₀ hCq hCS hSB ν₀ L ε₂ δ n Λ c M E η s₀ sIn sFin cont J T qmax
    qmaxIn Ω mΩ P ℱ W H₀ g₀ H' Hpre g gpre hν0 hν1 hL hL2 hε2 hε2' hM hn S z R hf ok q G Gpre hS hset hcs hjs hP1 A hA
    ωo hok₁ F k hF hk1 hk1' CQ hCQ s₁ w hs₁ hw hwF hk2 Λ' hbox adj V x hV0 hx0 hxV hVb ff ξ K cf X Y Ypre Tw
  have hL0 : 0 < L := by linarith
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  obtain ⟨hlogR, hLh, -⟩ := okAt_facts hok₁
  have hs₁' : (sIn : ℝ) ≤ s₁ := hs₁
  have hwF' : (w : ℝ) ≤ sFin := hwF
  have hsw : (s₁ : ℝ) ≤ w := hw.le
  have hCQ0 : 0 ≤ CQ := (hCq _).le.trans hCQ
  have hq : 1 ≤ q := by
    rcases Bool.eq_false_or_eq_true cont with hc | hc
    · simp only [q, hc, ite_true]
      norm_num
    · simp only [q, hc, Bool.false_eq_true, ite_false]
      exact (hjs hc).2.2.1
  obtain ⟨hξ0, hξm, -⟩ := schatten_xi hSB hL hL2 hε2 hε2' hM hn hset hcs hjs hP1 hS.hsIF hok₁ hF hk1
    (hk2 sIn (lt_of_le_of_lt hs₁ hw))
  have hLu : ∀ u : ℝ, (sIn : ℝ) ≤ u → u ≤ sFin → L / 2 ≤ hf u := fun u h1 h2 =>
    hLh.trans (QD.Lib.Moment.heightLength_mono h1 (hS.pos_of_le h2))
  have hcJ : ∀ u : ℝ, (sIn : ℝ) ≤ u → u ≤ sFin → cont = true →
      1 ≤ Cd ∧ L = J ∧ 0 ≤ hf (timeOf J) ∧ hf (timeOf J) ≤ hf u := by
    intro u h1 h2 hc
    obtain ⟨c1, c2, -, -, -, -, c7, -⟩ := (hcs hc).1 ωo
    have hp : 0 < 1 - timeOf J + η := by linarith [hS.pos_of_le h2]
    refine ⟨c7, c1, ?_, QD.Lib.Moment.heightLength_mono (c2.trans h1) (hS.pos_of_le h2)⟩
    simp only [hf, heightLength]
    positivity
  have hΥ0 : 0 ≤ 2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ)) := by positivity
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hCQ0 (by positivity)) hΥ0
  have hlogn : Real.log n ≤ R := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans (Real.log_le_log hn0 ?_) hlogR
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have h1s : 1 ≤ hf s₁ := by
    have := hLu s₁ hs₁' (hsw.trans hwF')
    linarith
  obtain ⟨hvi, hv0, hV⟩ := varCut_facts (K' := CQ * (M : ℝ)⁻¹ * R ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) hn hsw
    (hS.pos_of_le hwF') (by positivity) hlogn h1s hVb
  refine hW hS hs₁ hw hwF q hq k (sideL M Λ') (sideR M Λ') adj hS.measurable_g₀ hA (ξ := ξ)
    (r := fun u => 3 / 4 * (multiIndexAbs k : ℝ) * (if cont then hf u else heightLength (1 - u) 0) ^ 2)
    (B := fun u => CS * q * (if cont then hf u else heightLength (1 - u) 0) ^ 2 + Cq (famOrd qstar F) * R ^ 201 *
      (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))) (hf u)
        else M4.upsilonJump L) * ff u ^ (105 / 100 : ℝ) * hf u ^ 2)
    (Bv := fun u => Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 6 * ff u ^ (-(8 / 10 : ℝ)) * hf u ^ 2)
    (cf := cf) (K := K) (V := V) (x := x) (schattenCf_nonneg hCS _ _) hK0 hV0 hx0 hxV
    (fun u h1 h2 => hξ0 u (NNReal.coe_le_coe.2 (hs₁.trans h1)) ((NNReal.coe_le_coe.2 h2).trans hwF'))
    (fun u u' h1 h2 h3 => hξm u u' (NNReal.coe_le_coe.2 (hs₁.trans h1)) (NNReal.coe_le_coe.2 h2)
      ((NNReal.coe_le_coe.2 h3).trans hwF')) ?_ (fun u _ => by positivity) ?_ ?_ ?_ hvi hv0 hV
  · intro i ω t ht1 htw hokt
    have ht1' : sIn ≤ t := hs₁.trans ht1
    have ht2 : t ≤ sFin := htw.le.trans hwF
    obtain ⟨hpos, hrate, hdr, hvar⟩ := hSB ν₀ L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P
      ℱ W H₀ g₀ H' g hset hcs hjs hP1 F hF k hk1 ω t ht1' ht2 hokt (hk2 t htw) adj Λ' (hbox t ht1 htw) i
    exact ⟨fun u h1 h2 => hpos u (hs₁'.trans h1) (h2.trans hwF'),
      fun t₁ t₂ h1 h2 h3 => (hrate t₁ t₂ (hs₁'.trans h1) h2 (h3.trans hwF')).2, hdr, hvar⟩
  · rcases Bool.eq_false_or_eq_true cont with hc | hc
    · simp only [hc, ite_true]
      exact continuousOn_const.mul ((((continuousOn_heightLength (hS.pos_of_le hwF')).mono
        fun s hs => Set.mem_Iic.2 hs.2)).pow 2)
    · simp only [hc, Bool.false_eq_true, ite_false]
      have h1 : 0 < 1 - (w : ℝ) + 0 := by linarith [(hjs hc).2.1]
      exact continuousOn_const.mul ((((continuousOn_heightLength h1).mono
        fun s hs => Set.mem_Iic.2 hs.2)).pow 2)
  · intro u h1 h2
    have hu1 : (sIn : ℝ) ≤ u := hs₁'.trans h1
    have hu2 : u ≤ sFin := h2.trans hwF'
    have hco := (schatten_coeff_le hL2 hR1 (hLu u hu1 hu2) (hcJ u hu1 hu2)).1
    have hk' : (1 : ℝ) ≤ multiIndexAbs k := by exact_mod_cast hk1'
    have := schatten_B_le (CS := CS) (q := q) (ht := if cont then hf u else heightLength (1 - u) 0) (h := hf u)
      (e := Real.exp (-(3 / 4 * (multiIndexAbs k : ℝ) * (2 * Real.log 2)))) hk' (hCq _) hCQ (zero_le_one.trans hR1) hco hΥ0
      (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · ring
    · simp only [cf, schattenCf, K]
      ring
  · intro u h1 h2 h3
    have hu1 : (sIn : ℝ) ≤ u := hs₁'.trans h1
    have hu2 : u ≤ sFin := h2.trans hwF'
    have hco := (schatten_coeff_le hL2 hR1 (hLu u hu1 hu2) (hcJ u hu1 hu2)).2
    simp only [h3, ite_true]
    exact schatten_Bv_le (hCq _) hCQ (by positivity) hco (by positivity)

end QD.Persist
