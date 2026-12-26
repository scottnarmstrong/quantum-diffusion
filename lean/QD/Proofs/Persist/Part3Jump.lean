module

public import QD.Proofs.Persist.Part3Win
public import QD.Proofs.Persist.Part2Num
public import QD.Proofs.Persist.Count
public import QD.Lib.ColumnWeight

/-!
# Persistence, part 3 (Schatten): one multi-index with jumps

Proposition 8.11 (Steps 1-4 for the Schatten test with jumps). `schatten_jump_pair`: in the
setting of `QD.Persist.PartsBound` with jumps, for a multi-index `k` tested at the times `< w` of a window `(s_in, w]`, the event
where the Schatten test of `(γ, k)` on `Λ` fails at a time `t ≤ w` up to the exit has probability at most
`8|Λ|(m + 1)(|T| + 1) 2e^{-x²/16V} P(A)`: `schatten_good` with the windows of `schatten_win` on `[s_in, w]` for both
orientations, `c_f ≤ 1/8` (`schattenCf_le`), the start from part 3 of the tests at `s_in`, the jumps from (P3)
(`schatten_jump_sum`) and the errors up to the exit (`int_err_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **The Schatten test of one multi-index with jumps persists.** -/
theorem schatten_jump_pair {C : ℝ} (hWin : SchattenWinBound C) {cstar a b ε₂₀ : ℝ} {Cq : ℕ → ℝ} {CS Cw : ℝ}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {L₀ : ℝ} (hCq : ∀ q, 0 < Cq q) (hCS : 0 ≤ CS)
    (hSB : SchattenAtBound cstar a b ε₂₀ C Cq CS Cw qpol qstar Cd further L₀)
    {ν₀ L ε₂ δ : ℝ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {M : ℕ} {E η s₀ : ℝ} {sIn sFin : ℝ≥0} {cont : Bool}
    {J : ℝ} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : Ω → Λ → ℂ} {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}
    (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 10 ^ 16) (hL : L₀ ≤ L) (hL2 : 2 ≤ L) (hε2 : 0 < ε₂) (hε2' : ε₂ ≤ ε₂₀) (hM : 1 ≤ M)
    (hn : 1 ≤ n) (hc : cont = false) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    Setup cstar a b n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g gpre →
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    (cont = false → ∀ ω, M4.PersistP3 S (g₀ ω) (G₀ ω) L η qpol qstar qmax
      (T.filter fun t => (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω))
      (fun t => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (fun t => G t ω)) →
    (∀ ω, TestPart 3 (1 / 8) cont S (g₀ ω) (G₀ ω) (G sIn ω) n J L η sIn sIn sFin qpol qstar Cd further (qmax sIn)) →
    ∀ {A : Set Ω}, MeasurableSet[ℱ sIn] A → ∀ {ωo : Ω}, ok ωo sIn →
    ∀ {F : Option (ℕ × ℝ)} {k : Fin 3 → ℕ} {CQ : ℝ}, Cq (famOrd qstar F) ≤ CQ →
    32 * 16 ^ 6 * (4 * CS * qpol / 3 + 2) ≤ (multiIndexAbs k : ℝ) →
    CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) * (2 * R) ≤ 1 / 16 →
    ∀ {V x : ℝ}, 0 < V → 0 < x → 16 * V ≤ x ^ 2 →
    2 * (CQ * (M : ℝ)⁻¹ * R ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) * R ≤ V →
    ∀ {D : ℝ}, (T.card : ℝ) ≤ D → 2 * x * (D + 1) ≤ 1 / 16 →
    ∀ {w : ℝ≥0}, sIn < w → w ≤ sFin → ∀ (mc : ℕ),
    let Q : ℝ≥0 → Prop := fun t => (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧
      (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t)
    (∀ t, t < w → Q t) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ∃ Λ', BoxAt cont Λ n η t sIn sFin Λ' ∧
          ¬ SchattenK (3 / 4) (if cont then M4.fCont (heightLength (1 - t) η) else M4.fJump L) (heightLength (1 - t) η)
            (if cont then 10 ^ 9 else qpol) S (g₀ ω) (famGamma cont L J Cd η qstar F t) k (G t ω) Λ'}) ≤
      ((8 * Λ.card * (mc + 1) * (T.card + 1) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z R G₀ G ok hS hset hcs hjs hP1 hP3 hstart A hA ωo hok₁ F k CQ hCQ hkbig hbud V x hV0 hx0 hxV hVb D hTD hxD
    w hw hwF mc Q hwQ
  subst hc
  obtain ⟨-, -, j3, -, j5, j6, -⟩ := hjs rfl
  have hL0 : 0 < L := by linarith
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  obtain ⟨hlogR, hLh, -⟩ := okAt_facts hok₁
  have hwF' : (w : ℝ) ≤ sFin := hwF
  obtain ⟨hFn, -, hk20⟩ := hwQ sIn hw
  have hFn' : F = none := by
    rcases hFn with h | ⟨h, -⟩
    · exact h
    · exact absurd h (by decide)
  subst hFn'
  have hk1' : 1 ≤ multiIndexAbs k := j5.trans (hk20 rfl).1
  have hCQ0 : 0 ≤ CQ := (hCq _).le.trans hCQ
  have hcard : 1 ≤ Λ.card := by
    rw [QD.Lib.PersistShared.card_cube hS.hcube]
    exact Nat.one_le_pow _ _ hn
  obtain ⟨x₀, hx₀⟩ : Λ.Nonempty := Finset.card_pos.1 hcard
  have hψ := QD.Lib.isUnitVec_single (M := M) ⟨0, hM⟩
  have hcf : schattenCf CS (if false = true then 10 ^ 9 else qpol) (multiIndexAbs k) ≤ 1 / 8 :=
    (schattenCf_le hCS (q := if false = true then 10 ^ 9 else qpol) (by simpa using hkbig)).trans (by norm_num)
  have hk2 : ∀ t : ℝ≥0, t < w → false = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t :=
    fun t ht _ => (hwQ t ht).2.2 rfl
  have hbox : ∀ t : ℝ≥0, sIn ≤ t → t < w → BoxAt false Λ n η t sIn sFin Λ := fun _ _ _ => by simp [BoxAt]
  have hwin := fun adj => hWin hCq hCS hSB hν0 hν1 hL hL2 hε2 hε2' hM hn hS hset hcs hjs hP1 hA hok₁ (Or.inl rfl)
    (fun h => absurd h (by decide)) hk1' hCQ le_rfl hw hwF hk2 hbox adj hV0 hx0 hxV hVb
  obtain ⟨hξ0, hξm, -⟩ := schatten_xi hSB hL hL2 hε2 hε2' hM hn hset hcs hjs hP1 hS.hsIF hok₁ (Or.inl rfl)
    (fun h => absurd h (by decide)) hk20
  have hlogn : Real.log n ≤ R := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans (Real.log_le_log hn0 ?_) hlogR
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hK0 : 0 ≤ CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) := by positivity
  set Tw := T.filter fun u => sIn < u ∧ u ≤ w with hTw
  have hTwT : (Tw.card : ℝ) ≤ D := le_trans (by exact_mod_cast Finset.card_filter_le _ _) hTD
  have hq' : 1 ≤ (if false = true then 10 ^ 9 else qpol) := by simpa using j3
  refine (measure_mono ?_).trans ((schatten_good (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (S := S) (g₀ := g₀)
    (G := G) (Gpre := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (k := k) (Λ' := Λ)
    (ξ := fun u => famGamma false L J Cd η qstar none u (multiIndexAbs k) ^ 2 *
      (if false = true then M4.fCont (heightLength (1 - u) η) else M4.fJump L) ^ 2 * heightLength (1 - u) η ^ 4)
    (ff := fun u => if false = true then M4.fCont (heightLength (1 - u) η) else M4.fJump L)
    (hf := fun u => heightLength (1 - u) η) (γ := famGamma false L J Cd η qstar none)
    (cf := schattenCf CS (if false = true then 10 ^ 9 else qpol) (multiIndexAbs k)) (Tw := Tw)
    (err := fun t => CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) *
      (∫ s in (sIn : ℝ)..t, heightLength (1 - s) η ^ 2) + 2 * x * (Tw.card + 1))
    (ε' := ((Tw.card + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) * P A) hw hq'
    (fun t => qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) ?_ ?_ ?_ (schattenCf_nonneg hCS _ _) hcf hwin ?_ ?_
    ?_).trans ?_)
  · rintro ω ⟨hωA, t, ht1, ht2, htw, hQ, Λ', hb, hbad⟩
    simp only [BoxAt, Bool.false_eq_true, ite_false] at hb
    subst hb
    exact ⟨hωA, t, ht1, ht2, htw, hQ.2.2 rfl, by simpa using hbad⟩
  · intro u h1 h2
    exact hξ0 u (NNReal.coe_le_coe.2 h1) ((NNReal.coe_le_coe.2 h2).trans hwF')
  · intro u u' h1 h2 h3
    exact hξm u u' (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2) ((NNReal.coe_le_coe.2 h3).trans hwF')
  · intro u _ _
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨by ring, ?_⟩
    unfold M4.fJump
    positivity
  · intro ω
    have := schattenK_of_testPart (hstart ω) none (Or.inl rfl) k (fun h => absurd h (by decide)) hk20 Λ
      (by simp [BoxAt])
    simpa using this
  · intro ω t _ ht2 _ hQ adj
    have hsub : ∀ e ∈ Tw, e ≤ t → e ∈ T.filter (fun u : ℝ≥0 => (u : ℝ) ≤ M4.exitTime sIn sFin (ok ω)) ∧
        qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax e := by
      intro e he het
      have he' := (Finset.mem_filter.1 he).1
      have het' : (e : ℝ) ≤ t := by exact_mod_cast het
      refine ⟨Finset.mem_filter.2 ⟨he', het'.trans ht2⟩, hQ.1, hQ.2.trans ?_⟩
      exact qmax_antitone j6 het
    have hξe : ∀ e ∈ Tw, e ≤ t → famGamma false L J Cd η qstar none e (multiIndexAbs k) ^ 2 *
        (if false = true then M4.fCont (heightLength (1 - e) η) else M4.fJump L) ^ 2 * heightLength (1 - e) η ^ 4 =
          famGamma false L J Cd η qstar none e (multiIndexAbs k) ^ 2 * (M4.fJump L * heightLength (1 - e) η ^ 2) ^ 2 ∧
        0 < famGamma false L J Cd η qstar none e (multiIndexAbs k) ^ 2 *
          (if false = true then M4.fCont (heightLength (1 - e) η) else M4.fJump L) ^ 2 * heightLength (1 - e) η ^ 4 := by
      intro e he _
      have he2 := (Finset.mem_filter.1 he).2
      refine ⟨by simp only [Bool.false_eq_true, ite_false]; ring, ?_⟩
      exact hξ0 e (NNReal.coe_le_coe.2 he2.1.le) ((NNReal.coe_le_coe.2 he2.2).trans hwF')
    have hJ := schatten_jump_sum (S := S) (g₀ := g₀ ω) (G₀ := G₀ ω) (G := fun t => G t ω)
      (Gpre := fun t => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (k := k) (Tw := Tw) (t := t)
      (ξ := fun u => famGamma false L J Cd η qstar none u (multiIndexAbs k) ^ 2 *
        (if false = true then M4.fCont (heightLength (1 - u) η) else M4.fJump L) ^ 2 * heightLength (1 - u) η ^ 4)
      j3 (hP3 rfl ω) hL0 hsub hξe adj ⟨x₀, hx₀⟩ hψ
    simp only [Bool.false_eq_true, ↓reduceIte] at hJ ⊢
    exact hJ
  · intro ω t ht1 ht2 _ _
    exact int_err_le hn (fun s hs => (okAt_facts hs).2.2) hlogn (by linarith) (hS.pos_of_le le_rfl) hK0
      (le_trans (by linarith) hbud) hx0.le hxD hTwT ht1 ht2
  · have hnat : 4 * (Tw.card + 1) ≤ 8 * Λ.card * (mc + 1) * (T.card + 1) := by
      have h1 : Tw.card ≤ T.card := Finset.card_filter_le _ _
      have h2 : 1 ≤ Λ.card * (mc + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      nlinarith
    calc 2 * (((Tw.card + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) * P A) =
        ((4 * (Tw.card + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
          push_cast
          ring
      _ ≤ _ := by
          gcongr

end QD.Persist
