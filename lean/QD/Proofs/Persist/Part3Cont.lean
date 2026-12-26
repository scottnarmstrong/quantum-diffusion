module

public import QD.Proofs.Persist.Part3Win
public import QD.Proofs.Persist.Part3Dbl
public import QD.Proofs.Persist.SchattenCont
public import QD.Proofs.Persist.Count
public import QD.Proofs.Persist.Integrated

/-!
# Persistence, part 3 (Schatten): one family and one multi-index in the continuation

Proposition 8.11 (Step 5). `schatten_cont_pair`: in the setting of `QD.Persist.PartsBound` for
the continuation, for a family `F` and its multi-index `k`, the event where the Schatten test of `(γ_F, k)` fails on a box of
`𝒦` at a time up to the exit has probability at most `8|Λ|(m + 1) 2e^{-x²/16V} P(A)`: `schatten_cont_good` on the doubling
intervals `[d_m, e_m]` (`Part3Dbl`) up to the last one with `h_in 2^m ≤ n`, the window bounds of `schatten_win` on each
interval, box and orientation (`doublingIndex_eq`: the boxes there are those of `𝒦(h_in 2^m)`), the decay
`ξ(d_m)/ξ(d_{m+1}) ≤ 2^{-3|k|/2} ≤ c_f` over a complete interval (`integral_dTime` and the rate of Lemma 8.18), and the errors
`K ∫ h² + 2x ≤ 16⁻⁶/32` up to the exit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **The Schatten test of one family and one multi-index in the continuation persists.** -/
theorem schatten_cont_pair (hSI : QD.SchattenInequalities.Stmt) {C : ℝ} (hWin : SchattenWinBound C) {cstar a b ε₂₀ : ℝ} {Cq : ℕ → ℝ} {CS Cw : ℝ}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {L₀ : ℝ} (hCq : ∀ q, 0 < Cq q) (hCS : 0 ≤ CS)
    (hSB : SchattenAtBound cstar a b ε₂₀ C Cq CS Cw qpol qstar Cd further L₀)
    {ν₀ L ε₂ δ : ℝ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {M : ℕ} {E η s₀ : ℝ} {sIn sFin : ℝ≥0} {cont : Bool}
    {J : ℝ} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : Ω → Λ → ℂ} {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}
    (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 10 ^ 16) (hL : L₀ ≤ L) (hL2 : 2 ≤ L) (hε2 : 0 < ε₂) (hε2' : ε₂ ≤ ε₂₀) (hM : 1 ≤ M)
    (hn : 1 ≤ n) (hc : cont = true) :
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
    32 * 16 ^ 6 * (4 * CS * (10 ^ 9 : ℕ) / 3 + 2) ≤ (multiIndexAbs k : ℝ) →
    CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) * (2 * R) ≤ 1 / (64 * 16 ^ 6) →
    ∀ {V x : ℝ}, 0 < V → 0 < x → 16 * V ≤ x ^ 2 →
    2 * (CQ * (M : ℝ)⁻¹ * R ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) * R ≤ V → 2 * x ≤ 1 / (64 * 16 ^ 6) →
    ∀ {w : ℝ≥0}, sIn < w → ∀ {mc : ℕ}, ⌊Real.logb 2 n⌋₊ ≤ mc →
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
  intro S z R G₀ G ok hS hset hcs hjs hP1 hP3 hstart A hA ωo hok₁ F k CQ hCQ hkbig hbud V x hV0 hx0 hxV hVb hx2 w hw mc
    hmc Q hwQ
  subst hc
  obtain ⟨hsys, h100⟩ := hcs rfl
  obtain ⟨-, -, -, c4, -, c6, -, c8⟩ := hsys ωo
  subst c4
  have hL0 : 0 < L := by linarith
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  obtain ⟨hlogR, hLh, -⟩ := okAt_facts hok₁
  obtain ⟨hFv, hk1, -⟩ := hwQ sIn hw
  have hk1'' : 1 ≤ multiIndexAbs k := by
    rw [hk1 rfl]
    rcases hFv with rfl | ⟨-, F', hF', rfl⟩
    · exact c6
    · exact c6.trans (c8 F' hF').1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : Real.log n ≤ R := by
    refine le_trans (Real.log_le_log hn0 ?_) hlogR
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  by_cases hsIF : sIn < sFin
  swap
  · have : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ∃ Λ', BoxAt true Λ n η t sIn sFin Λ' ∧ ¬ SchattenK (3 / 4) (if true = true then
          M4.fCont (heightLength (1 - t) η) else M4.fJump L) (heightLength (1 - t) η)
          (if true = true then 10 ^ 9 else qpol) S (g₀ ω) (famGamma true L J Cd η qstar F t) k (G t ω) Λ'} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨-, t, ht1, ht2, -⟩ := hω
      have h1 : (t : ℝ) ≤ sFin := ht2.trans QD.Lib.RegularStop.exitTime_le
      have h2 : (sIn : ℝ) < t := ht1
      exact hsIF (by exact_mod_cast h2.trans_le h1)
    rw [this, measure_empty]
    exact zero_le
  have hsIF' : (sIn : ℝ) < sFin := hsIF
  have hpos : 0 < 1 - (sFin : ℝ) + η := hS.pos_of_le le_rfl
  set hIn := heightLength (1 - (sIn : ℝ)) η with hhIn
  set hFin := heightLength (1 - (sFin : ℝ)) η with hhFin
  have h0 : 0 < hIn := hIn_pos hsIF' hpos
  have h1In : 1 ≤ hIn := by linarith
  set mlast := min (mLast hIn hFin) ⌊Real.logb 2 (n / hIn)⌋₊ with hmlast
  set dN : ℕ → ℝ≥0 := fun m => (dTime η hIn m).toNNReal with hdN
  set eN : ℕ → ℝ≥0 := fun m => (eEnd η hIn hFin sFin m).toNNReal with heN
  have hd : ∀ m, (dN m : ℝ) = dTime η hIn m := fun m =>
    Real.coe_toNNReal _ ((NNReal.coe_nonneg sIn).trans (sIn_le_dTime hsIF' hpos m))
  have he : ∀ m, (eN m : ℝ) = eEnd η hIn hFin sFin m := fun m => Real.coe_toNNReal _ (by
    unfold eEnd
    split_ifs
    · exact (NNReal.coe_nonneg sIn).trans (sIn_le_dTime hsIF' hpos _)
    · exact NNReal.coe_nonneg sFin)
  have hmL : ∀ m ≤ mlast, m ≤ mLast hIn hFin := fun m hm => hm.trans (min_le_left _ _)
  have hdIn : ∀ m, sIn ≤ dN m := fun m => by
    rw [← NNReal.coe_le_coe, hd]
    exact sIn_le_dTime hsIF' hpos m
  have heF : ∀ m, eN m ≤ sFin := fun m => by
    rw [← NNReal.coe_le_coe, he]
    exact eEnd_le_sFin hsIF' hpos m
  have hd0 : dN 0 = sIn := by
    ext
    rw [hd]
    exact dTime_zero hsIF' hpos
  obtain ⟨hξ0, hξm, hrate⟩ := schatten_xi hSB hL hL2 hε2 hε2' hM hn hset hcs hjs hP1 hS.hsIF hok₁ hFv hk1
    (fun h => absurd h (by decide))
  have hcf : schattenCf CS (if true = true then 10 ^ 9 else qpol) (multiIndexAbs k) ≤ 1 / (32 * 16 ^ 6) :=
    schattenCf_le hCS (by simpa using hkbig)
  have hcf0 := schattenCf_nonneg hCS (if true = true then 10 ^ 9 else qpol) (multiIndexAbs k)
  have hq : 1 ≤ (if true = true then 10 ^ 9 else qpol) := by simp
  set K := CQ * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) with hK
  have hK0 : 0 ≤ K := by
    have := (hCq (famOrd qstar F)).le.trans hCQ
    positivity
  set ξe : ℝ → ℝ := fun u => famGamma true L J Cd η qstar F u (multiIndexAbs k) ^ 2 *
    (if true = true then M4.fCont (heightLength (1 - u) η) else M4.fJump L) ^ 2 * heightLength (1 - u) η ^ 4 with hξe
  refine (measure_mono ?_).trans ((schatten_cont_good hSI hS.hcube hn (Ω := Ω) (P := P) (A := A)
    (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (S := S) (g₀ := g₀) (G := G) hq (k := k) (ξ := ξe)
    (ff := fun u => if true = true then M4.fCont (heightLength (1 - u) η) else M4.fJump L)
    (hf := fun u => heightLength (1 - u) η) (γ := famGamma true L J Cd η qstar F)
    (cf := schattenCf CS (if true = true then 10 ^ 9 else qpol) (multiIndexAbs k)) (o := 1 / (32 * 16 ^ 6)) h0
    (mlast := mlast) (dN := dN) (eN := eN)
    (err := fun m t => K * (∫ s in (dN m : ℝ)..t, heightLength (1 - s) η ^ 2) + 2 * x)
    (ε' := ((0 + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) * P A)
    ?_ ?_ ?_ ?_ ?_ ?_ hcf0 ?_ ?_ ?_ ?_ ?_).trans ?_)
  · -- the event lies in the event of `schatten_cont_good`
    rintro ω ⟨hωA, t, ht1, ht2, -, -, Λ', hb, hbad⟩
    have htF : (t : ℝ) ≤ sFin := ht2.trans QD.Lib.RegularStop.exitTime_le
    have ht1' : (sIn : ℝ) < t := ht1
    obtain ⟨hmL', hdt, hte, hst⟩ := mem_doubling' hsIF' hpos ht1'.le htF
    have htp : 0 < 1 - (t : ℝ) + η := hS.pos_of_le htF
    have hhn : heightLength (1 - (t : ℝ)) η ≤ n := heightLength_le_of_forall_lt hn0 ht1' htp
      fun s hs1 hs2 => (okAt_facts (QD.Lib.RegularStop.ok_of_lt_exitTime hs1 (lt_of_lt_of_le hs2 ht2))).2.2
    have hht : 0 < heightLength (1 - (t : ℝ)) η := by
      unfold heightLength
      exact Real.rpow_pos_of_pos htp _
    have hcut := doublingIndex_le_cut (hFin := hFin) h0 hht hhn
    simp only [BoxAt, ↓reduceIte] at hb
    rw [hst] at hb
    refine ⟨hωA, M4.doublingIndex hIn hFin (heightLength (1 - (t : ℝ)) η), le_min hmL' hcut, t, ?_, ?_, ht2, Λ', ?_,
      hbad⟩
    rotate_left 2
    · classical
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hb.1, hb⟩
    · rw [← NNReal.coe_le_coe, hd]
      exact hdt
    · rw [← NNReal.coe_le_coe, he]
      exact hte
  · intro m hm
    rw [← NNReal.coe_le_coe, hd, he]
    exact dTime_le_eEnd hsIF' hpos (hmL m hm)
  · intro m hm
    ext
    rw [he, hd]
    exact eEnd_of_lt (lt_of_lt_of_le hm (min_le_left _ _))
  · intro m _ u h1 h2
    exact hξ0 u (NNReal.coe_le_coe.2 ((hdIn m).trans h1)) (NNReal.coe_le_coe.2 (h2.trans (heF m)))
  · intro m _ u u' h1 h2 h3
    exact hξm u u' (NNReal.coe_le_coe.2 ((hdIn m).trans h1)) (NNReal.coe_le_coe.2 h2)
      (NNReal.coe_le_coe.2 (h3.trans (heF m)))
  · intro m _ u _ h2
    have hu : 0 < heightLength (1 - (u : ℝ)) η := by
      unfold heightLength
      exact Real.rpow_pos_of_pos (hS.pos_of_le (NNReal.coe_le_coe.2 (h2.trans (heF m)))) _
    simp only [hξe, ↓reduceIte]
    refine ⟨by ring, ?_⟩
    unfold M4.fCont
    exact mul_pos (Real.rpow_pos_of_pos hu _) (pow_pos hu 2)
  · intro m hm
    have hm1 : m + 1 ≤ mLast hIn hFin := (Nat.succ_le_of_lt hm).trans (min_le_left _ _)
    have hdm := sIn_le_dTime hsIF' hpos m
    have hdm1 := dTime_le_sFin' hsIF' hpos hm1
    have hmono := dTime_mono hsIF' hpos (Nat.le_succ m)
    have hr : 3 / 4 * (multiIndexAbs k : ℝ) * (2 * Real.log 2) ≤
        Real.log (ξe (dTime η hIn (m + 1))) - Real.log (ξe (dTime η hIn m)) := by
      have := hrate _ _ hdm hmono hdm1
      simp only [↓reduceIte] at this
      rwa [intervalIntegral.integral_const_mul, integral_dTime hsIF' hpos m] at this
    have hp1 : 0 < ξe (dTime η hIn m) := hξ0 _ hdm (hmono.trans hdm1)
    have hp2 : 0 < ξe (dTime η hIn (m + 1)) := hξ0 _ (hdm.trans hmono) hdm1
    rw [hd, hd]
    have hex : ξe (dTime η hIn m) / ξe (dTime η hIn (m + 1)) =
        Real.exp (Real.log (ξe (dTime η hIn m)) - Real.log (ξe (dTime η hIn (m + 1)))) := by
      rw [Real.exp_sub, Real.exp_log hp1, Real.exp_log hp2]
    rw [hex]
    calc Real.exp (Real.log (ξe (dTime η hIn m)) - Real.log (ξe (dTime η hIn (m + 1)))) ≤
        Real.exp (-(3 / 4 * (multiIndexAbs k : ℝ) * (2 * Real.log 2))) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        unfold schattenCf
        have : 0 ≤ CS * ((if true = true then 10 ^ 9 else qpol : ℕ) : ℝ) / (3 / 4 * (multiIndexAbs k : ℝ)) := by
          positivity
        linarith
  · linarith
  · linarith
  · -- the windows
    intro m hm Λ' hΛ' adj
    have hΛ'm : M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ' := by
      classical
      exact (Finset.mem_filter.1 hΛ').2
    have hbox : ∀ t : ℝ≥0, dN m ≤ t → t < eN m → BoxAt true Λ n η t sIn sFin Λ' := by
      intro t h1 h2
      have h1' : dTime η hIn m ≤ t := by rw [← hd]; exact_mod_cast h1
      have h2' : (t : ℝ) < eEnd η hIn hFin sFin m := by rw [← he]; exact_mod_cast h2
      simp only [BoxAt, ↓reduceIte]
      unfold M4.doublingStart
      rw [doublingIndex_eq hsIF' hpos (hmL m hm) h1' h2']
      exact hΛ'm
    rcases lt_or_ge (dN m) (eN m) with hlt | hge
    · have hW := hWin hCq hCS hSB hν0 hν1 hL hL2 hε2 hε2' hM hn hS hset hcs hjs hP1 hA hok₁ hFv hk1 hk1'' hCQ
        (hdIn m) hlt (heF m) (fun _ _ h => absurd h (by decide)) hbox adj hV0 hx0 hxV hVb
      refine (measure_mono ?_).trans (hW.trans (le_of_eq ?_))
      · rintro ω ⟨hωA, t, h1, h2, h3, hlt'⟩
        refine ⟨hωA, t, h1, h2, h3, ?_⟩
        simp only [Finset.filter_empty, Finset.card_empty, Finset.sum_empty, Nat.cast_zero, zero_add, mul_one,
          add_zero]
        exact hlt'
      · simp
    · refine (measure_mono (t := ∅) ?_).trans (by simp)
      rintro ω ⟨-, t, h1, h2, -, hlt'⟩
      have ht : t = dN m := le_antisymm (h2.trans hge) h1
      subst ht
      have hp : 0 < ξe (dN m) := hξ0 _ (NNReal.coe_le_coe.2 (hdIn m)) (NNReal.coe_le_coe.2 (h2.trans (heF m)))
      simp only [div_self hp.ne', intervalIntegral.integral_same, sub_self, mul_zero, one_mul, add_zero,
        zero_add] at hlt'
      linarith
  · -- the start
    intro ω Λ' hΛ'
    have hΛ'0 : M4.IsContinuationBox Λ n (hIn * 2 ^ 0) Λ' := by
      classical
      exact (Finset.mem_filter.1 hΛ').2
    rw [hd0]
    exact schattenK_of_testPart (hstart ω) F hFv k hk1 (fun h => absurd h (by decide)) Λ' (by
      simp only [BoxAt, ↓reduceIte]
      rw [doublingStart_self h0]
      exact hΛ'0)
  · -- the errors
    intro ω m _ t h1 _ h3
    have hdm : (sIn : ℝ) ≤ dN m := NNReal.coe_le_coe.2 (hdIn m)
    have hI : (∫ s in (dN m : ℝ)..t, heightLength (1 - s) η ^ 2) ≤ 2 * R := by
      have htF : (t : ℝ) ≤ sFin := h3.trans QD.Lib.RegularStop.exitTime_le
      have hdt : (dN m : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
      rcases eq_or_lt_of_le (hdm.trans hdt) with heq | hlt
      · have : (dN m : ℝ) = t := le_antisymm hdt (heq ▸ hdm)
        rw [this, intervalIntegral.integral_same]
        linarith
      · have hsplit := intervalIntegral.integral_interval_sub_left (hS.intervalIntegrable_hsq (hdm.trans hdt) htF)
          (hS.intervalIntegrable_hsq hdm ((hdt.trans htF)))
        have hnn : 0 ≤ ∫ s in (sIn : ℝ)..(dN m : ℝ), heightLength (1 - s) η ^ 2 :=
          intervalIntegral.integral_nonneg hdm fun _ _ => sq_nonneg _
        have hex := integral_hsq_le_exit hn0 (fun s hs => (okAt_facts hs).2.2) hlt h3 (hS.pos_of_le htF) h1In
        linarith
    have := mul_le_mul_of_nonneg_left hI hK0
    have hK2 : K * (2 * R) ≤ 1 / (64 * 16 ^ 6) := hbud
    linarith
  · -- the count
    have hBx : ∀ m, (@Finset.filter _ (fun Λ' => M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ') (Classical.decPred _)
        Λ.powerset).card ≤ Λ.card := fun m => card_boxes_le Λ n (hIn * 2 ^ m)
    have hml : mlast ≤ mc := by
      refine (min_le_right _ _).trans ((Nat.floor_le_floor ?_).trans hmc)
      exact Real.logb_le_logb_of_le one_lt_two (div_pos hn0 h0) (div_le_self hn0.le h1In)
    have hsum : (∑ m ∈ Finset.range (mlast + 1), 2 * (@Finset.filter _
        (fun Λ' => M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ') (Classical.decPred _) Λ.powerset).card) * 2 ≤
        8 * Λ.card * (mc + 1) * ((∅ : Finset ℝ≥0).card + 1) := by
      have h1 : (∑ m ∈ Finset.range (mlast + 1), 2 * (@Finset.filter _
          (fun Λ' => M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ') (Classical.decPred _) Λ.powerset).card) ≤
          ∑ _m ∈ Finset.range (mlast + 1), 2 * Λ.card := Finset.sum_le_sum fun m _ => by
        have := hBx m
        omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      rw [Finset.card_empty]
      nlinarith
    calc _ = (((∑ m ∈ Finset.range (mlast + 1), 2 * (@Finset.filter _
          (fun Λ' => M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ') (Classical.decPred _) Λ.powerset).card) * 2 : ℕ) :
            ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
          push_cast
          ring
      _ ≤ _ := by gcongr


end QD.Persist
