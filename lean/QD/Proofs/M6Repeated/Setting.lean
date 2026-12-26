module

public import QD.Proofs.M6Repeated.Assemble

/-!
# Lemma 10.6: the bound for one choice of the data

`setting_bound`: with the final time `T` (`final_time`), the number `K` of doubling intervals (`M6TraceClaim`), the forcing runs
for
`l = false, true` (`run_bound`) and, outside their events and a null set, both clauses (`goodAt_of`); the union bound
(`union_count`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Repeated

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The smallness `4C²/c · M^{-0.49} < 1` for all large `M`. -/
lemma small_eventually (C c : ℝ) : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1 := by
  have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.49 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (4 * C ^ 2 / c)
  rw [mul_zero] at h
  exact Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))

/-- The final constants: `ε ≤ C_fin M^{-0.52}(1 + log M)` and the repeated parameter. -/
lemma final_const {Cf Cpw : ℝ} (hM : 1 ≤ M) (hCf : 0 ≤ Cf) (hCpw : 0 ≤ Cpw) :
    Cf * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) ≤
        (8 + Cf + Cpw * (Cf + 1)) * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) ∧
      Cpw * (Cf * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) ≤
        (8 + Cf + Cpw * (Cf + 1)) * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hMr]
  have hP : 0 ≤ (M : ℝ) ^ (-0.52 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h98 : (M : ℝ) ^ (-0.98 : ℝ) ≤ (M : ℝ) ^ (-0.52 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMr (by norm_num)
  have hPL : 0 ≤ (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) := mul_nonneg hP hL
  constructor
  · have h : Cf ≤ 8 + Cf + Cpw * (Cf + 1) := by nlinarith
    calc Cf * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) = Cf * ((M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M)) := by ring
      _ ≤ (8 + Cf + Cpw * (Cf + 1)) * ((M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M)) := mul_le_mul_of_nonneg_right h hPL
      _ = _ := by ring
  · have h1 : (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M) ≤ (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) :=
      mul_le_mul_of_nonneg_right h98 hL
    have h2 : Cpw * (Cf * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) ≤
        Cpw * ((Cf + 1) * ((M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCpw
    nlinarith

/-- The number `K = ⌊C_b(1 + log M)⌋₊ + 1` of doubling intervals reaches the final time. -/
lemma intervals_reach {η T H b Cb : ℝ} (hη : 0 ≤ η) (hTlt : T < 1 + η) (hTH : heightLength (1 - T) η ≤ H)
    (hHb : H ≤ (M : ℝ) ^ b)
    (hcount : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M)) :
    T ≤ (1 + η) * (1 - 4⁻¹ ^ (⌊Cb * (1 + Real.log M)⌋₊ + 1)) := by
  by_contra h
  have h1 := hcount _ ((height_two_pow hη hTlt h).trans (hTH.trans hHb))
  have h2 := Nat.lt_floor_add_one (Cb * (1 + Real.log M))
  push_cast at h1
  linarith

theorem setting_bound (hCont : QD.M2Continuation.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    {z m : ℂ} (hzre : z.re ∈ Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (hm1 : ‖m‖ ≤ 1)
    {H c C Cpr q CH Cpos Cmom Cop Cq Cb Cpw b : ℝ} (hHb : H ≤ (M : ℝ) ^ b) (hb : 0 < b)
    (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hc : 0 < c) (hC : 0 < C) (hCq : 0 < Cq) (hCb : 0 ≤ Cb) (hCpw : 0 ≤ Cpw)
    (hsmall : 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1) (hMC : 4 * (Cb + 1) ≤ M)
    (hcount : ∀ k : ℕ, heightLength 1 z.im * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M))
    (hpt : ∀ t, 0 ≤ t → t ≤ 1 → (z.im = 0 → t < 1) → heightLength (1 - t) z.im ≤ H →
      ∀ (v : CubeDirection Λ M → ℝ) g, OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m t v g →
      PointBounds (walkMatrix cd Λ) Cpr q Cq C c z t (input (walkMatrix cd Λ) v) g)
    (hok0 : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m 0 (0 : CubeDirection Λ M → ℝ) (fun _ => m))
    (hG0 : shiftedResolvent (input (walkMatrix cd Λ) (0 : CubeDirection Λ M → ℝ)) (walkMatrix cd Λ) 0 z (fun _ => m) =
      m • 1)
    (hpw : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + z.im → heightLength (1 - s) z.im ≤ (M : ℝ) ^ b →
      ∀ X : ℝ → Matrix Λ Λ ℂ, ContinuousOn X (Icc 0 s) → X 0 = m ^ 2 • 1 → ∀ ε : ℝ, 0 ≤ ε →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖X u x y - X 0 x y - ∫ v in (0 : ℝ)..u, (X v * cplx (walkMatrix cd Λ) * X v) x y‖ ≤
        ε * prof z.im Cpr q x y s) →
      (∀ u ∈ Icc 0 s, ∀ x y, ‖(X u - walkKernel (walkMatrix cd Λ) u m m) x y‖ ≤
        (M : ℝ) ^ (-0.49 : ℝ) * prof z.im Cpr q x y u) →
      ∀ x y, ‖(X s - walkKernel (walkMatrix cd Λ) s m m) x y‖ ≤
        Cpw * (ε + (M : ℝ) ^ (-0.98 : ℝ) * (1 + Real.log M)) * prof z.im Cpr q x y s)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W)
    (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hLive : ∀ ω s, Live s ω → ∀ u ≤ s, (u : ℝ) ≤ 1 ∧ (z.im = 0 → (u : ℝ) < 1) ∧ heightLength (1 - u) z.im ≤ H ∧
      OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m u (coords W u ω) (gp u ω)) :
    P {ω | ¬ ∀ s, Live s ω → GoodAt (walkMatrix cd Λ) z m W gp (fun x y =>
        (8 + (4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b)) + Cpw * ((4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b)) + 1)) *
          (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * prof z.im Cpr q x y s) s ω} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^
        (8 + (4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b)) + Cpw * ((4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b)) + 1)) *
        Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ)))) := by
  set Cf : ℝ := 4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b) with hCf
  have hM0 : 0 < M := hM
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hCf0 : 0 ≤ Cf := by positivity
  by_cases hst : heightLength 1 z.im ≤ H
  swap
  · have e : {ω | ¬ ∀ s, Live s ω → GoodAt (walkMatrix cd Λ) z m W gp (fun x y => (8 + Cf + Cpw * (Cf + 1)) *
        (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * prof z.im Cpr q x y s) s ω} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs => absurd ?_ hst
      have h1 := (hLive ω s hs 0 zero_le).2.2.1
      rwa [NNReal.coe_zero, sub_zero] at h1
    rw [e, measure_empty]
    exact zero_le
  have hH : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hst
  obtain ⟨hT0, hT1, hTb, hTη, hlenT, hle⟩ := final_time hη0 hH hst
  set T : ℝ := min 1 (1 + z.im - (H ^ 2)⁻¹) with hT
  set K : ℕ := ⌊Cb * (1 + Real.log M)⌋₊ + 1 with hK
  have hKT : T ≤ (1 + z.im) * (1 - 4⁻¹ ^ K) :=
    intervals_reach hη0 (by linarith) (hlenT T le_rfl).2 hHb hcount
  have hKle : (K : ℝ) ≤ (Cb + 1) * (1 + Real.log M) := count_le hCb hM
  have hpt' : ∀ t, 0 ≤ t → t ≤ T → ∀ (v : CubeDirection Λ M → ℝ) g,
      OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m t v g →
      PointBounds (walkMatrix cd Λ) Cpr q Cq C c z t (input (walkMatrix cd Λ) v) g := fun t ht0 htT =>
    hpt t ht0 (htT.trans hT1) (fun h0 => lt_of_le_of_lt htT (hTη h0)) (hlenT t htT).2
  set Live' : ℝ≥0 → Ω → Prop := fun s ω => ∀ u ≤ s, (u : ℝ) ≤ 1 ∧ (z.im = 0 → (u : ℝ) < 1) ∧
    heightLength (1 - u) z.im ≤ H ∧ OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m u (coords W u ω) (gp u ω)
    with hLive'
  have hsol : ∀ ω s, Live' s ω → (s : ℝ) ≤ T ∧ ∀ v ≤ s,
      OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m v (coords W v ω) (gp v ω) := fun ω s hs =>
    ⟨hle s (hs s le_rfl).1 (hs s le_rfl).2.1 (hs s le_rfl).2.2.1, fun v hv => (hs v hv).2.2.2⟩
  have hR := fun l => run_bound hCont hMax hTr hcs hcs' ha hab hb' hΛ cd hcd hdeg hM l hzre hη0 hη1 hm1 hT0 hT1 hTb
    hTη (fun t ht => (hlenT t ht).2) hKT hCpr hq hc hC hCq hsmall hpt' hok0 hW hW' gp Live' hsol
  have hW0 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0 :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hcard : Fintype.card Λ = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans ((add_le_add (hR false) (hR true)).trans ?_))
  · filter_upwards [hW0] with ω hω0 hbad
    rw [Set.mem_union]
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hf, ht⟩ := hcon
    simp only [Set.mem_ofPred_eq, not_not] at hf ht
    apply hbad
    intro s hs
    have hL := hLive ω s hs
    obtain ⟨hs1, hs1', hsH, -⟩ := hL s le_rfl
    have hsT := hle s hs1 hs1' hsH
    have hFG : ∀ cj : Bool, ∀ u ≤ s, ForcingGood (cplx (walkMatrix cd Λ))
        (fun v => pathX (walkMatrix cd Λ) z W gp cj v ω) u
        fun x y => Cf * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) * prof z.im Cpr q x y u := by
      intro cj u hu
      have hLu : Live' u ω := fun v hv => hL v (hv.trans hu)
      have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.2 hu).trans hsT
      have hb0 := (hlenT u huT).1
      have hFu : ForcingGood (cplx (walkMatrix cd Λ)) (fun v => pathX (walkMatrix cd Λ) z W gp cj v ω) u
          fun x y => (4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) +
            Cq * (Real.log 2 + 2 * Real.log (heightLength (1 - u) z.im)) / (M : ℝ) ^ 2) * prof z.im Cpr q x y u := by
        cases cj
        · exact hf u hLu
        · exact ht u hLu
      refine hFu.mono fun x y => mul_le_mul_of_nonneg_right ?_ (prof_pos hCpq hb0 x y).le
      exact forcing_const hM hCq.le hb (Real.rpow_pos_of_pos hb0 _) hKle ((hL u hu).2.2.1.trans hHb)
    have hok00 := (hL 0 zero_le).2.2.2
    rw [NNReal.coe_zero] at hok00
    refine goodAt_of hpw hCpq (by linarith) hs1 (hlenT s hsT).1 (hsH.trans hHb) (by positivity) hFG
      (path_zero hcd0 hdeg hM0 hm1 hη0 hT0 hT1 hTη hTb hc hsmall hω0 hok00 (hpt' 0 le_rfl hT0 _ _ hok00) hok0
        (hpt' 0 le_rfl hT0 _ _ hok0) hG0)
      (fun u hu x y => (hL u hu).2.2.2.2.2.2.2.2.1 x y) (final_const hM hCf0 hCpw).2 (final_const hM hCf0 hCpw).1
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : 8 ≤ 8 + Cf + Cpw * (Cf + 1) := by nlinarith
    have h := union_count n hM hMC hCb h8 hKle
    rw [hcard]
    push_cast at h ⊢
    linarith

end QD.M6Repeated
