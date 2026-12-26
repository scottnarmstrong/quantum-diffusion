module

public import QD.Proofs.Persist.FourthChain
public import QD.Proofs.Persist.NetTests
public import QD.Proofs.Persist.Exit

/-!
# Persistence: the fourth-power test at all unit vectors up to the exit

Proposition 8.11 (Step 4). For each orientation, site and point `w` of a fixed net,
`QD.Persist.Setup.fourth_chain` bounds the normalized test `Y` along the whole window; on the complement of these
`2 |Λ| |N|` events, with the start `Y_{s_in} ≤ 1/8` (the tests at `s_in` with `1/8`), the jumps `≤ 1/8` ((P3), absent for the
continuation) and the integrated error and martingale terms `≤ 1/8`, `Y_t ≤ 3/8` at the net points for `s_in < t ≤ s_ex`
("`Y_{s'} ≤ 1/8 + 1/16 + L^{-0.00001} + 2L^{-0.000005} + 1/8 ≤ 3/8`"), and `QD.Persist.net_fourth` passes to all unit vectors:
`(10/9)⁴ · 3/8 ≤ 3/4`. The form `U` of `net_fourth` is `U(ψ)` for the continuation and `1` with jumps; its bounds come from
(8.3) at `s_in` (`QD.Persist.quad_net_hyps`), which holds since `s_in < t ≤ s_ex`.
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

/-- The fourth-power threshold `𝗐(U)`: `h_d U²` for the continuation, `L^{-0.08} h²` with jumps. -/
@[expose] noncomputable def fourthThr (cont : Bool) (L hd h U : ℝ) : ℝ :=
  if cont then M4.wCont hd U else M4.wJump L h

/-- The fourth-power part of the tests at one time, right sides multiplied by `θ`, with threshold `thr (U(ψ))`. -/
@[expose] def FourthAll (θ : ℝ) (thr : ℝ → ℝ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
    M4.FourthPowerTest θ (thr (M4.testU G₀ x₀ ψ)) G' x₀ ψ

lemma testU_eq_quadRe (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) :
    M4.testU G₀ x₀ ψ = quadRe (matImPart (block G₀ x₀ x₀)) ψ := by
  rw [quadRe_def]; rfl

lemma isUnitVec_iff_norm (ψ : Fin M → ℂ) :
    M3.IsUnitVec ψ ↔ ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin M))‖ = 1 := by
  rw [M3.IsUnitVec, ← norm_sq_toLp]
  constructor
  · intro h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · intro h
    rw [h, one_pow]

lemma columnWeight_oriL (adj : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (y : Λ) :
    M3.columnWeight (Matrix.of (oriL adj G)) x₀ ψ y = M3.columnWeight (if adj then Gᴴ else G) x₀ ψ y := by
  rw [oriL_apply, Equiv.apply_symm_apply]

/-- Where `U ≠ 0`, the threshold is `c_n ξ`. -/
lemma fourthThr_eq (cont : Bool) {L hd h U : ℝ} (hU : U ≠ 0) :
    fourthThr cont L hd h U = fourthCn cont U * fourthXi cont L hd h := by
  cases cont
  · simp [fourthThr, fourthCn_false, fourthXi_false]
  · simp [fourthThr, fourthCn_true hU, fourthXi_true, M4.wCont, mul_comm]

/-- **From the net points to all unit vectors**, at one time, for one matrix and site: `≤ 3/8 c_n ξ` at the net points gives
the fourth-power test with `3/4`. -/
lemma fourth_net_step (hnets : QD.M2NetsClaim.Stmt) {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N) (cont : Bool) {L hd hh : ℝ}
    (hξ : 0 < fourthXi cont L hd hh) {G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (x₀ : Λ)
    (hlo : (matImPart (block G₀ x₀ x₀) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x₀ x₀)).PosSemidef)
    (hnet : ∀ w ∈ N, ∑ y, M3.columnWeight G' x₀ w.ofLp y ^ 2 ≤
      3 / 8 * (fourthCn cont (M4.testU G₀ x₀ w.ofLp) * fourthXi cont L hd hh)) :
    ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      M4.FourthPowerTest (3 / 4) (fourthThr cont L hd hh (M4.testU G₀ x₀ ψ)) G' x₀ ψ := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hUlo, hUhi, hUd⟩ := quad_net_hyps hR0 hlo hhi
  let Uf : EuclideanSpace ℂ (Fin M) → ℝ := fun w => if cont then M4.testU G₀ x₀ w.ofLp else 1
  have hUlo' : ∀ ψ : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → R⁻¹ ≤ Uf ψ := by
    intro ψ hψ
    cases cont
    · exact inv_le_one_of_one_le₀ hR
    · simp only [Uf, ↓reduceIte, testU_eq_quadRe]
      exact hUlo ψ hψ
  have hUhi' : ∀ ψ : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → Uf ψ ≤ R := by
    intro ψ hψ
    cases cont
    · exact hR
    · simp only [Uf, ↓reduceIte, testU_eq_quadRe]
      exact hUhi ψ hψ
  have hUd' : ∀ ψ w : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → ‖w‖ = 1 → ‖ψ - w‖ ≤ 1 →
      Uf w - Uf ψ ≤ 3 * R * ‖ψ - w‖ := by
    intro ψ w hψ hw hd
    cases cont
    · simp only [Uf, Bool.false_eq_true, ↓reduceIte, sub_self]
      positivity
    · simp only [Uf, ↓reduceIte, testU_eq_quadRe]
      exact hUd ψ w hψ hw hd
  have hUpos : ∀ w : EuclideanSpace ℂ (Fin M), ‖w‖ = 1 → 0 < M4.testU G₀ x₀ w.ofLp := fun w hw => by
    rw [testU_eq_quadRe]
    exact lt_of_lt_of_le (inv_pos.2 hR0) (hUlo w hw)
  have hcn : ∀ w : EuclideanSpace ℂ (Fin M), ‖w‖ = 1 → fourthCn cont (M4.testU G₀ x₀ w.ofLp) = Uf w ^ 2 := by
    intro w hw
    cases cont
    · simp [fourthCn_false, Uf]
    · simp [fourthCn_true (hUpos w hw).ne', Uf]
  have hmain := net_fourth hnets hR hε0 hε hN hUlo' hUhi' hUd' G' x₀ (c := 3 / 8 * fourthXi cont L hd hh)
    (by positivity) (fun w hw => by
      have h1 := hnet w hw
      rw [hcn w (hN.1 w hw)] at h1
      linarith)
  intro ψ hψ
  have hψ' := (isUnitVec_iff_norm ψ).1 hψ
  have h1 := hmain _ hψ'
  have hthr : fourthThr cont L hd hh (M4.testU G₀ x₀ ψ) = fourthXi cont L hd hh * Uf (WithLp.toLp 2 ψ) ^ 2 := by
    cases cont
    · simp [fourthThr, fourthXi_false, Uf]
    · simp [fourthThr, fourthXi_true, Uf, M4.wCont]
  unfold M4.FourthPowerTest
  rw [hthr]
  have hU2 : 0 ≤ Uf (WithLp.toLp 2 ψ) ^ 2 := sq_nonneg _
  have hc : (10 / 9 : ℝ) ^ 4 * (3 / 8) ≤ 3 / 4 := by norm_num
  calc ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ (10 / 9) ^ 4 * (3 / 8 * fourthXi cont L hd hh) * Uf (WithLp.toLp 2 ψ) ^ 2 := h1
    _ = ((10 / 9) ^ 4 * (3 / 8)) * (fourthXi cont L hd hh * Uf (WithLp.toLp 2 ψ) ^ 2) := by ring
    _ ≤ 3 / 4 * (fourthXi cont L hd hh * Uf (WithLp.toLp 2 ψ) ^ 2) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hξ.le hU2)

/-- **The fourth-power test persists**: outside `2 |Λ| |N|` events of conditional probability
`(|T| + 1) · 2 exp(-x²/(16V))` each, the fourth-power part of the tests holds with `3/4` at every `t ∈ (s_in, s_ex]`. -/
theorem Setup.fourth_good (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) (hsIF : sIn < sFin) (hnets : QD.M2NetsClaim.Stmt) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε * R ^ 2 ≤ 1 / 100) (hR1 : 1 ≤ R) {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N)
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {B Bv v : ℝ → ℝ} {K V x : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let ξ : ℝ → ℝ := fun u => fourthXi cont L (hdf u) (hf u)
    let Y : Bool → Λ → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x₀ ψ t ω =>
      (∑ y, M3.columnWeight (Matrix.of (oriL adj (G t ω))) x₀ ψ y ^ 2) /
        (fourthCn cont (M4.testU (G₀ ω) x₀ ψ) * ξ t)
    let Ypre : Bool → Λ → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x₀ ψ t ω =>
      (∑ y, M3.columnWeight (Matrix.of (oriL adj (Gpre t ω))) x₀ ψ y ^ 2) /
        (fourthCn cont (M4.testU (G₀ ω) x₀ ψ) * ξ t)
    (∀ x₀ : Λ, ∀ ψ ∈ N, Measurable[ℱ sIn] fun ω => M4.testU (G₀ ω) x₀ ψ.ofLp) →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ sFin → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ sFin → ξ u ≤ ξ u') →
    -- Lemma 8.17 where the bounds hold (`QD.Persist.fourth_ok`), at the net points
    (∀ (adj : Bool) (x₀ : Λ), ∀ ψ ∈ N, ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t →
      let Ξ : ℝ → ℝ := fun u => if cont then M4.wCont (hdf u) (M4.testU (G₀ ω) x₀ ψ.ofLp) else M4.wJump L (hf u)
      let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Fin M → ℂ) → ℝ := fun q =>
        ∑ y, M3.columnWeight (Matrix.of q.1) x₀ q.2 y ^ 2
      (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 8 * hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 8 * hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, ψ.ofLp)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, ψ.ofLp)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, ψ.ofLp)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → B u ≤ 1 / 16 * (3 / 8 * hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume sIn sFin → (∀ s ∈ Icc (sIn : ℝ) sFin, 0 ≤ v s) → ∫ s in (sIn : ℝ)..sFin, v s ≤ V →
    -- the start (the tests at `s_in` with `1/8`), the jumps ((P3)) and the error terms
    (∀ ω, ok ω sIn → FourthAll (1 / 8) (fourthThr cont L (hdf sIn) (hf sIn)) (G₀ ω) (G sIn ω)) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → ∀ (adj : Bool) (x₀ : Λ), ∀ ψ ∈ N,
      ∑ u ∈ T with u ≤ t, |Y adj x₀ ψ.ofLp u ω - Ypre adj x₀ ψ.ofLp u ω| ≤ 1 / 8) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) →
      K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x * (T.card + 1) ≤ 1 / 8) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ¬ FourthAll (3 / 4) (fourthThr cont L (hdf t) (hf t)) (G₀ ω) (G t ω)}) ≤
      ((2 * Fintype.card Λ * N.card : ℕ) : ℝ≥0∞) *
        (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A) := by
  intro S z hf hdf G₀ G Gpre ok ξ Y Ypre hU hξ0 hξ hF hK hBv hvi hv0 hV hstart hjump hint
  classical
  let I : Finset (Bool × Λ × EuclideanSpace ℂ (Fin M)) := Finset.univ ×ˢ (Finset.univ ×ˢ N)
  let Eb : Bool × Λ × EuclideanSpace ℂ (Fin M) → Set Ω := fun i => {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧
      (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
      ξ sIn / ξ t * Y i.1 i.2.1 i.2.2.ofLp sIn ω + 1 / 16 * (1 - ξ sIn / ξ t) +
        (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x * (T.card + 1) +
          ∑ u ∈ T with u ≤ t, |Y i.1 i.2.1 i.2.2.ofLp u ω - Ypre i.1 i.2.1 i.2.2.ofLp u ω|) <
        Y i.1 i.2.1 i.2.2.ofLp t ω}
  have hE : ∀ i ∈ I, P (A ∩ Eb i) ≤
      ((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
    rintro ⟨adj, x₀, ψ⟩ hi
    have hψ : ψ ∈ N := (Finset.mem_product.1 (Finset.mem_product.1 hi).2).2
    exact hS.fourth_chain hsIF adj x₀ ψ.ofLp hA hK0 hV0 hx0 hx (hU x₀ ψ hψ) hξ0 hξ (hF adj x₀ ψ hψ) hK hBv hvi hv0 hV
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
      ¬ FourthAll (3 / 4) (fourthThr cont L (hdf t) (hf t)) (G₀ ω) (G t ω)} ⊆ ⋃ i ∈ I, A ∩ Eb i := by
    rintro ω ⟨hωA, t, ht1, ht2, hbad⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hgood : ∀ i ∈ I, ω ∉ Eb i := fun i hi hω => hnot i hi ⟨hωA, hω⟩
    apply hbad
    have htF : (t : ℝ) ≤ sFin := ht2.trans QD.Lib.RegularStop.exitTime_le
    have htF' : t ≤ sFin := NNReal.coe_le_coe.1 htF
    have hok : ok ω sIn := QD.Lib.RegularStop.ok_of_lt_exitTime le_rfl (lt_of_lt_of_le (NNReal.coe_lt_coe.2 ht1) ht2)
    have hbasic := hok.2.1.2.2
    have hξs : 0 < ξ sIn := hξ0 sIn le_rfl hsIF.le
    have hξt : 0 < ξ t := hξ0 t ht1.le htF'
    have hρ1 : ξ sIn / ξ t ≤ 1 := (div_le_one hξt).2 (hξ sIn t le_rfl ht1.le htF')
    have hρ0 : 0 ≤ ξ sIn / ξ t := (div_pos hξs hξt).le
    have hR0 : 0 < R := by linarith
    have key : ∀ (adj : Bool) (x₀ : Λ), ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
        M4.FourthPowerTest (3 / 4) (fourthThr cont L (hdf t) (hf t) (M4.testU (G₀ ω) x₀ ψ))
          (if adj then (G t ω)ᴴ else G t ω) x₀ ψ := by
      intro adj x₀
      obtain ⟨hlo, hhi, -⟩ := hbasic x₀
      refine fourth_net_step hnets hR1 hε0 hε hN cont hξt x₀ hlo hhi fun w hw => ?_
      have hUw : 0 < M4.testU (G₀ ω) x₀ w.ofLp := by
        rw [testU_eq_quadRe]
        exact lt_of_lt_of_le (inv_pos.2 hR0) ((quad_net_hyps hR0 hlo hhi).1 w (hN.1 w hw))
      have hcn := fourthCn_pos cont (M4.testU (G₀ ω) x₀ w.ofLp)
      have hi : (adj, x₀, w) ∈ I := Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _, hw⟩⟩
      have hng := hgood _ hi
      simp only [Eb, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hng
      have hYt := hng t ht1.le htF' ht2
      -- the start
      have hY0 : Y adj x₀ w.ofLp sIn ω ≤ 1 / 8 := by
        have h0 := hstart ω hok (if adj then (G sIn ω)ᴴ else G sIn ω) (by cases adj <;> simp) x₀ w.ofLp
          ((isUnitVec_iff_norm _).2 (by simpa using hN.1 w hw))
        unfold M4.FourthPowerTest at h0
        rw [fourthThr_eq cont hUw.ne'] at h0
        simp only [Y, columnWeight_oriL]
        rw [div_le_iff₀ (mul_pos hcn hξs)]
        exact h0
      have hJ := hjump ω t ht1 ht2 adj x₀ w hw
      have hI := hint ω t ht1 ht2
      have hYt' : Y adj x₀ w.ofLp t ω ≤ 3 / 8 := by
        have h1 : ξ sIn / ξ t * Y adj x₀ w.ofLp sIn ω ≤ ξ sIn / ξ t * (1 / 8) :=
          mul_le_mul_of_nonneg_left hY0 hρ0
        nlinarith
      simp only [Y, columnWeight_oriL] at hYt'
      rw [div_le_iff₀ (mul_pos hcn hξt)] at hYt'
      exact hYt'
    intro G' hG' x₀ ψ hψ
    rcases hG' with rfl | hG'
    · exact key false x₀ ψ hψ
    · rw [Set.mem_singleton_iff] at hG'
      subst hG'
      exact key true x₀ ψ hψ
  have hcard : I.card = 2 * Fintype.card Λ * N.card := by
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring
  calc P (A ∩ _) ≤ P (⋃ i ∈ I, A ∩ Eb i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (A ∩ Eb i) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A :=
      Finset.sum_le_sum hE
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end QD.Persist
