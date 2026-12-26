module

public import QD.Proofs.Persist.PieceNorm
public import QD.Proofs.Persist.Smooth

/-!
# Persistence: the fourth-power test on one piece

Proposition 8.11 (Steps 1 and 2 for the fourth-power test). `QD.Persist.Setup.piece_norm` for
`φ(Z, ψ) = ∑ₓ pₓ²` (`QD.Persist.contDiff_fourthTest`), `c_f = 1/16`, the damping `r = (3/8) h²`, and the normalization
`Ξ = c_n ξ` of Lemma 8.17: with jumps `c_n = 1`, `ξ = 𝗐 = L^{-0.08} h²`; for the continuation `c_n = U(ψ)²` (random, known
at `a`), `ξ = h_d`. The bounds of Lemma 8.17 at the times at which the bounds hold are the hypothesis `hF` (in the form of
`QD.Persist.fourth_ok`, with the drift and bracket coefficients `B`, `Bv`); Step 1 ((8.31)) is the hypothesis
`B ≤ c_f (3/8) h² + K h²`, and the bracket coefficient is bounded by a deterministic `v` where `h ≤ n`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- The random factor of the fourth-power normalization: `U(ψ)²` for the continuation (`1` where `U(ψ) = 0`, which happens
at no path where the bounds hold), `1` with jumps. -/
noncomputable def fourthCn (cont : Bool) (U : ℝ) : ℝ :=
  if cont = true ∧ U ≠ 0 then U ^ 2 else 1

/-- The deterministic factor of the fourth-power normalization: `h_d` for the continuation, `L^{-0.08} h²` with jumps. -/
noncomputable def fourthXi (cont : Bool) (L hd h : ℝ) : ℝ :=
  if cont then hd else M4.wJump L h

lemma fourthCn_false (U : ℝ) : fourthCn false U = 1 := by
  unfold fourthCn; simp

lemma fourthCn_true {U : ℝ} (hU : U ≠ 0) : fourthCn true U = U ^ 2 := by
  unfold fourthCn; simp [hU]

lemma fourthXi_false (L hd h : ℝ) : fourthXi false L hd h = M4.wJump L h := by
  unfold fourthXi; simp

lemma fourthXi_true (L hd h : ℝ) : fourthXi true L hd h = hd := by
  unfold fourthXi; simp

lemma fourthCn_pos (cont : Bool) (U : ℝ) : 0 < fourthCn cont U := by
  unfold fourthCn
  split_ifs with h
  · exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h.2))
  · exact one_pos

/-- Where the threshold is positive, it is `c_n ξ`. -/
lemma threshold_eq (cont : Bool) {L hd h U : ℝ} (hpos : 0 < if cont then M4.wCont hd U else M4.wJump L h) :
    (if cont then M4.wCont hd U else M4.wJump L h) = fourthCn cont U * fourthXi cont L hd h := by
  cases cont
  · simp [fourthCn, fourthXi]
  · have hU : U ≠ 0 := by
      rintro rfl
      simp [M4.wCont] at hpos
    simp [fourthCn, fourthXi, hU, M4.wCont, mul_comm]

/-- **The fourth-power test on one piece.** -/
theorem Setup.fourth_piece (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) (x₀ : Λ) {p : Ω → Fin M → ℂ} (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p) {A : Set Ω}
    (hA : MeasurableSet[ℱ.rightCont a] A) {B Bv v : ℝ → ℝ} {K V x : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let U : Ω → ℝ := fun ω => M4.testU (G₀ ω) x₀ (p ω)
    let cn : Ω → ℝ := fun ω => fourthCn cont (U ω)
    let ξ : ℝ → ℝ := fun u => fourthXi cont L (hdf u) (hf u)
    let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Fin M → ℂ) → ℝ := fun q =>
      ∑ y, M3.columnWeight (Matrix.of q.1) x₀ q.2 y ^ 2
    Measurable[ℱ.rightCont a] U →
    -- Lemma 8.17 where the bounds hold (`QD.Persist.fourth_ok`)
    (∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t →
      let Ξ : ℝ → ℝ := fun u => if cont then M4.wCont (hdf u) (U ω) else M4.wJump L (hf u)
      (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 8 * hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 8 * hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    -- Step 1 ((8.31)) and the deterministic variance
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → B u ≤ 1 / 16 * (3 / 8 * hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (φ (oriL adj (G a ω), p ω) / (cn ω * ξ a)) + 1 / 16 * (1 - ξ a / ξ t) +
          K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x < φ (oriL adj (Gpc t ω), p ω) / (cn ω * ξ t)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf hdf G₀ G Gpc ok U cn ξ φ hU hF hK hBv hvi hv0 hV
  have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
  have hbF : (b : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hb
  have hcn : Measurable[ℱ.rightCont a] cn := by
    have hm : MeasurableSet[ℱ.rightCont a] {ω | cont = true ∧ U ω ≠ 0} :=
      (MeasurableSet.const _).inter (hU (measurableSet_singleton 0)).compl
    exact Measurable.ite hm (hU.pow_const 2) measurable_const
  have hφ : ContDiff ℝ 2 φ := contDiff_fourthTest x₀
  -- the threshold is `c_n ξ` at every path where the bounds hold at some time
  have hΞ : ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t → ∀ u, (sIn : ℝ) ≤ u → u ≤ sFin →
      (if cont then M4.wCont (hdf u) (U ω) else M4.wJump L (hf u)) = cn ω * ξ u :=
    fun ω t h1 h2 hok u hu1 hu2 => threshold_eq cont ((hF ω t h1 h2 hok).1 u hu1 hu2)
  refine hS.piece_norm ha hab hb hT adj hφ hp hcn (fun ω => fourthCn_pos cont (U ω)) hA (ξ := ξ)
    (r := fun u => 3 / 8 * hf u ^ 2) (v := v) (cf := 1 / 16) (by norm_num) hK0 hV0 hx0 hx ?_ ?_ ?_
  · rintro ⟨ωo, hok⟩
    obtain ⟨hpos, hrate, -⟩ := hF ωo a ha (hab.le.trans hb) hok
    have hcn1 := fourthCn_pos cont (U ωo)
    have hξ : ∀ t ∈ Icc (a : ℝ) b, 0 < ξ t := by
      intro t ht
      have h := hpos t (ha'.trans ht.1) (ht.2.trans hbF)
      beta_reduce at h
      rw [hΞ ωo a ha (hab.le.trans hb) hok t (ha'.trans ht.1) (ht.2.trans hbF)] at h
      exact pos_of_mul_pos_right h hcn1.le
    refine ⟨hξ, fun t _ => by positivity, ?_, fun t₁ t₂ h1 h12 h2 => ?_, hvi, hv0, hV⟩
    · exact continuousOn_const.mul (((continuousOn_heightLength (hS.pos_of_le hbF)).mono fun s hs => hs.2).pow 2)
    · have h := (hrate t₁ t₂ (ha'.trans h1) h12 (h2.trans hbF)).2
      beta_reduce at h
      rw [hΞ ωo a ha (hab.le.trans hb) hok t₂ (ha'.trans (h1.trans h12)) (h2.trans hbF),
        hΞ ωo a ha (hab.le.trans hb) hok t₁ (ha'.trans h1) ((h12.trans h2).trans hbF),
        Real.log_mul hcn1.ne' (hξ t₂ ⟨h1.trans h12, h2⟩).ne', Real.log_mul hcn1.ne' (hξ t₁ ⟨h1, h12.trans h2⟩).ne'] at h
      linarith
  · intro ω s h1 h2 hok
    have hs1 : sIn ≤ s := ha.trans h1.le
    have hs2 : s ≤ sFin := h2.le.trans hb
    obtain ⟨hpos, -, hd, -⟩ := hF ω s hs1 hs2 hok
    have hp0 := hpos s hs1 hs2
    beta_reduce at hd hp0
    rw [hΞ ω s hs1 hs2 hok s hs1 hs2] at hd hp0
    exact drift_of_bound hp0.le hd (hK s hs1 hs2)
  · intro ω s h1 h2 hok
    have hs1 : sIn ≤ s := ha.trans h1
    have hs2 : s ≤ sFin := h2.le.trans hb
    obtain ⟨-, -, -, hbk⟩ := hF ω s hs1 hs2 hok
    beta_reduce at hbk
    rw [hΞ ω s hs1 hs2 hok s hs1 hs2] at hbk
    have hn : hf s ≤ n := hok.2.2.2.1.2.2.2.2.1
    refine bracket_of_bound (hbk.trans (mul_le_mul_of_nonneg_right (hBv s hs1 hs2 hn) (sq_nonneg _)))

end QD.Persist
