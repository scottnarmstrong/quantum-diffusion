module

public import QD.Proofs.Persist.PieceNorm

/-!
# Persistence: one smooth test on one piece, with a normalization `κ ξ`

Proposition 8.11 (Steps 1 and 2). `QD.Persist.Setup.piece_norm` for a normalization of the form
`Ξ(ω, u) = κ(ω) ξ(u)` with a random factor `κ` known at `a` (for the column test of Lemma 8.19, `κ = U(ψ)` and
`ξ = γ_{|k|}² h²`) and a deterministic `ξ`. The bounds of the lemma where the bounds hold are the hypothesis `hF` (with drift and
bracket coefficients `B`, `Bv`); Step 1 is `B ≤ c_f r + K h²`; the bracket coefficient is bounded by a deterministic `v` where
`h ≤ n`. The factor used is `κ` where it is positive (at every path where the bounds hold at some time), `1` elsewhere.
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

/-- The positive part of a random factor, `1` where it is not positive. -/
noncomputable def posFactor (κ : ℝ) : ℝ :=
  if 0 < κ then κ else 1

lemma posFactor_pos (κ : ℝ) : 0 < posFactor κ := by
  unfold posFactor
  split_ifs with h
  · exact h
  · exact one_pos

lemma posFactor_of_pos {κ : ℝ} (h : 0 < κ) : posFactor κ = κ := by unfold posFactor; simp [h]

/-- **One smooth test on one piece, with the normalization `κ ξ`.** -/
theorem Setup.factor_piece (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ} (hφ : ContDiff ℝ 2 φ) {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p) {κ : Ω → ℝ} (hκ : Measurable[ℱ.rightCont a] κ) {A : Set Ω}
    (hA : MeasurableSet[ℱ.rightCont a] A) {ξ r B Bv v : ℝ → ℝ} {cf K V x : ℝ} (hcf : 0 ≤ cf) (hK0 : 0 ≤ K)
    (hV0 : 0 < V) (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let cn : Ω → ℝ := fun ω => posFactor (κ ω)
    -- the lemma where the bounds hold
    (∀ ω (t : ℝ≥0), a ≤ t → t < b → ok ω t →
      0 < κ ω ∧ (∀ u, (a : ℝ) ≤ u → u ≤ b → 0 < κ ω * ξ u) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
        ∫ u in t₁..t₂, r u ≤ Real.log (κ ω * ξ t₂) - Real.log (κ ω * ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤
        B t * (κ ω * ξ t) ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * (κ ω * ξ t) ^ 2) →
    (∀ u ∈ Icc (a : ℝ) b, 0 ≤ r u) → ContinuousOn r (Icc (a : ℝ) b) →
    -- Step 1 ((8.31)) and the deterministic variance
    (∀ u, (a : ℝ) ≤ u → u ≤ b → B u ≤ cf * r u + K * hf u ^ 2) →
    (∀ u, (a : ℝ) ≤ u → u ≤ b → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (φ (oriL adj (G a ω), p ω) / (cn ω * ξ a)) + cf * (1 - ξ a / ξ t) +
          K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x < φ (oriL adj (Gpc t ω), p ω) / (cn ω * ξ t)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf G Gpc ok cn hF hr0 hr hK hBv hvi hv0 hV
  have hcn : Measurable[ℱ.rightCont a] cn :=
    Measurable.ite (measurableSet_lt measurable_const hκ) hκ measurable_const
  -- the factor is `κ` at every path where the bounds hold at some time of the piece
  have hκe : ∀ ω (t : ℝ≥0), a ≤ t → t < b → ok ω t → κ ω = cn ω :=
    fun ω t h1 h2 hok => (posFactor_of_pos (hF ω t h1 h2 hok).1).symm
  refine hS.piece_norm ha hab hb hT adj hφ hp hcn (fun ω => posFactor_pos (κ ω)) hA (ξ := ξ) (r := r) (v := v) hcf hK0
    hV0 hx0 hx ?_ ?_ ?_
  · rintro ⟨ωo, hok⟩
    obtain ⟨hκ1, hpos, hrate, -⟩ := hF ωo a le_rfl hab hok
    have hξ : ∀ t ∈ Icc (a : ℝ) b, 0 < ξ t :=
      fun t ht => pos_of_mul_pos_right (hpos t ht.1 ht.2) hκ1.le
    refine ⟨hξ, hr0, hr, fun t₁ t₂ h1 h12 h2 => ?_, hvi, hv0, hV⟩
    have h := hrate t₁ t₂ h1 h12 h2
    rw [Real.log_mul hκ1.ne' (hξ t₂ ⟨h1.trans h12, h2⟩).ne', Real.log_mul hκ1.ne' (hξ t₁ ⟨h1, h12.trans h2⟩).ne'] at h
    linarith
  · intro ω s h1 h2 hok
    have hs1 : a ≤ s := h1.le
    have hs2 : s ≤ b := h2.le
    obtain ⟨-, hpos, -, hd, -⟩ := hF ω s hs1 h2 hok
    have hp0 := hpos s (NNReal.coe_le_coe.2 hs1) (NNReal.coe_le_coe.2 hs2)
    rw [hκe ω s hs1 h2 hok] at hd hp0
    exact drift_of_bound hp0.le hd (hK s (NNReal.coe_le_coe.2 hs1) (NNReal.coe_le_coe.2 hs2))
  · intro ω s h1 h2 hok
    have hs2 : s ≤ b := h2.le
    obtain ⟨-, -, -, -, hbk⟩ := hF ω s h1 h2 hok
    rw [hκe ω s h1 h2 hok] at hbk
    have hn : hf s ≤ n := hok.2.2.2.1.2.2.2.2.1
    exact bracket_of_bound (hbk.trans (mul_le_mul_of_nonneg_right
      (hBv s (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 hs2) hn) (sq_nonneg _)))

end QD.Persist
