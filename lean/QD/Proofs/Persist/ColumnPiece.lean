module

public import QD.Proofs.Persist.FactorPiece
public import QD.Proofs.Persist.ColumnOk
public import QD.Proofs.Persist.Smooth

/-!
# Persistence: the column test on one piece

Proposition 8.11 (Steps 1 and 2 for the column test). `QD.Persist.Setup.factor_piece` for
`φ(Z, (W, ψ)) = ∑ₓ Wₓ p^{[k]}ₓ` (`QD.Persist.contDiff_columnTest`), the parameter `p = (S Im g_{s₀}, ψ)` known at `a`, the random
factor `κ = U(ψ)` and the deterministic factor `ξ = γ_{F,|k|}² h²`, `c_f = 1/16` and the damping
`r = (3/4)|k| h̃² + h²`. The bounds of Lemma 8.19 where the bounds hold are the hypothesis `hF` (the form of
`QD.Persist.column_ok`, with drift and bracket coefficients `B`, `Bv`).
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

/-- `h̃(u) = h(u)` for the continuation, `(1 - u)^{-1/2}` with jumps, is continuous up to `b ≤ s_fin`. -/
lemma Setup.continuousOn_htf (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) {b : ℝ} (hb : b ≤ sFin) :
    ContinuousOn (fun u => if cont then heightLength (1 - u) η else heightLength (1 - u) 0) (Iic b) := by
  cases cont
  · have h1 := (hS.hjump rfl).2.2.1
    have h2 : (sFin : ℝ) < 1 := h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact continuousOn_heightLength (by linarith)
  · simp only [↓reduceIte]
    exact continuousOn_heightLength (hS.pos_of_le hb)

/-- **The column test on one piece.** -/
theorem Setup.column_piece (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) (x₀ : Λ) (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ) {ψ : Ω → Fin M → ℂ}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) fun ω => (M4.weightField (walkMatrix c Λ) (g₀ ω), ψ ω))
    {A : Set Ω} (hA : MeasurableSet[ℱ.rightCont a] A) {B Bv v : ℝ → ℝ} {K V x : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let htf : ℝ → ℝ := fun u => if cont then hf u else heightLength (1 - u) 0
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let U : Ω → ℝ := fun ω => M4.testU (G₀ ω) x₀ (ψ ω)
    let cn : Ω → ℝ := fun ω => posFactor (U ω)
    let ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * hf u ^ 2
    let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ → ℝ) × (Fin M → ℂ)) → ℝ := fun q =>
      ∑ y, q.2.1 y * M3.columnWeight (orbDisplace k (Matrix.of q.1)) x₀ q.2.2 y
    let p : Ω → (Λ → ℝ) × (Fin M → ℂ) := fun ω => (M4.weightField S (g₀ ω), ψ ω)
    Measurable[ℱ.rightCont a] U →
    -- Lemma 8.19 where the bounds hold (`QD.Persist.column_ok`)
    (∀ ω (t : ℝ≥0), a ≤ t → t < b → ok ω t →
      let Ξ : ℝ → ℝ := fun u => ξ u * U ω
      (∀ u, (a : ℝ) ≤ u → u ≤ b → 0 < Ξ u) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
        IntervalIntegrable (fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    -- Step 1 ((8.31)) and the deterministic variance
    (∀ u, (a : ℝ) ≤ u → u ≤ b →
      B u ≤ 1 / 16 * (3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (a : ℝ) ≤ u → u ≤ b → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (φ (oriL adj (G a ω), p ω) / (cn ω * ξ a)) + 1 / 16 * (1 - ξ a / ξ t) +
          K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x < φ (oriL adj (Gpc t ω), p ω) / (cn ω * ξ t)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf htf G₀ G Gpc ok U cn ξ φ p hU hF hK hBv hvi hv0 hV
  have hbF : (b : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hb
  have hφ : ContDiff ℝ 2 φ := contDiff_columnTest k x₀
  refine hS.factor_piece ha hab hb hT adj hφ hp hU hA (ξ := ξ)
    (r := fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) (B := B) (Bv := Bv) (v := v)
    (cf := 1 / 16) (by norm_num) hK0 hV0 hx0 hx ?_ (fun u _ => by positivity) ?_ hK hBv hvi hv0 hV
  · intro ω t h1 h2 hok
    obtain ⟨hpos, hrate, hd, hbk⟩ := hF ω t h1 h2 hok
    have hξ0 : 0 ≤ ξ t := by positivity
    have hU0 : 0 < U ω := pos_of_mul_pos_right (hpos t h1 h2.le) hξ0
    refine ⟨hU0, fun u hu1 hu2 => ?_, fun t₁ t₂ h1 h12 h2 => ?_, ?_, ?_⟩
    · rw [mul_comm]; exact hpos u hu1 hu2
    · have := (hrate t₁ t₂ h1 h12 h2).2
      simp only [mul_comm (U ω)]
      exact this
    · rw [mul_comm (U ω)]; exact hd
    · rw [mul_comm (U ω)]; exact hbk
  · have h1 := (hS.continuousOn_htf hbF).mono fun s (hs : s ∈ Icc (a : ℝ) b) => (hs.2 : s ≤ b)
    have h2 := (continuousOn_heightLength (hS.pos_of_le hbF)).mono fun s (hs : s ∈ Icc (a : ℝ) b) => (hs.2 : s ≤ b)
    exact (continuousOn_const.mul (h1.pow 2)).add (h2.pow 2)

end QD.Persist
