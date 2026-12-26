module

public import QD.Proofs.Persist.Setup
public import QD.Proofs.Persist.Normalize

/-!
# Persistence: one test on one piece, normalized

Proposition 8.11 (Step 2, (8.32)). `QD.Persist.Setup.piece` with the error term
`e = K h²` of Step 1 (the excess of the drift over `c_f (log Ξ)'`, bounded by a constant times `h²`), and its event divided by the
normalization `Ξ = c_n ξ`: outside conditional probability `2 exp(-x²/(16V))`, the normalized test
`Y_t = φ(ori G_t, p)/Ξ_t` satisfies `Y_t ≤ (ξ_a/ξ_t) Y_a + c_f (1 - ξ_a/ξ_t) + K ∫_a^t h² + 2x` at every `t ∈ (a, b]` with
`t ≤ s_ex` (the value before the jump at a correction `b`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- `h(s) = (1 - s + η)^{-1/2}` is continuous while `1 - s + η > 0`. -/
lemma continuousOn_heightLength {η b : ℝ} (h : 0 < 1 - b + η) :
    ContinuousOn (fun s => heightLength (1 - s) η) (Iic b) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  unfold heightLength
  refine ((continuous_const.sub continuous_id).add continuous_const).continuousAt.rpow_const (Or.inl ?_)
  have : s ≤ b := hs
  simp only [Pi.add_apply, Pi.sub_apply, id]
  linarith

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- `1 - b + η > 0` at the times of the setting. -/
lemma Setup.pos_of_le (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P
      ℱ W H₀ g₀ H' Hpre g gpre) {b : ℝ} (hb : b ≤ sFin) : 0 < 1 - b + η := by
  have h1 := hS.hsF1
  rcases hS.hη.lt_or_eq with h | h
  · linarith
  · have := hS.hsFη h.symm
    linarith

/-- **One smooth test on one piece, normalized**, with the error `e = K h²`. -/
theorem Setup.piece_norm (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ} (hφ : ContDiff ℝ 2 φ) {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p)
    {cn : Ω → ℝ} (hcn : Measurable[ℱ.rightCont a] cn) (hcn0 : ∀ ω, 0 < cn ω) {A : Set Ω}
    (hA : MeasurableSet[ℱ.rightCont a] A) {ξ r v : ℝ → ℝ} {cf K V x : ℝ} (hcf : 0 ≤ cf) (hK : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    ((∃ ωo, ok ωo a) → (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) ∧ (∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) ∧
      ContinuousOn r (Icc (a : ℝ) b) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      IntervalIntegrable v volume a b ∧ (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) ∧ ∫ s in (a : ℝ)..b, v s ≤ V) →
    (∀ ω (s : ℝ≥0), a < s → s < b → ok ω s →
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventDrift S s (G s ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G s ω))
            (oriL adj (resolventNoise S s (G s ω) ι)) (oriL adj (resolventNoise S s (G s ω) ι)) ≤
        cn ω * ξ s * (cf * r s + K * hf s ^ 2)) →
    (∀ ω (s : ℝ≥0), a ≤ s → s < b → ok ω s →
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventNoise S s (G s ω) ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (φ (oriL adj (G a ω), p ω) / (cn ω * ξ a)) + cf * (1 - ξ a / ξ t) +
          K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x < φ (oriL adj (Gpc t ω), p ω) / (cn ω * ξ t)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf G Gpc ok hdet hD hB
  have hbF : ((b : ℝ≥0) : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hb
  have hcontb := continuousOn_heightLength (hS.pos_of_le hbF)
  have he : IntervalIntegrable (fun s => K * hf s ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ((hcontb.mono fun s hs => ?_).pow 2))
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hab.le)] at hs
    exact hs.2
  refine le_trans (measure_mono ?_) (hS.piece ha hab hb hT adj hφ hp hcn hcn0 hA (e := fun s => K * hf s ^ 2) (v := v)
    hcf hV0 hx0 hx (fun h => ?_) hD hB)
  · rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
    refine ⟨hωA, t, h1, h2, h3, ?_⟩
    have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
    have haF : (a : ℝ) ≤ sFin := NNReal.coe_le_coe.2 (hab.le.trans hb)
    have hta : (a : ℝ) < t := h1
    by_cases hok : ok ω a
    swap
    · have := exitTime_le_of_not_ok ha' haF hok
      exact absurd (h3.trans this) (not_le.2 hta)
    obtain ⟨hξ, -⟩ := hdet ⟨ω, hok⟩
    have hξa := hξ a ⟨le_rfl, NNReal.coe_le_coe.2 hab.le⟩
    have hξt := hξ t ⟨hta.le, NNReal.coe_le_coe.2 h2⟩
    have hc := hcn0 ω
    have hmax : (∫ s in (a : ℝ)..t, max (K * hf s ^ 2) 0) = K * ∫ s in (a : ℝ)..t, hf s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => max_eq_left (by positivity)
    have hratio : cn ω * ξ a / (cn ω * ξ t) = ξ a / ξ t := mul_div_mul_left _ _ hc.ne'
    change _ + _ + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (K * hf s ^ 2) 0) + _ < _
    rw [hmax]
    by_contra hle
    have key := comparison_div (mul_pos hc hξa) (mul_pos hc hξt) (not_lt.1 hle)
    rw [hratio] at key
    linarith
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdet h
    exact ⟨h1, h2, h3, h4, he, h5, h6, h7⟩

end QD.Persist
