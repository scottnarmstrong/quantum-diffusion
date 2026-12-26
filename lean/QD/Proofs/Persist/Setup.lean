module

public import QD.Proofs.Persist.PieceInst

/-!
# Persistence: the hypotheses common to all pieces and tests

Proposition 8.11 (Steps 2 and 4). `QD.Persist.Setup` bundles the hypotheses of
`QD.Persist.piece_inst` that do not depend on the piece or the test (the inputs, the setting, the invertibility `hunit` of
`M4InputsClaim`, `IsBox Λ`, the margin `δ`); `QD.Persist.Setup.piece` is `piece_inst` under it.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- The hypotheses of `QD.Persist.piece_inst` common to all pieces and tests. -/
structure Setup {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (cstar a₀ b₀ : ℝ) (n : ℕ) (c : Cond) (E η : ℝ) (cont : Bool)
    (L R ε₂ δ J s₀ : ℝ) (sIn sFin : ℝ≥0) (qpol qstar qmaxIn : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) (T : Finset ℝ≥0)
    (qmax : ℝ≥0 → ℕ) {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
    (H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g gpre : ℝ≥0 → Ω → Λ → ℂ) : Prop where
  hstab : QD.Stability.Stmt
  hM2 : QD.M2Ito.Stmt
  hIto : QD.ItoFormula.Stmt
  hMax : QD.M2Maximal.Stmt
  hEx : QD.ItoIntegralExists.Stmt
  hBRC : QD.BrownianRightCont.Stmt
  hc0 : 0 < cstar
  hc1 : cstar ≤ 1 / 12
  ha₀ : -2 < a₀
  hab₀ : a₀ ≤ b₀
  hb₀ : b₀ < 2
  hcube : IsCubeOfSide Λ n
  hbox : IsBox Λ
  hc : ∀ x j, cstar ≤ c x j
  hdeg : ∀ x, c.degree x ≤ 1 / 2
  hM : 1 ≤ M
  hE : E ∈ Icc a₀ b₀
  hη : 0 ≤ η
  hη1 : η ≤ 1
  hR : 0 < R
  hδ : 0 < δ
  hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖
  hε : 2 * ε₂ < δ
  hL : 1 < L
  hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2
  hjump : cont = false → 0 < L ∧ 0 < qpol ∧ sFin < 1 ∧ ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card
  hsIn0 : 0 < sIn
  hsIF : sIn ≤ sFin
  hsF1 : (sFin : ℝ) ≤ 1
  hsFη : η = 0 → (sFin : ℝ) < 1
  hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1
  hW : IsBrownianFamily P ℱ W
  hH₀m : Measurable[ℱ sIn] H₀
  hH₀ : ∀ ω, (H₀ ω).IsHermitian
  hg₀ : ∀ ω, M4.IsStabilityBranch (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω)
  hpath : M4.IsInputPath ℱ (walkMatrix c Λ) W H' sIn sFin T
  hg : ∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
    M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)
  hpre : ∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hpre t ω))
  hgpre : ∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
    M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ (gpre t ω)
  hunit : ∀ (t : ℝ≥0) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gg : Λ → ℂ), sIn ≤ t → t ≤ sFin → H.IsHermitian →
    M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ gg →
    M4.EvolutionCore (walkMatrix c Λ) t η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n R ε₂
      (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg) gg →
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg)
      (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg) * cplx (walkMatrix c Λ)))

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- **One smooth test on one piece** (`QD.Persist.piece_inst` under `QD.Persist.Setup`). -/
theorem Setup.piece (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W
      H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ} (hφ : ContDiff ℝ 2 φ) {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p)
    {cn : Ω → ℝ} (hcn : Measurable[ℱ.rightCont a] cn) (hcn0 : ∀ ω, 0 < cn ω) {A : Set Ω}
    (hA : MeasurableSet[ℱ.rightCont a] A) {ξ r e v : ℝ → ℝ} {cf V x : ℝ} (hcf : 0 ≤ cf) (hV0 : 0 < V) (hx0 : 0 < x)
    (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    ((∃ ωo, ok ωo a) → (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) ∧ (∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) ∧
      ContinuousOn r (Icc (a : ℝ) b) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      IntervalIntegrable e volume a b ∧ IntervalIntegrable v volume a b ∧ (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) ∧
      ∫ s in (a : ℝ)..b, v s ≤ V) →
    (∀ ω (s : ℝ≥0), a < s → s < b → ok ω s →
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventDrift S s (G s ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G s ω))
            (oriL adj (resolventNoise S s (G s ω) ι)) (oriL adj (resolventNoise S s (G s ω) ι)) ≤
        cn ω * ξ s * (cf * r s + e s)) →
    (∀ ω (s : ℝ≥0), a ≤ s → s < b → ok ω s →
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventNoise S s (G s ω) ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        φ (oriL adj (G a ω), p ω) + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < φ (oriL adj (Gpc t ω), p ω)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A :=
  piece_inst hS.hstab hS.hM2 hS.hIto hS.hMax hS.hEx hS.hBRC hS.hc0 hS.hc1 hS.ha₀ hS.hab₀ hS.hb₀ hS.hcube hS.hbox hS.hc
    hS.hdeg hS.hM hS.hE hS.hη hS.hη1 hS.hR hS.hδ hS.hlam hS.hε hS.hL hS.hcont hS.hjump hS.hsIn0 hS.hsIF hS.hsF1 hS.hsFη
    hS.hs₀ hS.hW hS.hH₀m hS.hH₀ hS.hg₀ hS.hpath hS.hg hS.hpre hS.hgpre hS.hunit ha hab hb hT adj hφ hp hcn hcn0 hA hcf
    hV0 hx0 hx

end QD.Persist
