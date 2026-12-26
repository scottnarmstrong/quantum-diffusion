module

public import QD.Lib.FContState.CDamped
public import QD.Defs.M3.Increments
public import QD.Lib.ItoTools
public import QD.Statements.Background.ItoIntegralExists

/-!
# `QD.Lib.FContState` (from Proposition 11.5), part (c): the damped solution along one path

Source: ("Integration by parts bounds the damped integral by twice the supremum of the undamped
integrals"). The solution of (7.47) is written with the time integrals of `QD.M3.matTimeIntegral` over `ℝ≥0`; along one
path, up to a time `T` before the stop, they are interval integrals over `ℝ` of continuous functions, and `damped_le` applies
(`path_bound`). The martingale part starts from zero at `s_a` almost surely, since its integrand vanishes up to `s_a`
(`ae_start_zero`: stop at `s_a` and use uniqueness, `ItoIntegralExists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.Lib.FContState

/-- **The martingale part starts from zero.** An Itô integral whose integrand vanishes up to `s_a` vanishes at `s_a`, almost
surely. -/
theorem ae_start_zero (hIE : QD.ItoIntegralExists.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {κ m n : Type} [Fintype κ] [Fintype m] [Fintype n] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → Matrix m n ℂ} {I : ℝ≥0 → Ω → Matrix m n ℂ}
    (hI : IsItoIntegral P ℱ W B I) {sa : ℝ≥0} (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0) :
    ∀ᵐ ω ∂P, I sa ω = 0 := by
  obtain ⟨-, huniq, -, -, hstop⟩ := hIE Ω mΩ P ℱ κ W hW (m → n → ℂ)
  obtain ⟨J₀, hJ₀, hJ₀eq⟩ := hstop (fun i t ω => (B i t ω : m → n → ℂ)) (fun t ω => (I t ω : m → n → ℂ))
    (fun _ => ((sa : ℝ≥0) : WithTop ℝ≥0)) (isStoppingTime_const ℱ sa) hI
  have hZ : IsItoIntegral P ℱ W (fun _ _ _ => (0 : m → n → ℂ)) (fun _ _ => 0) := by
    obtain ⟨V, hV⟩ := QD.Lib.ItoTools.exists_version hW
    have h := QD.Lib.ItoTools.isItoIntegral_const (E := m → n → ℂ) hW hV (fun _ => 0)
    simpa using h
  have hJ₀' : IsItoIntegral P ℱ W (fun _ _ _ => (0 : m → n → ℂ)) J₀ := by
    intro ℓ
    have h := hJ₀ ℓ
    convert h using 3 with j t ω
    funext ω
    refine congrArg ℓ ?_
    by_cases ht : t ≤ sa
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ↓reduceIte]
      exact (hB0 j t ω ht).symm
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ↓reduceIte]
  filter_upwards [hJ₀eq, huniq _ J₀ _ hJ₀' hZ] with ω h3 h4
  have e2 : I sa ω = J₀ sa ω := by
    rw [h3 sa]
    simp only [stoppedProcess, min_self]
    rfl
  rw [e2, h4 sa]
  rfl

lemma continuousOn_heightLength_toNNReal {η : ℝ} {s : Set ℝ} (hpos : ∀ v ∈ s, 0 < 1 - (v.toNNReal : ℝ) + η) :
    ContinuousOn (fun v : ℝ => heightLength (1 - (v.toNNReal : ℝ)) η) s := by
  unfold heightLength
  refine ContinuousOn.rpow_const ?_ fun v hv => Or.inl (hpos v hv).ne'
  exact ((continuousOn_const.sub (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn).add
    continuousOn_const)

lemma mapsTo_toNNReal {a b : ℝ≥0} : MapsTo (fun v : ℝ => v.toNNReal) (Icc (a : ℝ) b) (Icc a b) := fun v hv =>
  ⟨by simpa using Real.toNNReal_le_toNNReal hv.1, Real.toNNReal_le_iff_le_coe.2 hv.2⟩

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The damped solution along one path.** `Y` solves (7.47) with martingale part `Mart` and displaced drift `F` up to
`σ'`; on `[s_a, T]`, `T ≤ σ'`, `Mart` and `F` are continuous, `Mart(s_a) = 0`, `‖Mart‖ ≤ a` and `‖F‖ ≤ r`. Then
`‖Y_T‖ ≤ 2 (a + r (T - s_a))`. -/
theorem path_bound {η : ℝ} {sa T σ' : ℝ≥0} (hsaT : sa ≤ T) (hTσ : T ≤ σ')
    (hpos : ∀ u : ℝ≥0, sa ≤ u → u ≤ T → 0 < 1 - (u : ℝ) + η)
    {Y Mart F : ℝ≥0 → Matrix Λ Λ ℂ}
    (hY : ∀ t, sa ≤ t → Y t = Mart t + M3.matTimeIntegral (fun u => if u ≤ σ' then
        ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Y u + F u else 0) sa t)
    (hMc : ContinuousOn Mart (Icc sa T)) (hM0 : Mart sa = 0) (hFc : ContinuousOn F (Icc sa T)) {a r : ℝ}
    (ha : ∀ u, sa ≤ u → u ≤ T → ‖Mart u‖ ≤ a) (hr : ∀ u, sa ≤ u → u ≤ T → ‖F u‖ ≤ r) :
    ‖Y T‖ ≤ 2 * (a + r * ((T : ℝ) - sa)) := by
  have hs : (sa : ℝ) ≤ T := hsaT
  have hmem : ∀ v ∈ Icc (sa : ℝ) T, v.toNNReal ∈ Icc sa T := fun v hv => mapsTo_toNNReal hv
  have hpos' : ∀ v ∈ Icc (sa : ℝ) T, 0 < 1 - (v.toNNReal : ℝ) + η := fun v hv =>
    hpos _ (hmem v hv).1 (hmem v hv).2
  have hb := continuousOn_heightLength_toNNReal hpos'
  have h := damped_le (Λ := Λ) hs (b := fun v => 101 * heightLength (1 - (v.toNNReal : ℝ)) η ^ 2)
    (continuousOn_const.mul (hb.pow 2)) (fun v _ => by positivity)
    (M := fun v => Mart v.toNNReal) (R := fun v => F v.toNNReal) (y := fun v => Y v.toNNReal)
    (hMc.comp continuous_real_toNNReal.continuousOn hmem) (by simp only [Real.toNNReal_coe]; exact hM0)
    (hFc.comp continuous_real_toNNReal.continuousOn hmem) ?_ (a := a) (r := r)
    (fun u hu => ha _ (hmem u hu).1 (hmem u hu).2) (fun v hv => hr _ (hmem v hv).1 (hmem v hv).2)
  · simpa only [Real.toNNReal_coe] using h
  · intro u hu p q
    have hu0 : 0 ≤ u := (sa.coe_nonneg).trans hu.1
    have e := congrFun (congrFun (hY u.toNNReal (hmem u hu).1) p) q
    simp only [Matrix.add_apply, M3.matTimeIntegral, Matrix.of_apply, timeIntegral,
      Real.coe_toNNReal u hu0] at e
    rw [e]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    have hvT : v.toNNReal ≤ σ' := ((hmem v ⟨hv.1, hv.2.trans hu.2⟩).2).trans hTσ
    simp only [hvT, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

end QD.Lib.FContState
