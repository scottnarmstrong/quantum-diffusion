module

public import QD.Statements.M3.M3MomentconsClaim
public import QD.Statements.M2.M2Interp
public import QD.Statements.M3.M3Moment
public import QD.Statements.M3.M3Separated
public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M1.WalkScalarClaim
public import QD.Proofs.M3MomentconsClaim.Sup
public import QD.Lib.ContMoment

/-!
# Proof of claim `M3MomentconsClaim`: the consequences of Lemma 7.12

Paper: §7.6. (a), (b): (7.49) and (7.48) of `QD.M3Moment.Stmt`, substituted into each other
(`QD.M3MomentconsClaim.doubling_bound`). (c): the deterministic continuation `𝒴` of `X⁺` satisfies `∂ₛ𝒴 = 𝒴S𝒴`, so its moments
satisfy (7.48) with `Δᵢ = 0` while they stay at most `2` (`QD.M3MomentconsClaim.cont_shortened`: the forcing bound of
(7.50) with interpolation (6.14) at `2h`, the walk moments (7.45) and `‖K⁺‖ ≤ h²`), and a first crossing of
`1 + ε` with `ε ↓ 0` (`QD.M3MomentconsClaim.crossing`) gives `𝗆ᵢ ≤ e^{-101𝗍} + (11/101)(1 - e^{-101𝗍})`.

`C₂₀₀` is the larger of the constant of Lemma 7.12 and `4²⁰⁰ 2²⁰⁴ C_I (2C₂ + C_I + 1)`; `ε₂₀` the smaller of that of Lemma 7.12
and `1`.
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M3MomentconsClaim

open QD.Lib.Moment

lemma heightLength_nonneg (τ η : ℝ) : 0 ≤ heightLength τ η := by
  rcases le_or_gt (τ + η) 0 with h | h
  · rw [heightLength, rpow_neg_half_of_nonpos h]
  · exact (heightLength_pos h).le

lemma displacementError_nonneg {Λ : Finset (Fin 3 → ℤ)} (τ η : ℝ) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    0 ≤ displacementError τ η i X K :=
  mul_nonneg (Real.rpow_nonneg (heightLength_nonneg τ η) _) (norm_nonneg _)

theorem proof : QD.M2Interp.Stmt → QD.M3Moment.Stmt → QD.M3Separated.Stmt → QD.ExistDampedMoment.Stmt →
    QD.ExitStopping.Stmt → QD.WalkScalarClaim.Stmt → QD.M3MomentconsClaim.Stmt := by
  intro hInt hMom hSep _ _ _ cstar hc0 hc12 a b ha hab hb C₀ hC₀
  obtain ⟨C1, ε1, hC1, hε1, hM⟩ := hMom cstar hc0 hc12 a b ha hab hb C₀ hC₀
  obtain ⟨CI, hCI, hinterp⟩ := interp_moments hInt
  obtain ⟨C₂, hC₂, hwalk⟩ := walk_moments hSep hc0 hc12 ha hab hb hC₀
  set Cf : ℝ := 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂ + CI + 1) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨max C1 Cf, min ε1 1, lt_max_of_lt_left hC1, lt_min hε1 one_pos, fun δ hδ => ?_⟩
  refine ⟨(δ / (8 * C1)) ^ 200, 8 * C1 / δ, δ / 4, by positivity, by positivity, by positivity, ?_, ?_⟩
  · -- (a), (b)
    intro ε₂ hε hε2 n Λ hΛ c hc hdeg M hM1 E η hE hη hη1 Ω mΩ P ℱ W hW sIn σ hσ hsIn H' g S Wc z m hr h h₀ K G Gc X mi
      live ε₃ hH hHerm hHdef hg hgc hh₀ hlive hdint hincr i Yi hYi
    have hM' := hM ε₂ hε (hε2.trans (min_le_left _ _)) n Λ hΛ c hc hdeg M hM1 E η hE hη hη1 Ω mΩ P ℱ W hW sIn σ hσ hsIn
      H' g hH hHerm hHdef hg hgc hh₀ hlive hdint hincr i Yi hYi
    filter_upwards [hM'] with ω hω
    set ε₃' := C1 * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) with hε₃'
    have hx0 : 0 ≤ ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹ :=
      add_nonneg (Real.rpow_nonneg hε.le _) (inv_nonneg.2 (zero_le_one.trans hh₀))
    have hε₃0 : 0 ≤ ε₃' := mul_nonneg hC1.le hx0
    have hε₃le : ε₃' ≤ ε₃ := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    have ht₀ : live sIn ω := ⟨le_rfl, hsIn ω⟩
    have hf0 : ∀ t, 0 ≤ mi i t ω := fun t => displacementError_nonneg _ _ _ _ _
    have hf1 : ∀ t, live t ω → mi i t ω ≤ 1 := fun t ht => (hlive t ω ht).2.2.2.2.2 i
    have hpath : ∀ mstar : ℝ, (∀ t, live t ω → mi i t ω ≤ mstar) → ∀ t, live t ω →
        ENNReal.ofReal (mi i t ω) ≤ ENNReal.ofReal (Real.exp (-101 * M3.dampingTime hr sIn t) * mi i sIn ω +
          (1 - Real.exp (-101 * M3.dampingTime hr sIn t)) / 101 * (10 * mstar + ε₃')) + M3.dampedSup Yi sIn σ ω ∧
        ENNReal.ofReal (mi i t ω) ≤ ENNReal.ofReal (mi i sIn ω + 10 / 101 * mstar + 1 / 101 * ε₃') +
          M3.dampedSup Yi sIn σ ω := fun mstar hm t ht =>
      ⟨(hω mstar hm t ht).1, (hω mstar hm t ht).2.1⟩
    have hdbl : ∀ t, live t ω → h t = 2 * h₀ → Real.exp (-101 * M3.dampingTime hr sIn t) = (2 : ℝ) ^ (-202 : ℤ) :=
      fun t ht => (hω 1 hf1 t ht).2.2.2
    refine ⟨fun hε3 hin hD t ht => ?_, fun hε' hh' hD t ht hh => ?_⟩
    · exact consequence_small (fun t => live t ω) (fun t => mi i t ω) h (fun t => Real.exp (-101 * M3.dampingTime hr sIn t))
        sIn h₀ ε₃' _ ht₀ hf0 hf1 hε₃0 hdbl hpath (hε₃le.trans hε3) hin hD t ht
    · have hth : ε₃' ≤ δ / 4 := threshold hC1 hδ hε hε' hh'
      have hb := (doubling_bound (fun t => live t ω) (fun t => mi i t ω) h
        (fun t => Real.exp (-101 * M3.dampingTime hr sIn t)) sIn h₀ ε₃' _ ht₀ hf0 hf1 hε₃0 hdbl hpath
        (by positivity : (0 : ℝ) ≤ δ / 4) hD).2 t ht hh
      have hq : (2 : ℝ) ^ (-202 : ℤ) ≤ 1 / 100 :=
        (zpow_le_zpow_right₀ one_le_two (show (-202 : ℤ) ≤ -7 by norm_num)).trans (by norm_num)
      have hf00 := hf0 sIn
      have h1 : ((2 : ℝ) ^ (-202 : ℤ) + 10 / 91) * mi i sIn ω ≤ 1 / 4 * mi i sIn ω :=
        mul_le_mul_of_nonneg_right (by linarith) hf00
      constructor <;> linarith
  · -- (c) the deterministic continuation
    intro ε₂ hε hε2 n Λ hΛ c hc hdeg M hM1 E η hE hη hη1 sIn s₁ H' g hs0 hss hs1 hHerm S z m hr h₀ G X 𝒴 K mi ε₃
      hbranch hh₀ hstep hε3 hin i t ht0 ht1 td
    have hε21 : ε₂ ≤ 1 := hε2.trans (min_le_right _ _)
    have hEA : |E| ≤ max |a| |b| := abs_le_max_abs_abs hE.1 hE.2
    have hA2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
    have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
    have hmv : m = mval E η := (mval_eq E η).symm
    have hpos : ∀ v ∈ Icc sIn s₁, 0 < 1 - v + η := fun v hv => (hstep v hv.1 hv.2).1
    have hKb : ∀ v ∈ Icc sIn s₁, IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (v : ℂ) • cplx S) ∧
        ‖walkKernel S v m (conj m)‖ ≤ heightLength (1 - v) η ^ 2 := fun v hv => by
      rw [hmv]
      exact walkKernel_norm_le hEA hA2 hη hη1 hcnn hdeg (hs0.trans hv.1) (hpos v hv)
    have hx0 : 0 ≤ ε₂ ^ (1 / 200 : ℝ) := Real.rpow_nonneg hε.le _
    have hκ : Cf * ε₂ ^ (1 / 200 : ℝ) ≤ 1 := by
      refine le_trans ?_ hε3
      have h1 : Cf * ε₂ ^ (1 / 200 : ℝ) ≤ max C1 Cf * ε₂ ^ (1 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hx0
      have h2 : 0 ≤ max C1 Cf * h₀⁻¹ :=
        mul_nonneg (hCf0.trans (le_max_right _ _)) (inv_nonneg.2 (zero_le_one.trans hh₀))
      change _ ≤ max C1 Cf * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹)
      linarith
    have htd0 : ∀ u ∈ Icc sIn s₁, 0 ≤ M3.dampingTime hr sIn u := fun u hu =>
      intervalIntegral.integral_nonneg hu.1 fun v _ => sq_nonneg _
    refine crossing (f := mi) (e := fun u => Real.exp (-101 * M3.dampingTime hr sIn u)) (s₁ := s₁)
      (κ := Cf * ε₂ ^ (1 / 200 : ℝ)) (fun j => cont_moment_continuousOn (fun v hv =>
        ⟨hpos v hv, (hstep v hv.1 hv.2).2.2.2.1, (hKb v hv).1⟩) j) hin (fun u _ => (Real.exp_pos _).le)
      (fun u hu => Real.exp_le_one_iff.2 (by linarith [htd0 u hu])) hκ ?_ t ⟨ht0, ht1⟩ i
    intro u hu mstar hm2 hm j
    have hsub : Icc sIn u ⊆ Icc sIn s₁ := Icc_subset_Icc le_rfl hu.2
    exact cont_shortened hcnn hdeg hCI hε hε21 (fun Y h' hh' hY hY2 i' k hk => hinterp Λ Y h' ε₂ hh' hε hε21 hY hY2 i' k hk)
      hu.1 (fun v hv => hKb v (hsub hv)) (fun v hv => by
        obtain ⟨hp, hle, hCn, hu', hYn⟩ := hstep v hv.1 (hv.2.trans hu.2)
        refine ⟨hp, hh₀.trans (heightLength_mono hv.1 hp), hu', by rwa [matOpNorm_eq_norm] at hYn, fun i' k hk => ?_⟩
        rw [hmv]
        exact hwalk n Λ hΛ c hc hdeg E η hE hη hη1 v (hs0.trans hv.1) hp hCn i' k hk) hm2 hm j

end QD.M3MomentconsClaim
