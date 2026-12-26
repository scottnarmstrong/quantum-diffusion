module

public import QD.Lib.RowsTestCore.Phi
public import QD.Lib.RowsTestCore.Prog
public import QD.Lib.RowsTestCore.Cut
public import QD.Statements.M13.RowsEvolution
public import QD.Lib.TimeIto
public import QD.Lib.ExpBracket
public import QD.Lib.M6Path
public import QD.Lib.Lattice

/-!
# Lemma 18.6, Step 3 for fixed inputs: the exponential martingale inequality (proof of Lemma 18.6)

For fixed (deterministic) inputs, a fixed test and one prescribed pair: by the row equation (`QD.RowsEvolution.Stmt`, clause (1),
from `s_b` to time one, with the upper solutions selected for every Hermitian input, so no stopping is needed), Itô's formula for
`φ(t, b, Y_t) = Y_t f̃_t` (`ItoFormula`) gives (18.15): `Y₁ f_r - Y_{s_b} f̃_{s_b} - ∫ drift` is an Itô integral
of `∑_ι Y^m_ι f̃`. The exponential martingale inequality with the bracket (`QD.Lib.ExpBracket.abs_tail`, from
`ItoFormula` and `SupermartingaleMaximal`) for its real and imaginary parts gives: the probability that the
variance density stays below `K²` on `[s_b, 1]` while the martingale part exceeds `2x` is at most `4 e^{-x²/(2K²)}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair signedRes)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖z‖ > 2x` forces `|Re z| ≥ x` or `|Im z| ≥ x`. -/
lemma re_or_im_of_lt_norm {z : ℂ} {x : ℝ} (h : 2 * x < ‖z‖) : x ≤ |z.re| ∨ x ≤ |z.im| := by
  by_contra hc
  push Not at hc
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith [hc.1, hc.2]

/-- The drift of `φ` along `(1, 0, D)`. -/
lemma fderiv_phi_drift (fr bv Y dr : Λ → ℂ) (u : ℝ) :
    fderiv ℝ (phi fr) (u, (bv, Y)) ((1 : ℝ), ((0 : Λ → ℂ), dr)) =
      rowPair dr (fr + ((1 - u : ℝ) : ℂ) • bv) - rowPair Y bv := by
  rw [fderiv_phi]
  simp [rowPair]

/-- The noise of `φ` along `(0, 0, v)`. -/
lemma fderiv_phi_noise (fr bv Y v : Λ → ℂ) (u : ℝ) :
    fderiv ℝ (phi fr) (u, (bv, Y)) ((0 : ℝ), ((0 : Λ → ℂ), v)) = rowPair v (fr + ((1 - u : ℝ) : ℂ) • bv) := by
  rw [fderiv_phi]
  simp [rowPair]

/-- The adapted test in terms of `b = S X̄₁ f_r`. -/
lemma adaptedTest_eq (S : Matrix Λ Λ ℝ) (τ : ℝ) (X : Matrix Λ Λ ℂ) (fr : Λ → ℂ) :
    adaptedTest S τ X fr = fr + (τ : ℂ) • (cplx S *ᵥ (X *ᵥ fr)) := by
  unfold adaptedTest
  rw [Matrix.mulVec_mulVec]

/-- **The tail bound for fixed inputs** (Step 3 of Lemma 18.6 ). -/
theorem tail (hEv : QD.RowsEvolution.Stmt) (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {z₁ z₂ : ℂ} (hz₁ : z₁.re ∈ Set.Icc a b) (hz₂ : z₂.re ∈ Set.Icc a b) (hi₁ : 0 < z₁.im)
    (hi₂ : 0 < z₂.im) (up₁ up₂ : Bool) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (D : Pair Λ M) (hS : D.S = walkMatrix c Λ) (hsb : D.sb ≤ 1) {x K V : ℝ} (hx : 0 < x) (hK : 0 < K)
    (hV : V * (1 - (D.sb : ℝ)) ≤ K ^ 2) :
    P {ω | (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 →
        D.var (rawG D.S (fun t => hermitianBM D.S W t ω) z₂ up₂) (rawG D.S (fun t => hermitianBM D.S W t ω) z₁ up₁) s ≤
          V) ∧
      2 * x < ‖D.mart (rawG D.S (fun t => hermitianBM D.S W t ω) z₂ up₂)
        (rawG D.S (fun t => hermitianBM D.S W t ω) z₁ up₁)‖} ≤
      4 * ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * K ^ 2)))) := by
  obtain ⟨S, ψ₂, ψ₁, fr, sb⟩ := D
  simp only at hS hsb hV
  subst hS
  have hM0 : 0 < M := hM
  have hcn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hSn := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hcn hdeg
  set S := walkMatrix c Λ with hSdef
  set H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM S W t ω with hHdef
  have hHh : ∀ t ω, (H t ω).IsHermitian := fun t ω => QD.Lib.M6Path.isHermitian_input S _
  set g₁ : ℝ≥0 → Ω → Λ → ℂ := fun t ω => upSel S t z₁ (H t ω) with hg₁def
  set g₂ : ℝ≥0 → Ω → Λ → ℂ := fun t ω => upSel S t z₂ (H t ω) with hg₂def
  have hsol : ∀ (z : ℂ), 0 < z.im → ∀ t : ℝ≥0, t ≤ 1 → ∀ ω,
      IsUpperSolution (H t ω) S t z (upSel S t z (H t ω)) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z (upSel S t z (H t ω)))
          (shiftedResolvent (H t ω) S t z (upSel S t z (H t ω))) * cplx S)) := by
    intro z hz t ht ω
    have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have h := upSel_spec hM0 hcn hdeg (hHh t ω) t.coe_nonneg ht1 hz
    exact ⟨h, QD.Lib.UpperExists.upper_jacobian hSn
      (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM0 (hHh t ω) _) t.coe_nonneg ht1 hz h.2.1 h.2.2⟩
  have hτtop : IsStoppingTime ℱ fun _ : Ω => (⊤ : WithTop ℝ≥0) := fun t => by simp
  have hev := hEv.1 cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM z₁ z₂ hz₁ hz₂ hi₁ hi₂ up₁ up₂ Ω mΩ P ℱ W hW
    sb 1 (fun _ => ⊤) hsb (by simp) hτtop g₁ g₂ (fun _ => ψ₂) (fun _ => ψ₁) measurable_const measurable_const
  dsimp only at hev
  obtain ⟨H₀, g₁', g₂', hH₀, hg₁', hg₂', hae, N, hN, hYeq⟩ := hev (ae_of_all _ fun ω t ht =>
    ⟨(hsol z₁ hi₁ t ht.2.1 ω).1, (hsol z₂ hi₂ t ht.2.1 ω).1, (hsol z₁ hi₁ t ht.2.1 ω).2, (hsol z₂ hi₂ t ht.2.1 ω).2⟩)
  -- the progressive versions
  let G₂₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
    signedRes up₂ (shiftedResolvent (H₀ t ω) S t z₂ (g₂' t ω))
  let G₁₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
    signedRes up₁ (shiftedResolvent (H₀ t ω) S t z₁ (g₁' t ω))
  let Y₀ : ℝ≥0 → Ω → Λ → ℂ := fun t ω => rowVector (G₂₀ t ω) (G₁₀ t ω) ψ₂ ψ₁
  let dr₀ : ℝ≥0 → Ω → Λ → ℂ := fun t ω =>
    Y₀ t ω ᵥ* cplx S ᵥ* twoRes (G₂₀ t ω) (G₁₀ t ω) + rowDrift S t (G₂₀ t ω) (G₁₀ t ω) ψ₂ ψ₁
  let Bn : CubeDirection Λ M → ℝ≥0 → Ω → Λ → ℂ := fun ι t ω =>
    {ω' | sb ≤ t ∧ t ≤ 1 ∧ (t : WithTop ℝ≥0) ≤ ⊤}.indicator
      (fun ω' => rowNoise S t (G₂₀ t ω') (G₁₀ t ω') ψ₂ ψ₁ ι) ω
  let bv : Ω → Λ → ℂ := fun ω => cplx S *ᵥ (continuation S (1 - sb) (twoRes (G₂₀ sb ω) (G₁₀ sb ω)) *ᵥ fr)
  let Z : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → ℂ) := fun t ω => (if sb ≤ t ∧ t ≤ 2 then bv ω else 0, Y₀ t ω)
  let NZ : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → ℂ) := fun t ω => ((0 : Λ → ℂ), N t ω)
  let BZ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → ℂ) × (Λ → ℂ) := fun ι t ω => ((0 : Λ → ℂ), Bn ι t ω)
  let DZ : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → ℂ) := fun t ω => ((0 : Λ → ℂ), cut sb (fun s => dr₀ s ω) t)
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hτ1 : IsStoppingTime ℱ fun _ : Ω => ((1 : ℝ≥0) : WithTop ℝ≥0) := fun t => MeasurableSet.const _
  have hτ2 : IsStoppingTime ℱ fun _ : Ω => ((2 : ℝ≥0) : WithTop ℝ≥0) := fun t => MeasurableSet.const _
  have hbv : ∀ t, sb ≤ t → Measurable[ℱ t] bv := fun t ht =>
    (measurable_bvec hH₀ hg₁' hg₂' S z₁ z₂ up₁ up₂ (1 - sb) fr sb).mono (ℱ.mono ht) le_rfl
  have hZ : IsStronglyProgressive ℱ Z := by
    have h1 := QD.Lib.ItoWindow.isStronglyProgressive_cut (ℱ := ℱ) (sIn := sb) (σ := fun _ => 2) hτ2
      (u := fun _ ω => bv ω) hbv (fun _ => continuousOn_const)
    have h2 := isStronglyProgressive_row hH₀ hg₁' hg₂' S z₁ z₂ up₁ up₂ ψ₂ ψ₁
    exact fun i => (h1 i).prodMk (h2 i)
  have hNZ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) BZ NZ :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inr ℝ (Λ → ℂ) (Λ → ℂ))
  have hint1 : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => dr₀ s.toNNReal ω) volume (sb : ℝ) 1 := by
    filter_upwards [hYeq] with ω h
    have h1 := (h 1 ⟨hsb, le_rfl, le_top⟩).1
    rw [NNReal.coe_one] at h1
    exact h1
  have hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume (sb : ℝ) t := by
    filter_upwards [hint1] with ω h t
    have hc := intervalIntegrable_cut (f := fun s => dr₀ s ω) h hsb t
    exact ⟨(intervalIntegrable_const (c := (0 : Λ → ℂ))).1.prodMk hc.1,
      (intervalIntegrable_const (c := (0 : Λ → ℂ))).2.prodMk hc.2⟩
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sb ≤ t → (t : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) →
      Z t ω = Z sb ω + (NZ t ω - NZ sb ω) + timeIntegral (fun s => DZ s ω) sb t ∧ (t : ℝ) < 2 := by
    filter_upwards [hYeq, hint1] with ω h hi t hst ht
    have ht1 : t ≤ 1 := WithTop.coe_le_coe.1 ht
    have hc := intervalIntegrable_cut (f := fun s => dr₀ s ω) hi hsb t
    refine ⟨?_, ?_⟩
    · rw [timeIntegral_zero_pair hc, timeIntegral_cut _ hst ht1]
      have hY := (h t ⟨hst, ht1, le_top⟩).2
      refine Prod.ext ?_ ?_
      · have h2 : t ≤ 2 := ht1.trans one_le_two
        have h2' : sb ≤ 2 := hsb.trans one_le_two
        simp [Z, NZ, hst, h2, h2']
      · change Y₀ t ω = Y₀ sb ω + (N t ω - N sb ω) + timeIntegral (fun s => dr₀ s ω) sb t
        exact hY
    · have : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
      linarith
  obtain ⟨Nφ, hNφ, hφ⟩ := QD.Lib.TimeIto.time_ito hItoF hWc (φ := phi fr) (e := 2) (contDiff_phi fr).contDiffOn
    hτ1 hZ hNZ hD hdec
  have hRe := QD.Lib.Ito.isItoIntegral_linearMap hNφ Complex.reLm
  have hIm := QD.Lib.Ito.isItoIntegral_linearMap hNφ Complex.imLm
  have tRe := QD.Lib.ExpBracket.abs_tail hItoF hVille hWc hRe hτ1 sb MeasurableSet.univ hx hK
  have tIm := QD.Lib.ExpBracket.abs_tail hItoF hVille hWc hIm hτ1 sb MeasurableSet.univ hx hK
  have : IsProbabilityMeasure P := hW.1
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans ((add_le_add tRe tIm).trans ?_))
  swap
  · rw [measure_univ, mul_one, ← add_mul]
    norm_num
  filter_upwards [hae, hφ] with ω hae' hφ' hT
  obtain ⟨hvar, hbig⟩ := hT
  -- the progressive versions are the selected solutions on `[s_b, 1]`
  have hG : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 →
      G₂₀ s ω = rawG S (fun t => hermitianBM S W t ω) z₂ up₂ s ∧
        G₁₀ s ω = rawG S (fun t => hermitianBM S W t ω) z₁ up₁ s := by
    intro s h1 h2
    obtain ⟨e1, e2, e3⟩ := hae' s ⟨h1, h2, le_top⟩
    simp only [G₂₀, G₁₀, rawG, e1, e2, e3, g₁, g₂, H]
    exact ⟨rfl, rfl⟩
  set rG₂ := rawG S (fun t => hermitianBM S W t ω) z₂ up₂ with hrG₂
  set rG₁ := rawG S (fun t => hermitianBM S W t ω) z₁ up₁ with hrG₁
  set D : Pair Λ M := ⟨S, ψ₂, ψ₁, fr, sb⟩ with hD
  have hbv : bv ω = D.bvec rG₂ rG₁ := by
    obtain ⟨e2, e1⟩ := hG sb le_rfl hsb
    simp only [bv, Pair.bvec, Pair.Xb, D, e1, e2]
  have hY : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 → Y₀ s ω = D.Y rG₂ rG₁ s := by
    intro s h1 h2
    obtain ⟨e2, e1⟩ := hG s h1 h2
    simp only [Y₀, Pair.Y, D, e1, e2]
  have hft : ∀ s : ℝ≥0, D.ft rG₂ rG₁ s = fr + ((1 - s : ℝ) : ℂ) • bv ω := by
    intro s
    rw [hbv]
    simp only [Pair.ft, Pair.bvec, D, adaptedTest_eq]
  have hZ1 : ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 → Z s ω = (bv ω, Y₀ s ω) := by
    intro s h1 h2
    have h2' : s ≤ 2 := h2.trans one_le_two
    simp [Z, h1, h2']
  -- the martingale part at time one
  have h0 := hφ' sb le_rfl (WithTop.coe_le_coe.2 hsb)
  simp only [timeIntegral, intervalIntegral.integral_same, add_zero, left_eq_add] at h0
  have h1 := hφ' 1 hsb le_rfl
  have hdrift : timeIntegral (fun s => fderiv ℝ (phi fr) ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
      (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (phi fr)) ((s : ℝ), Z s ω) ((0 : ℝ), BZ i s ω) ((0 : ℝ), BZ i s ω)) sb 1 =
      timeIntegral (fun s => D.drift rG₂ rG₁ s) sb 1 := by
    unfold timeIntegral
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsb' : (sb : ℝ) ≤ 1 := by exact_mod_cast hsb
    rw [Set.uIcc_of_le (by simpa using hsb')] at hs
    have hs0 : 0 ≤ s := sb.coe_nonneg.trans hs.1
    have hu1 : sb ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]
      exact hs.1
    have hu2 : s.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0, NNReal.coe_one]
      simpa using hs.2
    dsimp only
    rw [hZ1 _ hu1 hu2]
    simp only [BZ, fderiv_fderiv_phi, Finset.sum_const_zero, smul_zero, add_zero]
    have hdz : DZ s.toNNReal ω = ((0 : Λ → ℂ), dr₀ s.toNNReal ω) := by
      simp [DZ, cut, hu1, hu2]
    rw [hdz, fderiv_phi_drift]
    obtain ⟨e2, e1⟩ := hG _ hu1 hu2
    simp only [Pair.drift, hft, ← rowPair_add_left, hbv, dr₀, hY _ hu1 hu2, Pair.Y, D, e1, e2]
  have hmart : D.mart rG₂ rG₁ = Nφ 1 ω - Nφ sb ω := by
    rw [h0, sub_zero]
    have hp1 : phi fr (((1 : ℝ≥0) : ℝ), Z 1 ω) = rowPair (D.Y rG₂ rG₁ 1) fr := by
      rw [hZ1 1 hsb le_rfl, hY 1 hsb le_rfl]
      simp [phi]
    have hpb : phi fr ((sb : ℝ), Z sb ω) = rowPair (D.Y rG₂ rG₁ sb) (D.ft rG₂ rG₁ sb) := by
      rw [hZ1 sb le_rfl hsb, hY sb le_rfl hsb, hft]
      rfl
    rw [hp1, hpb, hdrift] at h1
    unfold Pair.mart
    rw [h1]
    ring
  -- the bracket on `[s_b, 1]`
  have hbr : ∀ ℓ : ℂ →ₗ[ℝ] ℝ, (∀ z : ℂ, ℓ z ^ 2 ≤ ‖z‖ ^ 2) →
      timeIntegral (fun s => ∑ i, ℓ ({ω' | sb ≤ s ∧ (s : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)}.indicator
        (fun ω' => fderiv ℝ (phi fr) ((s : ℝ), Z s ω') ((0 : ℝ), BZ i s ω')) ω) ^ 2) sb 1 ≤ K ^ 2 := by
    intro ℓ hℓ
    have hsb' : (sb : ℝ) ≤ 1 := by exact_mod_cast hsb
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (sb : ℝ)) (b := ((1 : ℝ≥0) : ℝ))
      (C := V) (f := fun s : ℝ => ∑ i, ℓ ({ω' | sb ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤
        ((1 : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun ω' => fderiv ℝ (phi fr) ((s.toNNReal : ℝ), Z s.toNNReal ω')
          ((0 : ℝ), BZ i s.toNNReal ω')) ω) ^ 2) ?_
    · refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hb.trans ?_))
      rw [NNReal.coe_one, abs_of_nonneg (by linarith)]
      exact hV
    · intro s hs
      rw [Set.uIoc_of_le (by simpa using hsb')] at hs
      have hs0 : 0 ≤ s := sb.coe_nonneg.trans hs.1.le
      have hu1 : sb ≤ s.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]
        exact hs.1.le
      have hu2 : s.toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0, NNReal.coe_one]
        simpa using hs.2
      have hind : ω ∈ {ω' | sb ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)} :=
        ⟨hu1, WithTop.coe_le_coe.2 hu2⟩
      have hlive : ω ∈ {ω' | sb ≤ s.toNNReal ∧ s.toNNReal ≤ 1 ∧ (s.toNNReal : WithTop ℝ≥0) ≤ ⊤} :=
        ⟨hu1, hu2, le_top⟩
      simp only [Set.indicator_of_mem hind, hZ1 _ hu1 hu2, BZ, Bn, Set.indicator_of_mem hlive, fderiv_phi_noise]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      refine le_trans (Finset.sum_le_sum fun i _ => hℓ _) (le_of_eq_of_le ?_ (hvar _ hu1 hu2))
      obtain ⟨e2, e1⟩ := hG _ hu1 hu2
      simp only [Pair.var, ← hft, D, e1, e2]
  rcases re_or_im_of_lt_norm (hmart ▸ hbig) with h | h
  · refine Or.inl ⟨Set.mem_univ _, 1, hsb, le_rfl, ?_, hbr Complex.reLm fun z => ?_⟩
    · simpa using h
    · simp only [Complex.reLm_coe, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg z.im]
  · refine Or.inr ⟨Set.mem_univ _, 1, hsb, le_rfl, ?_, hbr Complex.imLm fun z => ?_⟩
    · simpa using h
    · simp only [Complex.imLm_coe, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg z.re]

end QD.Lib.RowsTestCore
