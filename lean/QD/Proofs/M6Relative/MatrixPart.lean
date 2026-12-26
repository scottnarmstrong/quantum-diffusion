module

public import QD.Statements.M6.M6EntriesClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Lib.RangeOne
public import QD.Proofs.M6Relative.Unit
public import QD.Proofs.M6Relative.Path
public import QD.Proofs.M6Relative.MatrixSetup
public import QD.Proofs.M6Relative.MatrixRun

/-!
# Lemma 10.7: the matrix part of the distance (Steps 1–2 for `h₀⁻²𝒴`)

The path is followed up to the exit from the closed set of inputs with a solution satisfying the stopping bounds, closed under
the conditions of the matrix part (`matrixCond`). On each doubling interval `[s_k, s'_k]`, `1 - s_k + η = (1 + η)/4^k`,
`s'_k = min(T, s_k + 3(1 - s_k + η)/4)`, the continued matrix is controlled by `matrix_run`; at most `C_b(1 + log M) + 1`
intervals start before the final time (`M6TraceClaim`), and the union bound gives the exceptional probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

section

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One doubling interval** `[s_k, s'_k]`: off an event of probability `≤ 2n³e^{-M^{0.96}/2}`, the continued matrix
from `s_k` stays close to the matrix along the stopped path (proof of Lemma 10.7). -/
theorem interval_bound (hCont : QD.M2Continuation.Stmt) (hMax : QD.M6MaximumClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM1 : 1 ≤ M) {E η : ℝ} (hEa : a ≤ E) (hEb : E ≤ b')
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {m : ℂ} (hm2 : ‖m‖ ^ 2 * (1 + η) ≤ 1) (hm0 : m ≠ 0) {ε K Cf : ℝ} (hε : ε ≤ 1 / 8)
    (hK : 0 < K) (hCf : Cf = 24576 * K + 524288 * K ^ 2) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hbase : ∀ t : ℝ, t ≤ T → 0 < 1 - t + η) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW' : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ)
    (hgoodT : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T → t ≤ σ ω →
      let S := walkMatrix cd Λ
      let G := shiftedResolvent (hermitianBM S W t ω) S t ⟨E, η⟩ (gs t ω)
      (if 0 < η then IsUpperSolution (hermitianBM S W t ω) S t ⟨E, η⟩ (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t E (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      (1 - t + η) * ‖twoRes G Gᴴ - walkKernel S t m (conj m)‖ ≤ ε ∧
      √(familyVariance fun ι : CubeDirection Λ M => pairNoise S t G Gᴴ ι) ≤ K * heightLength (1 - t) η ^ 3 / M ∧
      ‖∑ r : Root Λ, pairRootDrift S t G Gᴴ r‖ ≤ K * heightLength (1 - t) η ^ 4 / (M : ℝ) ^ 2) (k : ℕ) :
    ∃ Ek : Set Ω, P Ek ≤ ENNReal.ofReal (((n ^ 3 : ℕ) + (n ^ 3 : ℕ) : ℝ) *
      Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ Ek → ∀ s sa : ℝ≥0, sa ≤ s → s ≤ σ ω → (s : ℝ) ≤ T → 1 - (sa : ℝ) + η = (1 + η) / 4 ^ k →
        heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η →
        (1 - s + η) * ‖twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s ⟨E, η⟩ (gs s ω))
          (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W s ω) (walkMatrix cd Λ) s ⟨E, η⟩ (gs s ω))ᴴ -
          continuation (walkMatrix cd Λ) (s - sa)
          (twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W sa ω) (walkMatrix cd Λ) sa ⟨E, η⟩ (gs sa ω))
            (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W sa ω) (walkMatrix cd Λ) sa ⟨E, η⟩ (gs sa ω))ᴴ)‖ ≤
          Cf * (M : ℝ) ^ (-0.52 : ℝ) := by
  set ℓ : ℝ := (1 + η) / 4 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 + η := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  by_cases hkT : 1 + η - ℓ ≤ T
  swap
  · refine ⟨∅, by rw [measure_empty]; exact zero_le, ae_of_all _ fun ω _ s sa hsa _ hsT hsa' _ => ?_⟩
    exfalso
    have : (sa : ℝ) ≤ s := hsa
    exact hkT (by linarith only [this, hsT, hsa', hℓ])
  set s₀ : ℝ≥0 := (1 + η - ℓ).toNNReal with hs₀
  have hs₀c : (s₀ : ℝ) = 1 + η - ℓ := Real.coe_toNNReal _ (by linarith)
  set s₁ : ℝ≥0 := (min T (1 + η - ℓ + 3 / 4 * ℓ)).toNNReal with hs₁
  have hs₁c : (s₁ : ℝ) = min T (1 + η - ℓ + 3 / 4 * ℓ) :=
    Real.coe_toNNReal _ (le_min hT0 (by linarith))
  have hs01 : s₀ ≤ s₁ := by
    rw [← NNReal.coe_le_coe, hs₀c, hs₁c]
    exact le_min hkT (by linarith)
  have hs₁T : (s₁ : ℝ) ≤ T := hs₁c ▸ min_le_left _ _
  have hlen1 : 4 * ((s₁ : ℝ) - s₀) ≤ 3 * (1 - s₀ + η) := by
    rw [hs₀c, hs₁c]
    have := min_le_right T (1 + η - ℓ + 3 / 4 * ℓ)
    linarith
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
      let S := walkMatrix cd Λ
      let G := shiftedResolvent (hermitianBM S W t ω) S t ⟨E, η⟩ (gs t ω)
      (if 0 < (⟨E, η⟩ : ℂ).im then IsUpperSolution (hermitianBM S W t ω) S t ⟨E, η⟩ (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t (⟨E, η⟩ : ℂ).re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      (1 - t + (⟨E, η⟩ : ℂ).im) * ‖twoRes G Gᴴ - walkKernel S t m (conj m)‖ ≤ ε ∧
      √(familyVariance fun ι : CubeDirection Λ M => pairNoise S t G Gᴴ ι) ≤
        K * heightLength (1 - t) (⟨E, η⟩ : ℂ).im ^ 3 / M ∧
      ‖∑ r : Root Λ, pairRootDrift S t G Gᴴ r‖ ≤ K * heightLength (1 - t) (⟨E, η⟩ : ℂ).im ^ 4 / (M : ℝ) ^ 2 := by
    filter_upwards [hgoodT] with ω hω t _ ht1 htσ
    exact hω t ((NNReal.coe_le_coe.2 ht1).trans hs₁T) htσ
  have hs₁1 : (s₁ : ℝ) ≤ 1 := hs₁T.trans hT1
  have hpos1 : 0 < 1 - (s₁ : ℝ) + (⟨E, η⟩ : ℂ).im := hbase _ hs₁T
  obtain ⟨Ek, hPk, hk⟩ := matrix_run hCont hMax hcs hcs' ha hab hb' hΛ cd hcd hdeg hM1 ⟨E, η⟩ ⟨hEa, hEb⟩ hη0 hη1 hm2
    hm0 hε hK hW' σ hσ gs s₀ s₁ hs01 hs₁1 hpos1 hlen1 hgood
  refine ⟨Ek, ?_, ?_⟩
  · rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ] at hPk
    exact hPk
  · filter_upwards [hk] with ω hω hnot s sa hsa hsσ hsT hsaℓ hh
    have hsa0 : sa = s₀ := by
      rw [← NNReal.coe_inj, hs₀c]
      linarith only [hsaℓ, hℓ]
    subst hsa0
    have hpos : 0 < 1 - (s : ℝ) + η := hbase s hsT
    obtain ⟨-, hd⟩ := doubling_time (NNReal.coe_le_coe.2 hsa) hpos hh
    have hs1 : s ≤ s₁ := by
      rw [← NNReal.coe_le_coe, hs₁c]
      refine le_min hsT ?_
      have hl : 0 < 1 - ((s₀ : ℝ≥0) : ℝ) + η := by linarith
      rw [← div_eq_mul_inv, div_le_iff₀ hl] at hd
      rw [hs₀c] at hd
      linarith
    have := hω hnot s hsa hs1 hsσ
    rw [hCf]
    exact this

end

/-- **The matrix part** `(τ + η)‖X_s - 𝒴_{s - s_a}(X_{s_a})‖ ≤ C_qM^{-0.516}` of the distance. -/
theorem part_matrix' (hCont : QD.M2Continuation.Stmt) (hEnt : QD.M6EntriesClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hStop : QD.M6ToStopClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt) (hRC : QD.BrownianRightCont.Stmt) :
    Part matrixClause := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprE, hCprE, hE1⟩ := hEnt a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprE CprT, hCprE.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprE.trans (le_max_left _ _)).trans hCpr
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  obtain ⟨Cb, hCb, hCbk⟩ := hTr.2.1 b hb
  refine ⟨10003, le_rfl, fun q hq Cmom Cop hCmom hCop => ?_⟩
  obtain ⟨K, hK, M₀E, hE2⟩ := hE1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀C, hC3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq
    b hb
  clear hE1 hT1 hT2 hEnt hStop hTr
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1 := by
    have h1 : Filter.Tendsto (fun M : ℕ => 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (nhds 0) := by
      have h2 := ((tendsto_rpow_neg_atTop (y := 0.49) (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4 * C ^ 2 / c)
      rw [mul_zero] at h2
      exact h2
    exact Filter.eventually_atTop.1 (h1.eventually_lt_const one_pos)
  obtain ⟨M₂, hM₂⟩ := eventually_small
  let Cf : ℝ := 24576 * K + 524288 * K ^ 2
  have hCf0 : 0 ≤ Cf := by
    change 0 ≤ 24576 * K + 524288 * K ^ 2
    positivity
  refine ⟨Cf + 5, 1 / 2, by linarith only [hCf0], by norm_num, max M₀E (max M₀T (max M₀C (max M₁ (max M₂ ⌈2 * Cb + 2⌉₊)))),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  have hME : M₀E ≤ M := le_trans (le_max_left _ _) hM
  have hMT : M₀T ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hMC : M₀C ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM))
  have hM' : max M₁ (max M₂ ⌈2 * Cb + 2⌉₊) ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM))
  have hM1' : M₁ ≤ M := le_trans (le_max_left _ _) hM'
  have hM2' : M₂ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM')
  have hMb : 2 * Cb + 2 ≤ (M : ℝ) := Nat.ceil_le.1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM'))
  have hM1r : (1 : ℝ) ≤ M := by linarith only [hMb, hCb]
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  have hM0 : 0 < M := hM1
  have hMr : (0 : ℝ) < M := by linarith only [hM1r]
  have hε256 := hM₂ M hM2'
  have hε0 : 0 ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg hMr.le _
  have hε1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := by linarith only [hε256]
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  let Hs : ℝ := min ((M : ℝ) ^ b) (A * n)
  let S : Matrix Λ Λ ℝ := walkMatrix cd Λ
  let z : ℂ := ⟨E, η⟩
  let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
  -- the start
  by_cases hstart : heightLength 1 η ≤ Hs
  swap
  · have e : Bad matrixClause M n Λ cd E η b A Cpr q CH Cpos Cmom Cop (Cf + 5) W gp = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs => absurd ?_ hstart
      have h1 : heightLength (1 - ((0 : ℝ≥0) : ℝ)) η ≤ min ((M : ℝ) ^ b) (A * n) := (hs 0 zero_le).2.2.1
      rw [NNReal.coe_zero, sub_zero] at h1
      exact h1
    rw [e, measure_empty]
    exact zero_le
  have hHs0 : 0 < Hs := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith only [hη0]) _) hstart
  have hiff : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 2 : ℝ)) ≤ Hs ↔ (Hs ^ 2)⁻¹ ≤ x) := by
    intro x hx
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 hx) hHs0,
      Real.le_sqrt (inv_nonneg.2 hHs0.le) hx.le, inv_pow]
  have hinv0 : 0 < (Hs ^ 2)⁻¹ := inv_pos.2 (pow_pos hHs0 2)
  let T : ℝ := min 1 (1 + η - (Hs ^ 2)⁻¹)
  have hT0 : 0 ≤ T := le_min zero_le_one (by linarith only [(hiff (1 + η) (by linarith only [hη0])).1 hstart])
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTlow : (Hs ^ 2)⁻¹ ≤ 1 - T + η := by
    have := min_le_right 1 (1 + η - (Hs ^ 2)⁻¹)
    linarith only [this]
  have hTbase : 0 < 1 - T + η := hinv0.trans_le hTlow
  have hTη : η = 0 → T < 1 := fun h0 => by linarith only [h0, hTlow, hinv0]
  -- the walk and the semicircle value
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg x y
  have hS1 : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  obtain ⟨-, -, -, hSnorm, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cd) (Λ := Λ) hcd0 hdeg
  let A' : ℝ := max |a| |b'|
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hEa).trans ((neg_le_abs a).trans (le_max_left _ _))
  obtain ⟨hm1, hm2, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 (m := m) rfl
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hmim
    have : 0 < (4 - A' ^ 2) / 64 := by
      have hA0 : 0 ≤ A' := (abs_nonneg E).trans hEA
      apply div_pos _ (by norm_num)
      nlinarith only [hA2, hA0]
    exact absurd hmim (not_le.2 (Real.sqrt_pos.2 this))
  have hlam : T < ‖walkLambda m (conj m)‖ := by
    have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm0
    have h1 : 1 + η ≤ ‖walkLambda m (conj m)‖ := by
      rw [walkLambda, norm_inv, norm_mul, Complex.norm_conj, le_inv_comm₀ (by linarith only [hη0]) (by positivity), ← one_div,
        le_div_iff₀ (by linarith only [hη0])]
      nlinarith only [hm2]
    linarith only [h1, hTlow, hinv0]
  have hΔ : ‖specGap z (conj z)‖ = η := by
    rw [QD.Lib.SpecGapConj.specGap_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  -- the closed set
  let ε : ℝ := (M : ℝ) ^ (-0.49 : ℝ)
  let D : Setup Λ M := ⟨S, z, m, T, ε, c, C⟩
  let Ok : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop := fun t H' g =>
    (if 0 < η then IsUpperSolution H' S t z g else IsPositiveBranch H' S t E g) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m H' g
  let F : Set (Unknowns Λ M) := closure (okSet S z T Ok)
  have hlenEq : ∀ t : ℝ, t ≤ T → D.len t = heightLength (1 - t) η := fun t ht => D.len_eq ht
  have hbase : ∀ t : ℝ, t ≤ T → 0 < 1 - t + η := fun t ht => by linarith only [ht, hTlow, hinv0]
  have hlenSq : ∀ t : ℝ, t ≤ T → D.len t ^ 2 = (1 - t + η)⁻¹ := fun t ht => by
    rw [hlenEq t ht]
    exact QD.Lib.HeightLength.heightLength_sq (hbase t ht)
  have hlenB : ∀ t, D.len t ≤ Hs := by
    intro t
    have hmin := min_le_right t T
    have h1 : (Hs ^ 2)⁻¹ ≤ 1 - min t T + η := by linarith only [hmin, hTlow]
    have h2 := (hiff _ (hinv0.trans_le h1)).2 h1
    exact h2
  have hm2' : ∀ g : Λ → ℂ, (∀ x, ‖g x - D.m‖ ≤ D.ε) → ‖g‖ ≤ 2 := by
    intro g hg
    refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun x => ?_
    have h1 := norm_le_norm_add_norm_sub' (g x) m
    have h2 : ‖g x - m‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) := hg x
    linarith only [h1, h2, hm1, hε1]
  -- the stopping bounds give the basic conditions and the conditions of the matrix part
  have hstopAt : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : CubeDirection Λ M → ℝ, ∀ g : Λ → ℂ, Ok t (input S v) g →
      D.Base t (input S v) g (shiftedResolvent (input S v) S t z g)
        (traceSolve S t (shiftedResolvent (input S v) S t z g)) ∧
      (t, v, g, shiftedResolvent (input S v) S t z g, traceSolve S t (shiftedResolvent (input S v) S t z g)) ∈
        matrixCond (M := M) S η m T ε K D.len := by
    intro t ht0 htT v g ⟨hbr, hstop⟩
    have ht1 : t ≤ 1 := htT.trans hT1
    have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hheight : heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n) := hlenEq t htT ▸ hlenB t
    have hH' := isHermitian_input S v
    have hR := QD.Lib.RangeOne.isRangeOne_sum_direction S v
    have hsol : SolvesShifted (input S v) S t z g := by
      by_cases hpos : 0 < η
      · rw [ite_eq_left hpos] at hbr
        exact hbr.2.1
      · rw [ite_eq_right hpos] at hbr
        have hz' : z = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 hpos) hη0)
        exact hz' ▸ hbr.2.1
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ :=
      hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight (input S v) hH' hR g hbr hstop
    obtain ⟨-, hfam⟩ := hE2 M hME n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight (input S v) hH' hR g hbr
      hstop _ (Or.inr rfl)
    obtain ⟨hv, hdr⟩ := hfam Finset.univ
    simp only [Finset.mem_univ, ite_true] at hv
    have hmn : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun A => rfl
    rw [hmn] at hdr
    have hlen0 : 0 < heightLength (1 - t) η := Real.rpow_pos_of_pos (hbase t htT) _
    refine ⟨base_of_bounds D htT ht1 hsol (fun hpos x => ?_) hlen0 (fun x => (hDb x).1) hGn hstop.2.2.2.1 hU hJn, ?_⟩
    · change 0 < η at hpos
      rw [ite_eq_left hpos] at hbr
      exact hbr.2.2 x
    · have hd := (distOpp_parts hε0 hstop.2.1).2.1
      rw [hΔ] at hd
      have hv' : √(familyVariance fun ι : CubeDirection Λ M => pairNoise S t (shiftedResolvent (input S v) S t z g)
          (shiftedResolvent (input S v) S t z g)ᴴ ι) ≤ K * D.len t ^ 3 / M := by
        rw [hlenEq t htT]
        exact hv
      have hdr' : ‖∑ r : Root Λ, pairRootDrift S t (shiftedResolvent (input S v) S t z g)
          (shiftedResolvent (input S v) S t z g)ᴴ r‖ ≤ K * D.len t ^ 4 / (M : ℝ) ^ 2 := by
        rw [hlenEq t htT]
        exact hdr
      exact ⟨⟨ht0, htT⟩, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), hd, hv', hdr'⟩
  clear hE2 hT3
  have hFsub : F ⊆ matrixCond (M := M) S η m T ε K D.len :=
    closure_okSet_subset (isClosed_matrixCond S hSnorm η m T ε K D.len (D.continuous_len hTbase) hlam)
      fun t v g ht0 htT hok => (hstopAt t ht0 htT v g hok).2
  have hclosed : IsClosed (D.good F) := D.isClosed_good hTbase hC.le Hs hlenB hm2' F isClosed_closure
  have hgoodOf : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v g, Ok t (input S v) g → (t, v) ∈ D.good F := fun t ht0 htT v g hok =>
    mem_good_of_ok D ht0 htT hok (hstopAt t ht0 htT v g hok).1
  have hinput0 : input S (0 : CubeDirection Λ M → ℝ) = (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    simp [input]
  obtain ⟨⟨hB0, -, hSb0⟩, -⟩ := hC3 M hMC n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  clear hC3
  have hstart0 : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good F :=
    hgoodOf 0 le_rfl hT0 0 (fun _ => m) (by rw [hinput0]; exact ⟨hB0, hSb0⟩)
  have huniq : ∀ t : ℝ, t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g' := by
    intro t htT H' hH' g g' G G' J J' h1 h2
    exact h1.unique D hM0 hSnorm hS0 hS1 hη0 hc hε0 (hM₁ M hM1') hm2' (htT.trans hT1)
      (fun h0 => lt_of_le_of_lt htT (hTη h0)) (hlenSq t htT) (hbase t htT) hH' h2
  -- the stopped path
  have hW' : IsBrownianFamily P ℱ.rightCont W := hRC Ω mΩ P ℱ _ W hW
  obtain ⟨σ, gs, hσ, hσ1, hgsC, hae⟩ := D.exists_path F hclosed hstart0 hW
  -- the five conditions along the stopped path
  have hgoodT : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T → t ≤ σ ω →
      let G := shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)
      (if 0 < η then IsUpperSolution (hermitianBM S W t ω) S t z (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t E (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      (1 - t + η) * ‖twoRes G Gᴴ - walkKernel S t m (conj m)‖ ≤ ε ∧
      √(familyVariance fun ι : CubeDirection Λ M => pairNoise S t G Gᴴ ι) ≤ K * heightLength (1 - t) η ^ 3 / M ∧
      ‖∑ r : Root Λ, pairRootDrift S t G Gᴴ r‖ ≤ K * heightLength (1 - t) η ^ 4 / (M : ℝ) ^ 2 := by
    filter_upwards [hae] with ω hω t htT htσ
    obtain ⟨G, J, hB, hFm⟩ := hgsC t ω (hω.2.2 t htσ)
    have hbr := D.branch_of_base hTbase hT1 hTη hη0 hc htT hB
    obtain ⟨hG, -⟩ := hB.spec D hη0 hc (D.len_pos hTbase t) (htT.trans hT1) fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hmc := hFsub hFm
    rw [hG] at hmc
    obtain ⟨-, -, hd, hv, hdr⟩ := hmc
    rw [hlenEq t htT] at hv hdr
    exact ⟨hbr.1, hbr.2, hd, hv, hdr⟩
  have hrun := interval_bound hCont hMax hcs hcs' ha hab hb' hΛ cd hcd hdeg hM1 hEa hEb hη0 hη1 hm2 hm0
    (hε256.trans (by norm_num)) hK rfl hT0 hT1 hbase hW' σ hσ gs hgoodT
  choose Ek hPk hEk using hrun
  -- the union over the doubling intervals
  let Kc : ℕ := ⌊Cb * (1 + Real.log M)⌋₊
  have hbad : Bad matrixClause M n Λ cd E η b A Cpr q CH Cpos Cmom Cop (Cf + 5) W gp ≤ᵐ[P]
      ⋃ k ∈ Finset.range (Kc + 1), Ek k := by
    filter_upwards [hae, ae_all_iff.2 hEk] with ω hω hEω hbadω
    by_contra hnot
    refine hbadω fun s hs sa hsa hk hh => ?_
    obtain ⟨k, hk⟩ := hk
    -- the path is good up to `s`
    have hsT : (s : ℝ) ≤ T := by
      obtain ⟨h1, h2, h3, -⟩ := hs s le_rfl
      have hb0 : 0 < 1 - (s : ℝ) + η := by
        rcases hη0.lt_or_eq with h0 | h0
        · linarith only [h1, h0]
        · have := h2 h0.symm
          linarith only [this, h0]
      have h4 := (hiff _ hb0).1 h3
      exact le_min h1 (by linarith only [h4])
    have hgv : ∀ v ≤ s, ((v : ℝ), coords W v ω) ∈ D.good F := fun v hv => by
      obtain ⟨-, -, -, h4, h5⟩ := hs v hv
      exact hgoodOf v v.coe_nonneg ((NNReal.coe_le_coe.2 hv).trans hsT) (coords W v ω) (gp v ω) ⟨h4, h5⟩
    have hsσ : s ≤ σ ω := hσ1 ω s hsT hgv
    have heq : ∀ v ≤ s, gs v ω = gp v ω := by
      intro v hv
      have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv).trans hsT
      obtain ⟨-, -, -, h4, h5⟩ := hs v hv
      obtain ⟨G, J, h, -⟩ := hgsC v ω (hgv v hv)
      exact huniq v hvT _ (isHermitian_input S _) _ _ _ _ _ _ h
        (hstopAt v v.coe_nonneg hvT (coords W v ω) (gp v ω) ⟨h4, h5⟩).1
    -- the doubling interval
    have h0 : heightLength (1 - ((0 : ℝ≥0) : ℝ)) η = heightLength 1 η := by rw [NNReal.coe_zero, sub_zero]
    have hk' : heightLength (1 - sa) η = heightLength 1 η * 2 ^ k := by
      have : heightLength (1 - (sa : ℝ)) η = heightLength (1 - ((0 : ℝ≥0) : ℝ)) η * 2 ^ k := hk
      rw [h0] at this
      exact this
    have hsaT : (sa : ℝ) ≤ T := (NNReal.coe_le_coe.2 hsa).trans hsT
    have hsaℓ := doubling_start hη0 (hbase sa hsaT) hk'
    have hkK : k ∈ Finset.range (Kc + 1) := by
      obtain ⟨-, -, h3, -⟩ := hs sa hsa
      have h4 : heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b := by
        rw [← hk']
        exact h3.trans (min_le_left _ _)
      have h5 := hCbk M hM1 η hη0 hη1 k h4
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h5))
    have hnk : ω ∉ Ek k := fun h => hnot (Set.mem_biUnion hkK h)
    have hX := hEω k hnk s sa hsa hsσ hsT hsaℓ hh
    rw [heq s le_rfl, heq sa hsa] at hX
    change ((1 - s : ℝ) + ‖specGap z (conj z)‖) * matOpNorm (_ - _) ≤ _
    rw [hΔ]
    have hpow : (M : ℝ) ^ (-0.52 : ℝ) ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1r (by norm_num)
    refine (le_of_eq_of_le ?_ hX).trans ?_
    · rfl
    · exact mul_le_mul (by linarith only) hpow (Real.rpow_nonneg hMr.le _) (by linarith only [hCf0])
  refine (measure_mono_ae hbad).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hPk k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact union_count n M hCb.le hMb (by linarith only [hCf0])

end QD.M6Relative
