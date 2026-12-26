module

public import QD.Statements.M3.M2Locality
public import QD.Statements.M1.M1Sums
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M6.M6Group
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1NormsClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Proofs.M6Relative.Assemble
public import QD.Proofs.M6Relative.RealDoubling

/-!
# Lemma 10.7: the real part at `η = 0` (Steps 1–5 for `𝒞`)

`part_real'`: the constants in the order of the statement: `C_pr` and the `C` of `M6ToStopClaim` (`real_path`), the
precision
`p₂ = 3b + 18` and Lemma 7.10 at it (`q₂, C_{p,2}, C₂`), then `p₁ = 16(2b + 3 + C₂) + 1` and Lemma 7.10 at it
(`q₁, C_{p,1}, C₁`), `q₀ = max(10003, 2000(max(q₁, q₂) + 4b + 2))`, then `K` (`M6EntriesClaim`, `real_path`) and
`C_q = max(2bκ + 13, realFin)`, `c = 1/2`, `M₀` (`real_M₀`). For `n = 0` the matrices are empty; for `η > 0` the clause is
void; if the start is above the cap the live set is empty. Otherwise the doubling intervals that start before the final
time are at most `C_b(1 + log M) + 1` (`M6TraceClaim`), each is `real_doubling`, and the union bound is `real_count`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

/-- The conditions on `M`. -/
lemma real_M₀ {Cp₁ C₁ Cp₂ C₂ C Cpos Cpr q q₁ q₂ b CH cF c₀ Cb : ℝ} (hCp₁ : 0 ≤ Cp₁) (hC₁ : 0 < C₁) (hcF : 0 < cF)
    (hCH : 0 ≤ CH) (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → 9 + 2 * (Cp₂ * 3 ^ C₂) ≤ (M : ℝ) ∧
      Cp₁ * (1 + Real.log M) ^ C₁ + 1 ≤ (M : ℝ) ^ (0.001 : ℝ) ∧ 20 + 4 * C + 1 ≤ (M : ℝ) ∧
      54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) ∧
      2 * (max q₁ q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M ∧
      (M : ℝ) ^ (-0.49 : ℝ) ≤ c₀ ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256 ∧ 2 * Cb + 9 ≤ (M : ℝ) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk : 0 < cF / (1 + 2 * CH * (4 * C + 1)) := div_pos hcF (by positivity)
  have hlin := Filter.Tendsto.const_mul_atTop hk hN
  have h0 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hN
  have hev := ((((((hN.eventually_ge_atTop (9 + 2 * (Cp₂ * 3 ^ C₂))).and (real_small hCp₁ hC₁)).and
    (hN.eventually_ge_atTop (20 + 4 * C + 1))).and (hN.eventually_ge_atTop (54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2)))).and
    (hlin.eventually_ge_atTop (2 * (max q₁ q₂ + 3 + b) + Real.log (2 * (4 * C + 1))))).and
    ((h0.eventually (ge_mem_nhds hc₀)).and (h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))))).and
    (hN.eventually_ge_atTop (2 * Cb + 9))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩, h8⟩ := hM₁ M hM
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- On an empty cube every relative norm vanishes. -/
lemma relNorm_empty {Λ : Finset (Fin 3 → ℤ)} [IsEmpty Λ] (Φ Y : Matrix Λ Λ ℂ) : relNorm Φ Y = 0 := by
  rw [show Y = 0 from Matrix.ext fun i => isEmptyElim i]
  exact QD.Lib.Transforms.relNorm_zero Φ

/-- The difference of the clause `realClause` is the difference of the comparison matrices of the data. -/
lemma clause_eq_compData (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) {M : ℕ} (E : ℝ) (s sa : ℝ≥0)
    (H₁ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₀ : Λ → ℂ) :
    comparisonC (transformT (cellAverage (M6.singletonGrid Λ)) (1 - s) 0
        (vStarPair (if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E)
          (conj (if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E))) (traceGap g₁ fun x => conj (g₁ x)))
        (transfer (walkMatrix cd Λ) (1 - s) (twoRes (shiftedResolvent H₁ (walkMatrix cd Λ) s ⟨E, 0⟩ g₁)
          (shiftedResolvent H₁ (walkMatrix cd Λ) s ⟨E, 0⟩ g₁)ᴴ)) -
      comparisonC (transformT (cellAverage (M6.singletonGrid Λ)) (1 - s) 0
        (vStarPair (if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E)
          (conj (if 0 < (0 : ℝ) then scStieltjes ⟨E, 0⟩ else mscBoundary E))) (traceGap g₀ fun x => conj (g₀ x)))
        (transfer (walkMatrix cd Λ) (1 - s) (continuation (walkMatrix cd Λ) (s - sa)
          (twoRes (shiftedResolvent H₀ (walkMatrix cd Λ) sa ⟨E, 0⟩ g₀)
            (shiftedResolvent H₀ (walkMatrix cd Λ) sa ⟨E, 0⟩ g₀)ᴴ))) =
      compData cd Λ (M6.singletonGrid Λ) E s H₁ g₁ s - compData cd Λ (M6.singletonGrid Λ) E sa H₀ g₀ s := by
  have hc : ∀ X : Matrix Λ Λ ℂ, continuation (walkMatrix cd Λ) ((s : ℝ) - s) X = X := fun X => by
    rw [sub_self]
    simp [continuation]
  rw [ite_eq_right (lt_irrefl (0 : ℝ)), ← pairStar_real]
  unfold compData
  rw [hc]

/-- **The real part at `η = 0`** (Steps 1–5 for `𝒞`). -/
theorem part_real' : QD.M2Entries.Stmt → QD.M1Sums.Stmt → QD.M2Cancellation.Stmt → QD.M2Continuation.Stmt →
    QD.M2Derivatives.Stmt → QD.M2Ito.Stmt → QD.M2Locality.Stmt → QD.M2Maximal.Stmt → QD.M2Mesh.Stmt → QD.M6Group.Stmt →
    QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.M1FloorClaim.Stmt → QD.M1NormsClaim.Stmt → QD.M6EntriesClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → Part realClause := by
  intro h1 _ h3 h4 h5 h6 h7 _ h9 _ _ _ h13 _ h15 h16 h17 h18 h19 _ h21 h22 h23 h24 a b' ha hab hb' cstar hcs
    hcs' A hA
  obtain ⟨Cpr₀, hCpr₀, hRP⟩ := real_path h17 h15 ha hab hb' hcs hcs' hA
  obtain ⟨Ch, κ, Cd, Cm, cF, hCh, hκ, hCd, hCm, hcF, hDbl⟩ :=
    real_doubling h6 h4 h23 h24 h3 h1 h13 h16 h9 h5 h21 h19 hcs hcs' ha hab hb'
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨C, hC, hRP2⟩ := hRP Cpr hCpr
  obtain ⟨Cb, hCb, hCbk⟩ := h18.2.1 b hb
  have hK1 : (1 : ℝ) ≤ 2 * b + 1 := by linarith
  have hA1 : (1 : ℝ) ≤ 20 + C := by linarith
  obtain ⟨q₂, hq₂, Cp₂, C₂, hCp₂, hC₂, hL₂⟩ := real_loc h7 hcs hcs' ha hab hb' hK1 hA1 (p := 3 * b + 18) (by linarith)
  obtain ⟨q₁, hq₁, Cp₁, C₁, hCp₁, hC₁, hL₁⟩ :=
    real_loc h7 hcs hcs' ha hab hb' hK1 hA1 (p := 16 * (2 * b + 3 + C₂) + 1) (by positivity)
  refine ⟨max 10003 (2000 * (max q₁ q₂ + 4 * b + 2)), le_max_left _ _, fun q hq Cmom Cop hCmom hCop => ?_⟩
  have hq10 : 10003 ≤ q := (le_max_left _ _).trans hq
  have hq2 : 2000 * (max q₁ q₂ + 4 * b + 2) ≤ q := (le_max_right _ _).trans hq
  obtain ⟨K₀, hK₀, M₀P, hRP3⟩ := hRP2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq10 b hb
  -- the lower bound of `Im m` on `[a, b']`
  have hA2 : max |a| |b'| < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hA0 : 0 ≤ max |a| |b'| := (abs_nonneg a).trans (le_max_left _ _)
  have hc₀ : 0 < √(4 - max |a| |b'| ^ 2) / 2 := div_pos (Real.sqrt_pos.2 (by nlinarith)) two_pos
  obtain ⟨M₁, hM₁⟩ := real_M₀ (Cp₂ := Cp₂) (C₂ := C₂) (Cpos := Cpos) (Cpr := Cpr) (q := q) (q₁ := q₁) (q₂ := q₂)
    (b := b) (Cb := Cb) hCp₁.le hC₁ hcF hCH.le hC.le hc₀
  refine ⟨max (2 * b * κ + 3 + 10) (realFin Ch Cm Cd κ (√(4 - max |a| |b'| ^ 2) / 2) K₀), 1 / 2,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), by norm_num, max M₀P M₁,
    fun M hM n hlogn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  obtain ⟨hMo, hMs, hMC, hMpos, hMf, hεc₀, hε256, hMCb⟩ := hM₁ M ((le_max_right _ _).trans hM)
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  -- `η > 0`: the clause is void
  by_cases hη0 : η = 0
  swap
  · have e : Bad realClause M n Λ cd E η b A Cpr q CH Cpos Cmom Cop
        (max (2 * b * κ + 3 + 10) (realFin Ch Cm Cd κ (√(4 - max |a| |b'| ^ 2) / 2) K₀)) W gp = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω fun _ _ _ _ _ _ h0 => absurd h0 hη0
    rw [e, measure_empty]
    exact zero_le
  subst hη0
  -- `n = 0`: the matrices are empty
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0
    have hcard : Fintype.card Λ = 0 := by rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; rfl
    have : IsEmpty Λ := Fintype.card_eq_zero_iff.1 hcard
    have e : Bad realClause M 0 Λ cd E 0 b A Cpr q CH Cpos Cmom Cop
        (max (2 * b * κ + 3 + 10) (realFin Ch Cm Cd κ (√(4 - max |a| |b'| ^ 2) / 2) K₀)) W gp = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω fun _ _ _ _ _ _ _ => by
        rw [relNorm_empty]
        exact zero_le
    rw [e, measure_empty]
    exact zero_le
  -- the start
  by_cases hstart : heightLength 1 0 ≤ min ((M : ℝ) ^ b) (A * n)
  swap
  · have e : Bad realClause M n Λ cd E 0 b A Cpr q CH Cpos Cmom Cop
        (max (2 * b * κ + 3 + 10) (realFin Ch Cm Cd κ (√(4 - max |a| |b'| ^ 2) / 2) K₀)) W gp = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs => absurd ?_ hstart
      have h1 : heightLength (1 - ((0 : ℝ≥0) : ℝ)) 0 ≤ min ((M : ℝ) ^ b) (A * n) := (hs 0 zero_le).2.2.1
      rw [NNReal.coe_zero, sub_zero] at h1
      exact h1
    rw [e, measure_empty]
    exact zero_le
  -- the stopped path
  obtain ⟨σ, gs, hσ, hlive, -, hT1, hae⟩ :=
    hRP3 M ((le_max_left _ _).trans hM) n hlogn Λ hΛ cd hcd hdeg E hEa hEb 0 rfl hstart Ω mΩ P ℱ W hW gp
  have hW' : IsBrownianFamily P ℱ.rightCont W := h22 Ω mΩ P ℱ _ W hW
  have hae' := hae.mono fun ω hω => hω.2.2
  have hh1 : heightLength 1 0 = 1 := by simp [heightLength]
  have hHs : 1 ≤ min ((M : ℝ) ^ b) (A * n) := hh1 ▸ hstart
  have hTM : (((M : ℝ) ^ b) ^ 2)⁻¹ ≤ 1 - min 1 (1 + 0 - (min ((M : ℝ) ^ b) (A * n) ^ 2)⁻¹) := by
    have h1 : (((M : ℝ) ^ b) ^ 2)⁻¹ ≤ (min ((M : ℝ) ^ b) (A * n) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (min_le_left _ _) 2)
    have h2 := min_le_right 1 (1 + 0 - (min ((M : ℝ) ^ b) (A * n) ^ 2)⁻¹)
    linarith
  have hEA : |E| ≤ max |a| |b'| := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hEa).trans ((neg_le_abs a).trans (le_max_left _ _))
  have hc₀E : √(4 - max |a| |b'| ^ 2) / 2 ≤ (mscOf ⟨E, 0⟩).im := by
    rw [mscOf_real, QD.Lib.BranchRegularity.mscBoundary_im]
    have : E ^ 2 ≤ max |a| |b'| ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg E) hEA 2
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) two_pos.le
  have hDk := hDbl hb hL₁ hL₂ rfl rfl hq₁ hq₂ hCp₁.le hC₁ hCp₂.le hC₂ hK₀ hCH.le (by linarith) hCpr0 hq2
    (by linarith) hΛ hn1 hcd hdeg hMo hMs hMC hMpos hMf hlogn ⟨hEa, hEb⟩ hc₀ hc₀E hεc₀ hε256 hW' σ hσ gs hT1 hTM hae'
  choose Ek hPk hEk using hDk
  -- the union over the doubling intervals
  have hbad : Bad realClause M n Λ cd E 0 b A Cpr q CH Cpos Cmom Cop
      (max (2 * b * κ + 3 + 10) (realFin Ch Cm Cd κ (√(4 - max |a| |b'| ^ 2) / 2) K₀)) W gp ≤ᵐ[P]
      ⋃ k ∈ Finset.range (⌊Cb * (1 + Real.log M)⌋₊ + 1), Ek k := by
    filter_upwards [ae_all_iff.2 hEk] with ω hEω hbadω
    by_contra hnot
    refine hbadω fun s hs sa hsa hk hh _ => ?_
    obtain ⟨k, hk⟩ := hk
    obtain ⟨hsσ, heq⟩ := hlive ω s hs
    have hs1 : (s : ℝ) < 1 := (hs s le_rfl).2.1 rfl
    have hsa1 : (sa : ℝ) < 1 := lt_of_le_of_lt (NNReal.coe_le_coe.2 hsa) hs1
    have hk' : heightLength (1 - sa) 0 = heightLength 1 0 * 2 ^ k := by
      have : heightLength (1 - (sa : ℝ)) 0 = heightLength (1 - ((0 : ℝ≥0) : ℝ)) 0 * 2 ^ k := hk
      rwa [NNReal.coe_zero, sub_zero] at this
    have hsaℓ := doubling_start le_rfl (by linarith : 0 < 1 - (sa : ℝ) + 0) hk'
    have hsa' : 1 - (sa : ℝ) = 1 / 4 ^ k := by
      rw [add_zero, add_zero] at hsaℓ
      exact hsaℓ
    have hkK : k ∈ Finset.range (⌊Cb * (1 + Real.log M)⌋₊ + 1) := by
      obtain ⟨-, -, h3, -⟩ := hs sa hsa
      have h4 : heightLength 1 0 * 2 ^ k ≤ (M : ℝ) ^ b := by
        rw [← hk']
        exact h3.trans (min_le_left _ _)
      have h5 := hCbk M hM1 0 le_rfl zero_le_one k h4
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h5))
    have hnk : ω ∉ Ek k := fun h => hnot (Set.mem_biUnion hkK h)
    have hX := hEω k hnk s sa hsa hsσ hsa' hh
    rw [heq s le_rfl, heq sa hsa] at hX
    refine le_trans (le_of_eq (congrArg (relNorm (energyForm (walkMatrix cd Λ) (1 - s) 0))
      (clause_eq_compData cd Λ E s sa (hermitianBM (walkMatrix cd Λ) W s ω) (hermitianBM (walkMatrix cd Λ) W sa ω)
        (gp s ω) (gp sa ω)))) (hX.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (measure_mono_ae hbad).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hPk k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((real_count hCb.le hMCb (by positivity)).trans ?_)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) + M := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (Real.exp_pos _).le

end QD.M6Relative
