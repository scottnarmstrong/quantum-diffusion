module

public import QD.Statements.M3.M2Locality
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Proofs.M6Relative.CentredUnif
public import QD.Proofs.M6Relative.CentredDoubling
public import QD.Proofs.M6Relative.CentredCount
public import QD.Proofs.M6Relative.CentredDiag

/-!
# Lemma 10.7: the relative-norm part for `C°_τ` (Steps 1–5)

Constants in the order of `Part`: `C_pr ≥` those of `shared_path` and `circ_good`; then `C` of `M6ToStopClaim` (from
`C_pr`),
`K = 2b + 1`, `A = 8 + C`; `circ_loc` at `p₂ = 17 + 3b` gives `C₂`, then `p₁ = 4 + 14(2b + 2 + C₂)` and `circ_loc` at `p₁`
gives `q₁`; `q₀ = max(10003, 2000(q₁ + 4b + 2))`; after `q` the constant `K` of `circ_good`; then `C_q`, `c = 1/2` and the
threshold `M₀`. On each configuration (`n ≥ 1`, good start) the stopped path of `shared_path` lies in the closed conditions
(`circ_good`), carries the data (`circ_path_data`), and `circ_doubling` (with `circ_horizon_unif` at every horizon, mesh
`δ = (n+M)^{-(3+2bκ)}`, `L = M^{2b}`) bounds every doubling interval; the union over the `≤ C_b(1 + log M) + 1` intervals
(`M6TraceClaim`) gives the exceptional probability (`circ_count`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.M6Path

/-- **The relative-norm part for `C°_τ`.** -/
theorem part_circ' (hEnt : QD.M2Entries.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hCont : QD.M2Continuation.Stmt)
    (hDer : QD.M2Derivatives.Stmt) (hIto : QD.M2Ito.Stmt) (hLoc : QD.M2Locality.Stmt) (hMesh : QD.M2Mesh.Stmt)
    (hFl : QD.M1FloorClaim.Stmt) (hEnt6 : QD.M6EntriesClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hStop : QD.M6ToStopClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt) (hE7 : QD.M7aExpConjClaim.Stmt)
    (hward : QD.WardPairClaim.Stmt) (hRC : QD.BrownianRightCont.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) : Part circClause := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprS, hCprS, hSP⟩ := shared_path hStop ha hab hb' hcs hcs' hA
  obtain ⟨CprG, hCprG, hG⟩ := circ_good hEnt6 hStop ha hab hb' hcs hcs' hA
  obtain ⟨Cr, cF, hCr, hcF, hH⟩ := circ_horizon_unif hEnt hFl hMax hIto hCont hFormula hEx hCanc hE7 hcs hcs' ha hab hb'
  obtain ⟨κ, Cd, Cm, hκ, hCd, hCm, hD⟩ := circ_doubling hFl hMesh hDer hCanc hcs hcs' ha hab hb'
  refine ⟨max CprS CprG, hCprS.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprS.trans (le_max_left _ _)).trans hCpr
  obtain ⟨C, hC, hG2⟩ := hG Cpr ((le_max_right _ _).trans hCpr)
  have hK1 : (1 : ℝ) ≤ 2 * b + 1 := by linarith
  have hA1 : (1 : ℝ) ≤ 8 + C := by linarith
  obtain ⟨q₂, hq₂, Cp₂, C₂, hCp₂, hC₂, hL₂⟩ :=
    circ_loc hLoc hcs hcs' ha hab hb' hK1 hA1 (p := 17 + 3 * b) (by linarith)
  obtain ⟨q₁, hq₁, Cp₁, C₁, hCp₁, hC₁, hL₁⟩ :=
    circ_loc hLoc hcs hcs' ha hab hb' hK1 hA1 (p := 4 + 14 * (2 * b + 2 + C₂)) (by linarith)
  refine ⟨max 10003 (2000 * (q₁ + 4 * b + 2)), le_max_left _ _, fun q hq Cmom Cop hCmom hCop => ?_⟩
  have hq1 : 10003 ≤ q := (le_max_left _ _).trans hq
  have hq2 : 2000 * (q₁ + 4 * b + 2) ≤ q := (le_max_right _ _).trans hq
  obtain ⟨Kg, hKg, M₀G, hG3⟩ := hG2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq1 b hb
  obtain ⟨M₀S, hS⟩ := hSP Cpr ((le_max_left _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq1 b hb
  obtain ⟨Cb, hCb, hCbk⟩ := hTr.2.1 b hb
  clear hG hG2 hSP
  -- the constants
  set A' : ℝ := max |a| |b'| with hA'
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hA0 : 0 ≤ A' := (abs_nonneg a).trans (le_max_left _ _)
  set cm : ℝ := √((4 - A' ^ 2) / 64) with hcm
  have hcm0 : 0 < cm := Real.sqrt_pos.2 (div_pos (by nlinarith) (by norm_num))
  set K₀ : ℝ := max Kg 1 with hK₀
  set Bc : ℝ := circB Cr cm K₀ (11 + 2 * Cp₂ * 3 ^ C₂) with hBc
  set k' : ℝ := 3 + 2 * b * κ with hk'
  have hk'0 : 0 ≤ k' := by positivity
  set Bf : ℝ := (1 + Cm) * Bc + (1 + Cm) * (2 * (Cd * 13 ^ κ)) with hBf
  set Cq : ℝ := max Bf (k' + 9) + 1 with hCq
  have hCq0 : 0 < Cq := by have := le_max_right Bf (k' + 9); linarith
  have hBc0 : 0 ≤ Bc := by
    have : 0 ≤ circVK cm K₀ := by unfold circVK; positivity
    have : 0 ≤ circDK cm K₀ := by unfold circDK; positivity
    unfold circB at hBc
    rw [hBc]
    positivity
  have hkF : 0 < 1 + 2 * CH * (4 * C + 1) := by positivity
  set X : ℝ := max (max (2 * Cb + 2) 21) (max (20 + 4 * C + 1) (max (54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2))
    ((2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1))) * (1 + 2 * CH * (4 * C + 1)) / cF))) with hX
  obtain ⟨M₀T, hT⟩ := eventually_thresholds (X := X) hCp₁.le hC₁.le (c := min cm (1 / 256)) (by positivity)
  refine ⟨Cq, 1 / 2, hCq0, by norm_num, max M₀G (max M₀S M₀T),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  obtain ⟨hXM, hM001, hT3, hε⟩ := hT M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMG : M₀G ≤ M := (le_max_left _ _).trans hM
  have hMS : M₀S ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hXa : max (2 * Cb + 2) 21 ≤ (M : ℝ) := (le_max_left _ _).trans hXM
  have hXb := (le_max_right _ _).trans hXM
  have hMCb : 2 * Cb + 2 ≤ (M : ℝ) := (le_max_left _ _).trans hXa
  have hM21 : (21 : ℝ) ≤ M := (le_max_right _ _).trans hXa
  have hMC : 20 + 4 * C + 1 ≤ (M : ℝ) := (le_max_left _ _).trans hXb
  have hMn : 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hXb)
  have hMf : 2 * (q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hXb)
    rw [div_le_iff₀ hcF] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hkF]
    linarith
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  -- an empty cube
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    obtain ⟨a₀, rfl⟩ := hΛ
    have : IsEmpty (cube a₀ 0) := ⟨fun x => by
      have hx := Finset.mem_Icc.1 x.2
      have h1 := hx.1 0
      have h2 := hx.2 0
      simp only [Nat.cast_zero, add_zero] at h1 h2
      linarith⟩
    have e : Bad circClause M 0 (cube a₀ 0) cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω fun s _ sa _ _ _ => relNorm_le_of_isEmpty _ _ _
    rw [e, measure_empty]
    exact zero_le
  have hn1 : 1 ≤ n := hn0
  have hnM : Real.log ((n : ℝ) + 1) ≤ M := by
    refine hn.trans ?_
    conv_rhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hM1r (by norm_num)
  set Hs : ℝ := min ((M : ℝ) ^ b) (A * n) with hHs
  -- the start
  by_cases hstart : heightLength 1 η ≤ Hs
  swap
  · have e : Bad circClause M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp = ∅ := by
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
  obtain ⟨D, hDS, hDz, hDm, hDT, hDε, hDc, hT0, hT1, hTη, hTb, ⟨pd⟩⟩ :=
    hS M hMS n hn Λ hΛ cd hcd hdeg E hEa hEb η hη hstart Ω mΩ P ℱ W hW gp
  obtain ⟨S', z', m', T', ε', c', C'⟩ := D
  dsimp only at hDS hDz hDm hDT hDε hDc
  subst hDS hDz hDm hDT hDε
  set T : ℝ := min 1 (1 + η - (Hs ^ 2)⁻¹) with hT
  have hTlow : (Hs ^ 2)⁻¹ ≤ 1 - T + η := by
    have := min_le_right 1 (1 + η - (Hs ^ 2)⁻¹)
    linarith
  have hlenB : ∀ t : ℝ, t ≤ T → heightLength (1 - t) η ≤ Hs := fun t ht =>
    (hiff _ (hinv0.trans_le (by linarith))).2 (by linarith)
  -- the semicircle value and `ε = M^{-0.49}`
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hEa).trans ((neg_le_abs a).trans (le_max_left _ _))
  obtain ⟨-, -, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 (m := mscOf ⟨E, η⟩) rfl
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := by positivity
  have hεs : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256 := hε.trans (min_le_right _ _)
  have hεc : (M : ℝ) ^ (-0.49 : ℝ) ≤ (mscOf ⟨E, η⟩).im := (hε.trans (min_le_left _ _)).trans hmim
  -- the closed conditions on the path
  have hF := hG3 M hMG n hn Λ hΛ cd hcd hdeg E hEa hEb η hη T
    (Setup.len (⟨walkMatrix cd Λ, ⟨E, η⟩, mscOf ⟨E, η⟩, T, (M : ℝ) ^ (-0.49 : ℝ), c', C'⟩ : Setup Λ M)) hT1 hTη
    (Setup.continuous_len _ hTb) (Setup.len_pos _ hTb) (fun t ht => Setup.len_eq _ ht)
    (fun t _ ht => (hlenB t ht).trans le_rfl)
  have hFK := hF.trans (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _
    (circCond_mono (le_max_left Kg 1) fun t => (Setup.len_pos _ hTb t).le)))
  have hW' : IsBrownianFamily P ℱ.rightCont W := hRC Ω mΩ P ℱ _ W hW
  have hdata := circ_path_data hward hcs hcs' ha hb' hΛ hn1 hcd hdeg hM1 (z := ⟨E, η⟩) ⟨hEa, hEb⟩ hη0 hη1 hT1 hTη hTb
    hDc (hεs.trans (by norm_num)) (hFK.trans (Set.inter_subset_left.trans Set.inter_subset_left)) pd
  have hL : (1 - T + η)⁻¹ ≤ (M : ℝ) ^ (2 * b) := by
    have h1 : (1 - T + η)⁻¹ ≤ Hs ^ 2 := by
      have := inv_anti₀ hinv0 hTlow
      rwa [inv_inv] at this
    have h2 : Hs ^ 2 ≤ ((M : ℝ) ^ b) ^ 2 := pow_le_pow_left₀ hHs0.le (min_le_left _ _) 2
    have e : ((M : ℝ) ^ b) ^ 2 = (M : ℝ) ^ (2 * b) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
      congr 1
      push_cast
      ring
    rw [e] at h2
    exact h1.trans h2
  have hDk := hD hΛ hn1 hcd hdeg hM1 (M6.singletonGrid Λ) (z := ⟨E, η⟩) ⟨hEa, hEb⟩ hη0 hη1 (σ := pd.σ) (gs := pd.gs)
    (δ := ((n : ℝ) + M) ^ (-k')) (β := Bc * (M : ℝ) ^ (-0.516 : ℝ))
    (p := 6 * (n : ℝ) ^ 6 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2)) hT0 hT1 hTη hTb hL hε0 hεs (by positivity)
    (by positivity) (by positivity) hdata
    (fun s₀ s₁ h01 h1T hlen s' h0 h1 τ hτ hτs => hH (b := b) (C := C) (n := n) (Λ := Λ) (cd := cd) (M := M) (z := ⟨E, η⟩)
      (T := T) (ε := (M : ℝ) ^ (-0.49 : ℝ)) (c₀ := c') (C₀ := C') (K := max Kg 1) (CH := CH) (Cpos := Cpos) (Cpr := Cpr)
      (q := q) (P := P) (ℱ := ℱ) (W := W) (gp := gp) hL₁ hL₂ hCp₂.le hC₂.le le_rfl hΛ hn1 hcd hdeg ⟨hEa, hEb⟩ hη0 hη1
      hT1 hTη hTb hDc hFK hW' pd hcm0 hmim hε0 hεs hεc (le_max_right _ _) hb (by linarith) (by linarith) hq2 hq₂.le
      hCH.le (by linarith) (by linarith) hMC hMn hMf hnM hM001 hT3 h01 h1T hlen
      ((hlenB s₀ ((NNReal.coe_le_coe.2 h01).trans h1T)).trans (min_le_left _ _)) s' h0 h1 τ hτ hτs)
  choose Ek hPk hEk using hDk
  have hfin : (1 + Cm * n ^ 2 * ((n : ℝ) + M) ^ (-k')) * (Bc * (M : ℝ) ^ (-0.516 : ℝ)) +
      (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ)) * ((n : ℝ) + M) ^ (-k') ≤
      Cq * (M : ℝ) ^ (-0.516 : ℝ) := by
    refine (mesh_err_le hM1r hCm.le hCd.le hκ.le hb.le (by positivity) le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := le_max_left Bf (k' + 9)
    linarith
  -- the union over the doubling intervals
  let Kc : ℕ := ⌊Cb * (1 + Real.log M)⌋₊
  have hbad : Bad circClause M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp ≤ᵐ[P]
      ⋃ k ∈ Finset.range (Kc + 1), Ek k := by
    filter_upwards [ae_all_iff.2 hEk] with ω hEω hbadω
    by_contra hnot
    refine hbadω fun s hs sa hsa hk hh => ?_
    obtain ⟨hsσ, heq⟩ := pd.live ω s hs
    obtain ⟨k, hk⟩ := hk
    have hsT : (s : ℝ) ≤ T := by
      obtain ⟨h1, h2, h3, -⟩ := hs s le_rfl
      have hb0 : 0 < 1 - (s : ℝ) + η := by
        rcases hη0.lt_or_eq with h0 | h0
        · linarith only [h1, h0]
        · have := h2 h0.symm
          linarith only [this, h0]
      have h4 := (hiff _ hb0).1 h3
      exact le_min h1 (by linarith only [h4])
    have h0 : heightLength (1 - ((0 : ℝ≥0) : ℝ)) η = heightLength 1 η := by rw [NNReal.coe_zero, sub_zero]
    have hk' : heightLength (1 - sa) η = heightLength 1 η * 2 ^ k := by
      have : heightLength (1 - (sa : ℝ)) η = heightLength (1 - ((0 : ℝ≥0) : ℝ)) η * 2 ^ k := hk
      rw [h0] at this
      exact this
    have hsaT : (sa : ℝ) ≤ T := (NNReal.coe_le_coe.2 hsa).trans hsT
    have hsaℓ := doubling_start hη0 (by linarith) hk'
    have hkK : k ∈ Finset.range (Kc + 1) := by
      obtain ⟨-, -, h3, -⟩ := hs sa hsa
      have h4 : heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b := by
        rw [← hk']
        exact h3.trans (min_le_left _ _)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hCbk M hM1 η hη0 hη1 k h4)))
    have hnk : ω ∉ Ek k := fun h => hnot (Set.mem_biUnion hkK h)
    have hX := hEω k hnk s sa hsa hsσ hsT hsaℓ hh
    rw [circData_self, heq s le_rfl, heq sa hsa] at hX
    have hn : ‖specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩)‖ = η := norm_specGap_conj hη0
    change relNorm (energyForm (walkMatrix cd Λ) (1 - (s : ℝ)) ‖specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩)‖) _ ≤ _
    rw [hn]
    exact hX.trans (ENNReal.ofReal_le_ofReal hfin)
  refine (measure_mono_ae hbad).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hPk k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (circ_count hCb.le hMCb (by linarith) hk'0 (by
    have := le_max_right Bf (k' + 9)
    linarith))

end QD.M6Relative
