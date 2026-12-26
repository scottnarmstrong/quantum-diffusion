module

public import QD.Statements.M9.M9Cells
public import QD.Statements.M9.M9Earlier
public import QD.Statements.M9.M9NormalizedClaim
public import QD.Statements.M9.M9PrecedingClaim
public import QD.Statements.M7.M7aBlockNetsClaim
public import QD.Lib.InputNorm
public import QD.Lib.LevelGrid
public import QD.Lib.CountCells
public import QD.Proofs.M9Cells.Pair
public import QD.Proofs.M9Cells.RangeShort
public import QD.Proofs.M9Cells.RangeLong
public import QD.Proofs.M9Cells.RangeEarlier
public import QD.Proofs.M9Cells.Numeric

/-!
# Lemma 14.5: the count of good pairs at one pair of cells

For adjacent cells `Q, Q'` of side `k = ⌊Θ^{1/4}⌋` of the count cube, take an auxiliary
cube `Λ_aux ⊆ Λ` of side `n' = ⌈k^{100}⌉` containing `Ω⁺` and its neighbours (`QD.M9Cells.exists_aux_cube`). At time one and
`E_* + ik^{-2}`, the auxiliary estimates (`QD.M9Cells.AuxGood`) hold outside probability `2k^{-41}`: for `k ≤ M^{40b}` by
Proposition 10.1; for `M^{40b} ≤ k < J₀^{b₃}` by Proposition 10.3 at `L₀ = M^b` and Proposition 11.6; for `k ≥ J₀^{b₃}` by
Lemma 14.3
at the level of `M9PrecedingClaim`. With `‖H_aux‖ ≤ k` (outside probability `k^{-41}`, the Gaussian net bound proof of Lemma
14.5),
Lemma 9.13 on `Λ_aux` gives the good pair (`QD.M9Cells.pair_good`), and `3k^{-41} ≤ Θ^{-10}`. The locality clause
holds since the good-pair event reads only the entries on `Ω⁺` (`QD.Lib.M9CellsShared.isGoodPair_congr`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M9Cells

theorem proof : QD.GPairs.Stmt → QD.M9Earlier.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt → QD.Short.Stmt →
    QD.M7aBlockNetsClaim.Stmt → QD.M9NormalizedClaim.Stmt → QD.M9PrecedingClaim.Stmt → QD.M9Cells.Stmt := by
  intro hGP hEarly hI hLP hSh hBN hNo hPre a b ha hab hb cstar hc0 hc1
  obtain ⟨β, hβ, hββ, hβ2, hbulk⟩ := QD.Lib.M9CellsShared.exists_bulk ha hab hb
  obtain ⟨Cpr₀, Cbulk₀, hE1⟩ := hEarly a b ha hab hb cstar hc0 hc1
  obtain ⟨CbulkN, c₁N, C₁N, -, hN1⟩ := hNo a b ha hab hb
  refine ⟨max Cpr₀ 1, max Cbulk₀ (max CbulkN 0), fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCpr0 : 0 < Cpr := one_pos.trans_le ((le_max_right _ _).trans hCpr)
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, hE2⟩ :=
    hE1 Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCbulk)
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀,
    fun p hp hq hm hq0 hqm hpν hpγ Cemp hCemp hqs hqsm hm₀ CG => ?_⟩
  obtain ⟨D₀min, hE3⟩ := hE2 p hp hq hm hq0 hqm hpν hpγ Cemp hCemp hqs hqsm hm₀ CG
  refine ⟨max D₀min 1, fun D₀ hD₀ Ca Ce Ccnt hCcnt ρ hρ => ?_⟩
  obtain ⟨cG, hcG, k₀, hpair⟩ := pair_good hGP hβ hββ hβ2 hc0 hc1 hρ
  refine ⟨cG, hcG, ?_⟩
  obtain ⟨hb₁, -, hb₃, hB2, hBb⟩ := QD.Lib.M9CellsShared.parameter_bounds hp hq
  have hB' : 300 * 10 ^ 9 * p.b₃ ≤ p.B := by nlinarith
  have hB1 : 1 < p.B := by linarith
  have hb₃0 : 0 < p.b₃ := by linarith
  have hCbulk0 : 0 ≤ Cbulk := (le_max_right _ _).trans ((le_max_right _ _).trans hCbulk)
  obtain ⟨ME, hE4⟩ := hE3 D₀ ((le_max_left _ _).trans hD₀) Ca Ce cG hcG 30000 (by norm_num)
  obtain ⟨Cps, -, hS1⟩ := short_range hSh hβ hββ hβ2 hc0 hc1
  obtain ⟨MS, KS, hS⟩ := hS1 Cps le_rfl (40 * bL) (by unfold bL; positivity) cG hcG
  obtain ⟨ML, KL, hL⟩ := long_range hI hLP hβ hββ hβ2 hc0 hc1 cG hcG
  obtain ⟨Cn, cn, hCn, hcn, hnorm⟩ := QD.Lib.InputNorm.norm_input hBN
  obtain ⟨Kk, hKk⟩ := eventually_k hCn hcn
  obtain ⟨MM, hMM⟩ := eventually_M (40 * bL) p.b₃ (by unfold bL; positivity) hb₃0
  obtain ⟨Kf, hKf⟩ := far_profile hCpr0
  obtain ⟨MP, hMP⟩ := (hPre 1 p.B p.b₃ le_rfl hB1 hb₃).2 Ccnt hCcnt
  obtain ⟨MN, hN2⟩ := hN1 Cbulk ((le_max_left _ _).trans ((le_max_right _ _).trans hCbulk)) p.B hB1
  obtain ⟨Mb, hb'⟩ := hbulk Cbulk hCbulk0
  refine ⟨max (max (max ME MS) (max ML MM)) (max (max MP MN) (max Mb (max (max k₀ KS) (max (max KL Kk)
    (max Kf (max 4 ⌈Ccnt⌉₊)))))), fun M hM c hcl hcd Ω mΩ P ℱ W hW j hj hIH => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hME, hMS⟩, hML, hMM'⟩, ⟨hMP', hMN⟩, hMb, ⟨hk₀, hKS⟩, ⟨hKL, hKk'⟩, hKf', hM2, hMC⟩ := hM
  intro J Θ Λ n hΛ hJn hn3 E hE hMΘ c₀ ε hε hcube m m' hm hm' hadj
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hM2' : 2 ≤ M := by omega
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM2
  -- the scales
  have hJ : J = lengthJ M p.B j := rfl
  have hJM : (M : ℝ) ≤ J := le_lengthJ hM2 hB1.le j
  have hJ1 : 1 < J := by linarith
  have hΘ : Θ = countTheta Ccnt J := rfl
  have hΘ0 : 0 < Θ := by rw [hΘ]; exact mul_pos hCcnt (Real.log_pos hJ1)
  obtain ⟨hMk, hΘ2⟩ := le_cellSide hΘ0 hM2' hMΘ
  set k := M8.cellSide Θ with hk
  have hkM : M ≤ k := hMk
  have hk2 : 2 ≤ k := le_trans hM2' hkM
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hkN : 0 < k := by omega
  -- the cells as cubes
  obtain ⟨i, sg, hsg, hcorner⟩ := adjacent_corner hε Θ hadj
  set a₀ := cellCorner c₀ ε Θ m with ha₀
  have hQ : M8.countCell c₀ ε Θ m = cube a₀ k := countCell_eq_cube hε Θ m
  have hQ' : M8.countCell c₀ ε Θ m' = cube (a₀ + (sg * k) • coordVec i) k := by
    rw [countCell_eq_cube hε Θ m', hcorner]
  have hQΛ : cube a₀ k ∪ cube (a₀ + (sg * k) • coordVec i) k ⊆ Λ := by
    rw [← hQ, ← hQ']
    exact Finset.union_subset ((QD.Lib.CountCells.countCell_subset_countCube c₀ ε Θ m hm).trans hcube)
      ((QD.Lib.CountCells.countCell_subset_countCube c₀ ε Θ m' hm').trans hcube)
  rw [hQ, hQ']
  -- the auxiliary cube
  obtain ⟨hcard, hRn, hnormk, h3k, h3k'⟩ := hKk k (hKk'.trans hkM)
  set n' := ⌈(k : ℝ) ^ (100 : ℝ)⌉₊ with hn'
  have hn'n : n' ≤ n := aux_side_le hΘ hΘ0 (by linarith) (((Nat.le_ceil Ccnt).trans (by exact_mod_cast hMC)).trans hJM)
    (Nat.floor_le (by positivity)) hk0 hJn
  obtain ⟨Λa, ⟨aa, rfl⟩, hsub, hball⟩ := exists_aux_cube hΛ hn'n hRn a₀
  have hΛa : IsCubeOfSide (cube aa n') n' := ⟨aa, rfl⟩
  -- the energy
  obtain ⟨-, -, -, hEsi, -⟩ := hN2 M hMN j hj E hE
  set Es := (normalizedShift J E).re with hEs
  have hEsβ : Es ∈ Set.Icc (-β) β := abs_le.1 (hb' M hMb p.B hB2 Es (hEsi 0 hj))
  set Sa := walkMatrix c (cube aa n') with hSa
  have hAux : P {ω | ¬ AuxGood Sa (hermitianBM Sa W 1 ω) Es k cG ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊} ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ (-41 : ℝ)) := by
    obtain ⟨hkn', hn'B⟩ := side_window hk2 hb₃ hB'
    have hkn'' : k ≤ n' := Nat.cast_le.1 hkn'
    have hk100 : (k : ℝ) ^ (100 : ℝ) ≤ n' := Nat.le_ceil _
    have hPR := prob_ranges (M := M) (by omega) hk100 h3k'
    have hr : (k : ℝ) ^ (1.02 : ℝ) ≤ ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ := Nat.le_ceil _
    by_cases hS' : (k : ℝ) ≤ (M : ℝ) ^ (40 * bL)
    · exact (hS M hMS k n' (hKS.trans hkM) hS' hkn'' (hMM M hMM' k (by omega) (Or.inl hS')).1 (cube aa n') hΛa c
        hcl hcd Es hEsβ _ hr Ω mΩ P ℱ W hW).trans (ENNReal.ofReal_le_ofReal hPR.1)
    push Not at hS'
    by_cases hL' : (k : ℝ) < Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ p.b₃
    · have hMk := hMM M hMM' k (by omega) (Or.inr hL')
      exact (hL M hML k n' (hKL.trans hkM) hS'.le hk100 hMk.1 (cube aa n') hΛa c hcl hcd Es hEsβ _ hr
        Ω mΩ P ℱ W hW).trans (ENNReal.ofReal_le_ofReal (hPR.2.1 _ (hMk.2 hL')))
    push Not at hL'
    have hJ0 : lengthJ M p.B 0 = Real.exp ((M : ℝ) ^ (0.9 : ℝ)) := by rw [lengthJ, Numbers.lengthExp]
    have hk0' : lengthJ M p.B 0 ^ p.b₃ ≤ (k : ℝ) := by rw [hJ0]; exact hL'
    have hPre1 := (hPre M p.B p.b₃ hM1 hB1 hb₃).1 k hk0'
    obtain ⟨i, hi⟩ := hPre1.1.exists
    obtain ⟨-, hi2, hi3⟩ := hPre1.2 i hi
    have hkΘ : (k : ℝ) ≤ countTheta Ccnt (lengthJ M p.B j) := by
      have hΘ1 : 1 ≤ Θ := by
        by_contra hlt
        push Not at hlt
        have := Real.rpow_le_one hΘ0.le hlt.le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        linarith
      refine (Nat.floor_le (by positivity)).trans ?_
      refine le_trans ?_ (le_of_eq (Real.rpow_one Θ))
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    have hij : i < j := hMP M hMP' j hj k hk0' hkΘ i hi
    have hJi1 : 1 ≤ lengthJ M p.B i := by
      have := le_lengthJ hM2 hB1.le i
      linarith
    obtain ⟨hJ40, hJ25, hη2, hell, hell0⟩ := level_facts hb₃ hJi1 hk2 hi2
    obtain ⟨h90, hB3⟩ := hi3 (n' : ℝ) hkn' hn'B
    obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel aa hell0 (hell.trans hkn'')
    have hη1 : (n' : ℝ) ^ (-2 : ℝ) ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hk0 hkn' (by norm_num)
    have hEi := hE4 M hME c hcl hcd Ω mΩ P ℱ W hW j hj hIH i hij (cube aa n') n' hΛa h90 hB3 Es (hEsi i hij) _ hη1
      hη2 𝒢 h𝒢
    dsimp only at hEi
    refine (measure_mono fun ω hω => ?_).trans (hEi.trans (ENNReal.ofReal_le_ofReal
      (hPR.2.2 D₀ ((le_max_right _ _).trans hD₀))))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hc
    have hc1 := hc 1 (by
      unfold timeOf
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ lengthJ M p.B i by linarith) (-2 : ℝ)
      linarith) le_rfl
    simp only [Real.toNNReal_one] at hc1
    obtain ⟨hex, hall⟩ := hc1
    exact hω (auxGood_of_earlier hkN hcG.le hJ40 (fun x y hxy => hKf k (hKf'.trans hkM) 30000 le_rfl _ hJ25 x y
      (hr.trans (by exact_mod_cast hxy))) hex fun g hg => ⟨(hall g hg).1, fun h => ((hall g hg).2.2.2.2 h).2⟩)
  have hN : P {ω | ¬ matOpNorm (hermitianBM Sa W 1 ω) ≤ 27 * ((k : ℝ) / 27)} ≤
      ENNReal.ofReal ((k : ℝ) ^ (-41 : ℝ)) :=
    (hnorm n' (cube aa n') hΛa c (fun x j => hc0.le.trans (hcl x j)) hcd M hM1 Ω mΩ P ℱ W hW 1 one_pos
      (by rw [NNReal.coe_one]) ((k : ℝ) / 27) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (hnormk M hM1 hkM))
  refine ⟨?_, fun ω ω' hωω' => QD.Lib.M9CellsShared.isGoodPair_congr _ _ fun p q hp hq => ?_⟩
  · refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add hAux hN).trans ?_))
    · simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hcon
      push Not at hcon
      rw [mul_div_cancel₀ _ (by norm_num : (27 : ℝ) ≠ 0)] at hcon
      exact hω (hpair k (hk₀.trans hkM) Λ (cube aa n') n' hΛa hsub a₀ i sg hsg hQΛ hball hcard c hcl hcd Es hEsβ M hM1 W ω
        hcon.1 hcon.2)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (theta_bound hΘ0 hΘ2))
      linarith
  · have := congrFun (congrFun (hωω' p.1 q.1 hp hq) p.2) q.2
    exact this

end QD.M9Cells
