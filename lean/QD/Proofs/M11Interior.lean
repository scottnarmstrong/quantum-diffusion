module

public import QD.Proofs.M11Interior.Event
public import QD.Proofs.M11Interior.Agree
public import QD.Statements.M11.M11Interior
public import QD.Statements.M11.M11Form
public import QD.Statements.M9.Induction
public import QD.Statements.M9.Endnorm
public import QD.Statements.M2.M2Inverses
public import QD.Statements.M10.PCut
public import QD.Statements.M1.Stability
public import QD.Lib.RealFactors

/-!
# Lemma 16.7 (comparison in the interior)

The bad event is contained in the failure of goodness of the cube `Λ` or of one of its
subcubes of side `⌈J^{100}⌉`; Theorem 3.3 bounds each of these, and a union bound gives `2r^{-D}`. On the good event the
comparison is deterministic (`QD.M11Interior.good_event`): the inputs are Lemma 16.5, Lemma 14.2, Proposition 12.1,
Proposition 5.1, Lemma 6.17 and Lemma 16.6. The hypotheses Lemma 6.14 and Proposition 15.1 are not used: the
commutator calculus of `QD.M11Interior.Loc` replaces the block tails.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix NNReal

namespace QD.M11Interior

/-- **Lemma 16.7**. -/
theorem proof : QD.Endnorm.Stmt → QD.M11Form.Stmt → QD.M11Reconstruction.Stmt → QD.M2Agreement.Stmt →
    QD.M2Inverses.Stmt → QD.PCut.Stmt → QD.Paramchange.Stmt → QD.Stability.Stmt → QD.Induction.Stmt →
    QD.M11Interior.Stmt := by
  intro hEnd hForm hRec hAgr _ _ hPar hStab hInd cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨cpF, cbF, hF1⟩ := hForm cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨cpI, cbI, hI1⟩ := hInd lo hi hlo hlohi hhi cstar hc0 hc1
  obtain ⟨cpE, cbE, hE1⟩ := hEnd.2 lo hi hlo hlohi hhi cstar hc0 hc1
  refine ⟨max (max cpF cpI) (max cpE 1), max (max cbF cbI) (max cbE 0), fun Cpr Cbulk hCpr hCbulk => ?_⟩
  simp only [max_le_iff] at hCpr hCbulk
  obtain ⟨⟨hCprF, hCprI⟩, hCprE, hCpr1⟩ := hCpr
  obtain ⟨⟨hCbF, hCbI⟩, hCbE, hCb0⟩ := hCbulk
  obtain ⟨νF, γF, hνF, hγF, cF, qF, mF, hF2⟩ := hF1 Cpr Cbulk hCprF hCbF
  obtain ⟨νI, γI, hνI, hγI, cI, qI, mI, hI2⟩ := hI1 Cpr Cbulk hCprI hCbI
  obtain ⟨νE, γE, hνE, hγE, cE, qE, mE, hE2⟩ := hE1 Cpr Cbulk hCprE hCbE
  refine ⟨min (min νF νI) (min νE (1 / 1000)), min (min γF γI) γE,
    lt_min (lt_min hνF hνI) (lt_min hνE (by norm_num)), lt_min (lt_min hγF hγI) hγE,
    fun ν b b₃ => max (max (cF ν b b₃) (cI ν b b₃)) (cE ν b b₃), fun x => max (max (qF x) (qI x)) (qE x),
    fun x => max (max (mF x) (mI x)) (mE x), fun p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hq hqm hm => ?_⟩
  simp only [le_min_iff, max_le_iff] at hν hγ hCemp hq hm
  obtain ⟨⟨hνF', hνI'⟩, hνE', hν3⟩ := hν
  obtain ⟨⟨hγF', hγI'⟩, hγE'⟩ := hγ
  obtain ⟨⟨hCF', hCI'⟩, hCE'⟩ := hCemp
  obtain ⟨⟨hqF', hqI'⟩, hqE'⟩ := hq
  obtain ⟨⟨hmF', hmI'⟩, hmE'⟩ := hm
  obtain ⟨CG0F, hF3⟩ := hF2 p hp hk1 hk2 hk3 hk4 hνF' hγF' Cemp hCF' hqF' hqm hmF'
  obtain ⟨CG0I, hI3⟩ := hI2 p hp hk1 hk2 hk3 hk4 hνI' hγI' Cemp hCI' hqI' hqm hmI'
  have hE3 := hE2 p hp hk1 hk2 hk3 hk4 hνE' hγE' Cemp hCE' hqE' hqm hmE'
  intro ν₀ q₀ B γ₃
  refine ⟨max CG0F CG0I, fun CG hCG => ?_⟩
  obtain ⟨CF, M₀F, hF4⟩ := hF3 CG ((le_max_left _ _).trans hCG)
  obtain ⟨D0min, hI4⟩ := hI3 CG ((le_max_right _ _).trans hCG)
  obtain ⟨M₀E, hE4⟩ := hE3 CG
  obtain ⟨Cf, hCf, hgoodev⟩ := good_event hRec
  -- the parameters of the run
  have hB : 1000 ≤ B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hB', -⟩ := hp
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB'
    have h2 : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb3.le
    change (1000 : ℝ) ≤ p.B
    linarith
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hq₀ : 0 ≤ q₀ := by
    have h1 : 10 ^ 13 * (1 + max p.qStar p.m) < p.q₀ := hp.2.2.2.2.1
    obtain ⟨k, hk⟩ := hk1
    have h2 : (0 : ℝ) ≤ max p.qStar p.m := le_max_of_le_left (hk ▸ Nat.cast_nonneg k)
    change (0 : ℝ) ≤ p.q₀
    exact le_of_lt (lt_of_le_of_lt (mul_nonneg (by norm_num) (add_nonneg zero_le_one h2)) h1)
  obtain ⟨J₀A, hagr⟩ := agree_of hAgr hB1
  obtain ⟨CN, hCN, hagr10⟩ := hagr 10 (by norm_num)
  obtain ⟨h₀, hmove⟩ := param_move hPar
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max |lo| |hi| := ⟨_, rfl⟩
  have hA2 : A < 2 := hAdef ▸ max_lt (abs_lt.2 ⟨hlo, hlohi.trans_lt hhi⟩) (abs_lt.2 ⟨hlo.trans_le hlohi, hhi⟩)
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : ℝ, v₀ = √(4 - A ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨CF', hCF'def⟩ : ∃ CF' : ℝ, CF' = max CF 0 := ⟨_, rfl⟩
  have hCF0 : 0 ≤ CF' := hCF'def ▸ le_max_right _ _
  have hCFle : CF ≤ CF' := hCF'def ▸ le_max_left _ _
  refine ⟨Cf * (1 + CF') + 1, fun D hD => ?_⟩
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℝ, D0 = max D0min (2 * B * D + 24 * B + 1 + D) := ⟨_, rfl⟩
  obtain ⟨Ca, Ce, M₀I, hI5⟩ := hI4 D0 (hD0def ▸ le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (thresholds hB1 (max J₀A (max h₀ (max CN (8 / v₀)))) CF' (max M₀F (max M₀E M₀I)))
  refine ⟨M₀, 2, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW E hE j r => ?_⟩
  intro J hJr hrJ a₀ _ sol hsol n Λ S sJ far cubeNorm
  obtain ⟨hJall, hMJ, hM1, h1M, hCFM, hCFs⟩ := hM₀ M hM
  simp only [max_le_iff] at hM1 hJall
  obtain ⟨hMF, hME, hMI⟩ := hM1
  obtain ⟨hJ, hJA, hJh, hJC, hJv⟩ := hJall j
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le one_pos hJ1
  have hEA : |E| ≤ A := by
    rw [hAdef]
    refine abs_le.2 ⟨?_, hE.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le lo).trans hE.1)
  have hE2 : |E| < 2 := hEA.trans_lt hA2
  obtain ⟨hv0, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hEA hA2
  rw [← hv₀def] at hv0 hv
  have hv' : v₀ ≤ vStarReal E := hv
  -- the data of the cubes of the run
  have hdatum : ∀ (b : Site) (m : ℕ), J ^ 100 ≤ (m : ℝ) → (m : ℝ) ≤ J ^ (B ^ 3) →
      ∀ 𝒢 : Finpartition (cube b m), IsGridOfLevel (ellOf J) (cube b m) 𝒢 →
      IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j (cube b m) m E 𝒢 [] := fun b m hm hm' 𝒢 h𝒢 =>
    run_datum hlo hhi hCb0 hE hJ b m hm hm' 𝒢 h𝒢
  obtain ⟨aJ, haJ⟩ : ∃ aJ : ℝ, aJ = errorBoundA M B Ca j := ⟨_, rfl⟩
  obtain ⟨eJ, heJ⟩ : ∃ eJ : ℝ, eJ = errorBoundE M B Ce γ₃ j := ⟨_, rfl⟩
  -- a good cube
  have hcube : ∀ (b : Site) (m : ℕ), J ^ 100 ≤ (m : ℝ) → (m : ℝ) ≤ J ^ (B ^ 3) →
      ∀ 𝒢 : Finpartition (cube b m), IsGridOfLevel (ellOf J) (cube b m) 𝒢 →
      ∀ H' : Matrix (cube b m × Fin M) (cube b m × Fin M) ℂ,
      GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] aJ eJ H' →
      aJ ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → eJ ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
      (0 ≤ aJ ∧ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] aJ (max eJ 0) H') ∧
        GoodFacts cf J E CF' sol (cube b m) H' := by
    intro b m hm hm' 𝒢 h𝒢 H' hgood haM heM
    have hD := hdatum b m hm hm' 𝒢 h𝒢
    refine good_cube hStab hmove hc0 hc1 hcf hdeg h1M sol hsol hJ hJh hE2 hCpr1 hq₀ hν3 hCFs hm haM heM hgood
      (fun a' e' ha0 ha he0 he hg' g hg => ?_) fun a' e' g gZ hH hR hg hreg hgd => ?_
    · have h := hF4 M hMF cf hcf hdeg j m (cube b m) E 𝒢 hD a' e' ha0 ha he0 he H' hg' g hg
      obtain ⟨-, -, h3, -, h5, -, h7, h8, h9⟩ := h
      have hle : CF * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ CF' * (M : ℝ) ^ (-(0.40 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCFle (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      refine ⟨h3.trans (ENNReal.ofReal_le_ofReal hle), fun π p1 p2 p3 p4 p5 m' k q1 q2 => ?_, h7.trans hle, h8, h9⟩
      refine (h5 π p1 p2 p3 p4 p5 m' k q1 q2).trans (mul_le_mul_of_nonneg_right hCFle ?_)
      exact le_min (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (add_nonneg zero_le_one (QD.Lib.CubeOffsets.site_norm_nonneg k)) _)
    · exact (hE4 M hME cf hcf hdeg j (cube b m) m E 𝒢 [] hD a' e' H' g gZ hH hR hg hreg
        (fun z hz => by simp at hz) hgd).1
  -- the sizes
  obtain ⟨hn100, hnB⟩ : J ^ 100 ≤ (n : ℝ) ∧ (n : ℝ) ≤ J ^ (B ^ 3) := run_side hJ hB hJr hrJ
  obtain ⟨hN100, hN1⟩ := small_side hJ1
  have hNn : ⌈J ^ (100 : ℝ)⌉₊ ≤ n := by
    have e100 : J ^ (100 : ℝ) = J ^ 100 := by exact_mod_cast Real.rpow_natCast J 100
    exact Nat.ceil_le.2 (e100 ▸ hn100)
  have hNB : (⌈J ^ (100 : ℝ)⌉₊ : ℝ) ≤ J ^ (B ^ 3) := le_trans (Nat.cast_le.2 hNn) hnB
  have hNJ : J ^ (100 : ℝ) ≤ (⌈J ^ (100 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈J ^ (100 : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hNdef] at hN100 hN1 hNn hNB hNJ
  -- the grids and the bad events
  obtain ⟨𝒢Λ, h𝒢Λ⟩ := run_grid hJ a₀ n hn100
  choose 𝒢s h𝒢s using fun b : Site => run_grid hJ b N hN100
  obtain ⟨bad, hbad⟩ : ∃ bad : (b : Site) → (m : ℕ) → Finpartition (cube b m) → Set Ω, bad = fun b m 𝒢 =>
      {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] aJ eJ
        (hermitianBM (walkMatrix cf (cube b m)) W sJ ω)} := ⟨_, rfl⟩
  obtain ⟨Sb, hSb⟩ : ∃ Sb : Finset Site, Sb = (Fintype.piFinset fun i => Finset.Icc (a₀ i) (a₀ i + n)).filter
      fun b => cube b N ⊆ cube a₀ n := ⟨_, rfl⟩
  obtain ⟨hcard, hmem⟩ := card_subcubes a₀ n N hN1 Sb (hSb ▸ Finset.filter_subset _ _)
  have hIb : ∀ (b : Site) (m : ℕ), J ^ 100 ≤ (m : ℝ) → (m : ℝ) ≤ J ^ (B ^ 3) → ∀ 𝒢 : Finpartition (cube b m),
      IsGridOfLevel (ellOf J) (cube b m) 𝒢 → P (bad b m 𝒢) ≤ ENNReal.ofReal ((m : ℝ) ^ (-D0)) ∧
        aJ ≤ (M : ℝ) ^ (-(0.45 : ℝ)) ∧ eJ ≤ (M : ℝ) ^ (-(0.41 : ℝ)) := by
    intro b m hm hm' 𝒢 h𝒢
    have h := hI5 M hMI cf hcf hdeg Ω mΩ P ℱ W hW j (cube b m) m E 𝒢 [] (hdatum b m hm hm' 𝒢 h𝒢)
    rw [hbad, haJ, heJ]
    exact h
  refine measure_cover P _ (bad a₀ n 𝒢Λ) (fun b => bad b N (𝒢s b)) Sb (fun ω hω => ?_)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (-D0)) (Real.rpow_nonneg (Nat.cast_nonneg N) (-D0))
    (hIb a₀ n hn100 hnB 𝒢Λ h𝒢Λ).1 (fun b _ => (hIb b N hN100 hNB (𝒢s b) (h𝒢s b)).1)
    (union_bound hJ hB hD (hD0def ▸ le_max_right _ _) hJr hrJ rfl hNJ hcard)
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_iUnion₂] at hcon
  obtain ⟨hgΛ, hgS⟩ := hcon
  refine hω ?_
  obtain ⟨-, haM, heM⟩ := hIb a₀ n hn100 hnB 𝒢Λ h𝒢Λ
  rw [hbad] at hgΛ hgS
  have hgoodΛ : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢Λ [] aJ eJ
      (hermitianBM (walkMatrix cf (cube a₀ n)) W sJ ω) := not_not.1 hgΛ
  obtain ⟨⟨ha0, hmono⟩, hfΛ⟩ := hcube a₀ n hn100 hnB 𝒢Λ h𝒢Λ _ hgoodΛ haM heM
  have hsubf : ∀ b : Site, cube b N ⊆ cube a₀ n →
      GoodFacts cf J E CF' sol (cube b N) (hermitianBM (walkMatrix cf (cube b N)) W sJ ω) := by
    intro b h
    have hbS : b ∈ Sb := by
      rw [hSb]
      exact Finset.mem_filter.2 ⟨hmem b h, h⟩
    have hg : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E (𝒢s b) [] aJ eJ
        (hermitianBM (walkMatrix cf (cube b N)) W sJ ω) := by
      by_contra hb
      exact hgS ⟨b, hbS, hb⟩
    exact (hcube b N hN100 hNB (𝒢s b) (h𝒢s b) _ hg haM heM).2
  intro H' inp
  have hex : ∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g := by
    obtain ⟨gE, hpos, -⟩ := hfΛ
    exact ⟨gE, hpos⟩
  refine ⟨hex, ⟨𝒢Λ, aJ, max eJ 0, ha0, haM, le_max_right _ _,
    max_le heM (Real.rpow_nonneg (Nat.cast_nonneg _) _), hdatum a₀ n hn100 hnB 𝒢Λ h𝒢Λ, hmono⟩, ?_⟩
  rw [hNdef] at hsubf
  exact hgoodev M J E CF' v₀ CN B cstar sol cf a₀ n hc0 hc1 hcf hdeg hJ hE2.le hv0 hv' hJv hCN hJC hCF0 hCFM h1M
    (hMJ j) hn100 hnB (hagr10 J hJA hJ0.le) Ω W ω hfΛ hsubf

end QD.M11Interior
