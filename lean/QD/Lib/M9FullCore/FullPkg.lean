module

public import QD.Lib.M9FullCore.SubPkg
public import QD.Lib.M9FullCore.FullOmega
public import QD.Lib.M9FullCore.FullStep
public import QD.Lib.M9FullCore.FullEv2
public import QD.Lib.M9FullCore.FullSite
public import QD.Lib.M9FullCore.GoodEv
public import QD.Lib.M9FullCore.RowsInst
public import QD.Lib.UpperExists
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.PosSemidefShift
public import QD.Lib.CubeDist
public import QD.Lib.ProfileBounds
public import QD.Lib.GridBoxCells
public import QD.Lib.ErrorBoundSmall
public import QD.Statements.M9.M9WalkClaim
public import QD.Statements.M2.M2Agreement

/-!
# Lemma 14.20: the full cube on the good event (Steps 1-3)

On the good event `GoodEv` (Lemma 14.9, Lemma 14.16 and the norm bounds at
every site), `full_det` runs the proof of Lemma 14.20 up to the use of Lemma 14.19 on the full cube:
1. `sub_pkg` on the inward subcube `Λₓ` of side `⌈J^{80}⌉` of every site `x` (Step 1: the positive branch at `E` and the
   upper solution `g'ₓ` at `z₀ = E + iJ^{-10}`);
2. the upper solution `g₁` of the full cube at `z₀`, Lemma 6.17 against every `Λₓ` (`agreement_inward`, precision
   `N'`), the walk kernels of (14.32) (`walk_at`), and `full_asm`: the hypotheses of Lemma 14.19 on the full cube at
   `z₀` with `C₁ = 2C_z` (Step 2; the rms of each cell of `𝒢` from the subcube of one of its sites);
3. Lemma 14.19 on the full cube (the pair `(J^{1+γ₄/5}, J^{1+γ₄/4})`, `C_par = 2`): the positive branch `g` at `E`, the
   middle profile and the tails `n^{-N}` at every branch within `2J^{-10}` of `E`; `full_back`: the normalized conjugate error
   at `E` (Step 3).
The conclusion is that of `M9FullextraClaim` at `ω`, with `C_full` the constant of Lemma 14.19.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

/-- **The full cube on the good event.** -/
theorem full_det (hEnd : QD.Endnorm.Stmt) (hAgr : QD.M2Agreement.Stmt) (hRem : QD.M9Removal.Stmt)
    (hTails : QD.M9Tails.Stmt) (hChg : QD.M9Change.Stmt) (hPar : QD.Paramchange.Stmt) (hWalk : QD.M9WalkClaim.Stmt) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp =>
  ∀ Ccor N : ℝ, ∃ Cfull q₁₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ →
  ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∀ Ca Ce : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, 1 ≤ j →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), lengthJ M p.B j ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢 : Finpartition (cube a₀ n), IsGridOfLevel (ellOf (lengthJ M p.B j)) (cube a₀ n) 𝒢 →
  ∀ 𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊),
    (∀ x ∈ cube a₀ n, IsGridOfLevel (ellOf (lengthJ M p.B j)) _ (𝒢s x)) →
  ∀ (Ω : Type) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω),
    GoodEv p Cpr Cemp Ca Ce Ccor εc q₁ c j a₀ n E 𝒢s W ω →
    let S := walkMatrix c (cube a₀ n)
    let J := lengthJ M p.B j
    let s := timeOf J
    let τ := tauOf J
    let m := mscBoundary E
    let H := hermitianBM S W s.toNNReal ω
    ∃ g : cube a₀ n → ℂ, IsPositiveBranch H S s E g ∧
      τ * matOpNorm (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ -
        walkKernel S s m (conj m)) ≤ ε ∧
      ∀ (z : ℂ) (gz : cube a₀ n → ℂ), 0 ≤ z.im → ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) → (z.im = 0 → z = E) →
        M4.IsStabilityBranch H S s z gz →
        (∀ x y : cube a₀ n, matOpNorm (block (shiftedResolvent H S s z gz) x y) ≤
            Cfull * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
        BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) (shiftedResolvent H S s z gz) := by
  have hS : M9Prefix _ := sub_pkg hEnd hRem hTails hChg hPar
  have hC : M9Prefix _ := hChg
  refine (hS.and hC).mono fun a b cstar Cpr Cbulk p Cemp hf h => ?_
  obtain ⟨hS, hC⟩ := h
  obtain ⟨ha, hab, hb, hc0, hc1, hCpr, hCbulk, hp, hqs, -, -, hqMid, -, -⟩ := hf
  obtain ⟨-, -, -, hB2, -⟩ := QD.Lib.M9CellsShared.parameter_bounds hp hqs
  have hB1 : 1 ≤ p.B := by linarith
  have hγ0 : 0 < p.γ₁ := hp.2.2.2.2.2.2.2.2.2.1
  have hγν : p.γ₁ < 10 ^ (-6 : ℤ) * p.ν₀ := hp.2.2.2.2.2.2.2.2.2.2.1
  have hν0 : 0 < p.ν₀ := hp.1
  have hν1 : p.ν₀ ≤ 10 ^ (-16 : ℤ) := hp.2.1
  have hγ4 : 0 < p.γ₄ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hγ4' : p.γ₄ < 10 ^ (-6 : ℤ) / 201 := lt_of_lt_of_le hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (min_le_right _ _)
  have hγsmall : 2 * p.γ₁ < 0.0005 := by
    have : (10 : ℝ) ^ (-6 : ℤ) * p.ν₀ ≤ 10 ^ (-6 : ℤ) * 10 ^ (-16 : ℤ) := by gcongr
    norm_num at this hγν ⊢; linarith
  have hγ1 : p.γ₁ ≤ 1 := by linarith
  have hq1 : 1 ≤ p.qMid := by
    have h1 : 4 * (p.q₀ + 210) ≤ p.qMid := hp.2.2.2.2.2.2.2.2.1
    have h2 : 10 ^ 13 * (1 + max p.qStar p.m) < p.q₀ := hp.2.2.2.2.1
    have h3 : 0 ≤ max p.qStar p.m := by
      obtain ⟨k, hk⟩ := hqs; exact (le_max_left _ _).trans' (by rw [hk]; exact Nat.cast_nonneg k)
    linarith
  have hq0 : 0 < p.qMid := by linarith
  -- the bulk interval
  set A₀ := max |a| |b| with hA₀
  have hA₀0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
  have hA₀2 : A₀ < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA₀x : ∀ x ∈ Set.Icc a b, |x| ≤ A₀ := fun x hx =>
    abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  set A := 3 / 2 + A₀ / 4 with hA
  have hA2 : A < 2 := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨Ck, c', hCk, hcw, hwk⟩ := walk_at hWalk hc0 hc1 hA0 hA2
  obtain ⟨cA, J₀A, hcA, hJ₀A, hAg⟩ := agreement_inward hAgr hB1
  intro Ccor N
  obtain ⟨Cz, hCz, Ctl, hS⟩ := hS Ccor
  obtain ⟨N₀f, C₂, hC₂, hCf⟩ := hC (2 * Cz) 2 N (by positivity)
  set N₀ := max N₀f 0 with hN₀
  set aq := (p.qMid + 1) / 2 with haq
  set N' := N₀ + aq + 300 with hN'
  set Nb := N₀ + 300 with hNb
  have hN₀0 : 0 ≤ N₀ := le_max_right _ _
  have haq0 : 0 ≤ aq := by positivity
  obtain ⟨CN, hCN, hAg⟩ := hAg N' (by positivity)
  obtain ⟨q₁₀, hS⟩ := hS Nb
  refine ⟨C₂, q₁₀, fun ε hε => ?_⟩
  obtain ⟨εf, hεf, M₀f, hCf⟩ := hCf 1 one_pos
  have hδs : 0 < min 1 (Cz / 12) := lt_min one_pos (by positivity)
  obtain ⟨εs₀, hεs₀, hS⟩ := hS (min 1 (Cz / 12)) hδs
  set εa := min (min εf (ε / 2)) (1 / 8) with hεa
  have hεa0 : 0 < εa := lt_min (lt_min hεf (by positivity)) (by norm_num)
  have hεaf : εa ≤ εf := (min_le_left _ _).trans (min_le_left _ _)
  have hεa2 : εa ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεa8 : εa ≤ 1 / 8 := min_le_right _ _
  refine ⟨min εs₀ (εa / 40), lt_min hεs₀ (by positivity), fun εc hεc hεcle q₁ hq₁ Ca Ce => ?_⟩
  obtain ⟨Ms, hS⟩ := hS εc hεc (hεcle.trans (min_le_left _ _)) q₁ hq₁ Ca Ce
  have hεc40 : εc ≤ εa / 40 := hεcle.trans (min_le_right _ _)
  obtain ⟨h₀, hps⟩ := parStep_of hPar
  set C0 := max (2 * Cz) (max (CN + 2) (2 ^ aq / Cz + 6)) with hC0
  set e := min (εa / 12) (Cz / 6) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((sub_eventually (B := p.B) (γ₁ := 2 * p.γ₁) (Ccor := Ccor) (Ctl := Ctl)
    (Ca := Ca) (h₀ := max h₀ J₀A) hB2 (by positivity) hγsmall (show 0 < εa / 4 by positivity) hA2 hA0
    (show (0 : ℝ) ≤ Cbulk by linarith) (show (0 : ℝ) < 1 / 2 - A₀ / 4 by linarith)).and
    ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
      (full_ev_J (C₀ := C0) (show 0 < εa / 4 by positivity) one_pos hγ0)).and
    ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (full_small (B' := p.B ^ 3) (γ := p.γ₄ / 5) (Ck := Ck)
      (c' := c') (CN := CN) (Nb := Nb) (N' := N') (by positivity) hCk hcw hCN.le (by linarith) (by linarith) he0)).and
      (eventually_ge_atTop 1))))
  refine ⟨max (max M₀f Ms) M₁, fun M hM c hc hdeg j hj a₀ n hn1 hn2 E hE 𝒢 h𝒢 𝒢s h𝒢s Ω W ω hgood => ?_⟩
  intro S J s τ m H
  have hMf : M₀f ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMs : Ms ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨hev1, hev2, hev3, hM1⟩ := hM₁ M ((le_max_right _ _).trans hM)
  obtain ⟨⟨a1, a2, -, a4, a5, a6, a7, a8, a9, a10⟩, -, a12, a13⟩ := hev1 j hj
  have hM0 : 0 < M := by omega
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hev2 j
  have hJ2 : 2 ≤ J := a1
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hst : s = 1 - τ := by simp only [s, τ, timeOf, tauOf]
  have hs0 : 0 ≤ s := by rw [hst]; linarith
  have hs1 : s < 1 := by rw [hst]; linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hEA : |E| ≤ A := by
    have := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hA₀x hE
    rw [hA]; linarith
  have hE2 : |E| ≤ 2 := by linarith
  set L := ⌈J ^ 3⌉₊ with hL
  have hJn : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hn1' : (1 : ℝ) ≤ n := hJn.trans hn1
  have hn1N : 1 ≤ n := by exact_mod_cast hn1'
  have hk : ⌈J ^ (80 : ℝ)⌉₊ ≤ n := by
    rw [Nat.ceil_le]; exact (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hn1
  have hkJ : (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ≤ J ^ (p.B ^ 3) := (Nat.cast_le.2 hk).trans hn2
  have hJm : J ≤ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ ≤ ⌈J ^ (80 : ℝ)⌉₊ := Nat.le_ceil _
  have hJnn : J ≤ (n : ℝ) := hJm.trans (Nat.cast_le.2 hk)
  have : Nonempty (cube a₀ n) := QD.Lib.FContinuationShared.nonempty_of_cube ⟨a₀, rfl⟩ hn1N
  have hνJ : J ^ (p.ν₀ / 2) ≤ J := by
    calc J ^ (p.ν₀ / 2) ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by
          have : p.ν₀ ≤ 1 := hν1.trans (by norm_num)
          linarith)
      _ = J := Real.rpow_one J
  obtain ⟨hHn, hsite⟩ := hgood
  have hHerm : ∀ (Λ : Finset (Fin 3 → ℤ)) (c' : Cond),
      (hermitianBM (walkMatrix c' Λ) W s.toNNReal ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian ∧
        IsRangeOne (hermitianBM (walkMatrix c' Λ) W s.toNNReal ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    fun Λ c' => ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩
  -- Step 1 on every subcube
  choose hHx hDir V gt hCor using fun x : cube a₀ n => hsite x.1 x.2
  have hsub := fun x : cube a₀ n =>
    hS M hMs c hc hdeg j hj n hk hn2 _ (isCubeOfSide_inwardSubcube a₀ n x.1 _) E hE (𝒢s x.1) (h𝒢s x.1 x.2)
      (subInput p c j a₀ n x.1 W ω) (V x) (gt x) (hHerm _ c).1 (hHerm _ c).2 (hDir x) (hCor x)
  choose gE hgE using hsub
  choose g' hg' using fun x => (hgE x).2.2.2.2.2.2.2.2.2
  -- the full cube at `z₀`
  obtain ⟨g₁, hg₁s, hg₁im⟩ := QD.Lib.UpperExists.upper_exists hM0 (hHerm (cube a₀ n) c).1
    (QD.Lib.Walk.walkMatrix_nonneg hc' hdeg) (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM0
      (hHerm (cube a₀ n) c).1 _) hs0 hs1.le (⟨E, J ^ (-10 : ℝ)⟩ : ℂ) hη0
  have hup : IsUpperSolution H S s ⟨E, J ^ (-10 : ℝ)⟩ g₁ := ⟨hη0, hg₁s, hg₁im⟩
  have hup' : IsUpperSolution H S (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ := by
    rw [upper_eq]; exact hup
  have hagree := fun x : cube a₀ n => hAg J n (le_of_max_le_right a2) hn1N hn2 a₀ x.1 _ hk cstar hc0 hc1 c hc hdeg M
    hM1 W s.toNNReal ω (hHn.trans hνJ) ((hHx x).trans hνJ) E g₁ (g' x) hE2 hup' (hg' x).1
  -- numerical facts
  have hC0n : C0 ≤ (n : ℝ) := b2.trans hJnn
  have hC0a : CN + 2 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hC0b : 2 ^ aq / Cz + 6 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  have hC0c : 2 * Cz ≤ C0 := le_max_left _ _
  have haqC : 0 ≤ 2 ^ aq / Cz := by positivity
  obtain ⟨hη1n, hηprof, htl₁⟩ := eta_facts (n := (n : ℝ)) (CN := CN) (N' := N') (Nb := Nb) (N₀ := N₀) (a := aq)
    hCz haq0 hN₀0 (by rw [hN']; linarith) (by rw [hN']; linarith) (by rw [hNb]; linarith) (by linarith)
    (by linarith)
    (by
      have h2 : 2 ^ aq / Cz ≤ (n : ℝ) := by linarith
      rwa [div_le_iff₀ hCz, mul_comm] at h2)
  have hJ6 : 6 ≤ J := by linarith
  have hCz89 : 2 * Cz ≤ J ^ (89 : ℝ) := by
    have h1 : C0 ≤ J ^ (89 : ℝ) := by
      have h := b5
      rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_one (by positivity)] at h
      exact h
    linarith
  have hL3 : J ^ 3 ≤ (L : ℝ) := Nat.le_ceil _
  have hrL : J ^ (1 + p.γ₄ / 5) ≤ (L : ℝ) := by
    refine le_trans ?_ hL3
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hJ1
      (by push_cast; linarith [hγ4'.le, show (10 : ℝ) ^ (-6 : ℤ) / 201 ≤ 1 by norm_num])
  have hρ : 2 * J ^ (52 : ℝ) + (L : ℝ) + 2 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by
    have : 0 ≤ J ^ (52 : ℝ) := by positivity
    have : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    linarith
  have hδs0 : 0 ≤ min 1 (Cz / 12) := hδs.le
  -- Step 2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := asm_omega hM1 hk hc' hdeg hJ6 hEA hA2 a4 a6 a12 b4 (by positivity)
    hγ1 hCz hCk hcw hCN hCpr hq1 hn1 b6 hL3 hrL hη1n hηprof htl₁ hCz89 hεc.le hεc40 hδs0 (min_le_right _ _)
    (min_le_left _ _) (min_le_right _ _) (hev3 j (n : ℝ) hn1 hn2 L hL3) h𝒢 hup
    (fun x => subInput p c j a₀ n x.1 W ω) gE g'
    (fun x => (hgE x).2.2.2.1) (fun x => (hg' x).2.1) (fun x => (hg' x).2.2.1) (fun x => (hg' x).2.2.2.1)
    (fun x => (hg' x).2.2.2.2.1) (fun x => (hg' x).2.2.2.2.2.1) (fun x => (hg' x).2.2.2.2.2.2.2.2.2.1)
    (fun x => (hg' x).2.2.2.2.2.2.2.2.2.2.1)
    (fun x σ y w => hwk J E _ _ hJ2 hJm (isCubeOfSide_inwardSubcube a₀ n x.1 _) hEA c hc hdeg σ y w)
    (fun σ y w => hwk J E n (cube a₀ n) hJ2 hJnn ⟨a₀, rfl⟩ hEA c hc hdeg σ y w)
    (hagree (Classical.arbitrary _)).1.1 (fun x => (hagree x).1.2.1) (fun x => (hagree x).2 L hρ)
  -- Step 3: Lemma 14.19 on the full cube
  have hnear0 : 0 ≤ (⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im ∧ ‖(⟨E, J ^ (-10 : ℝ)⟩ : ℂ) - E‖ ≤ 2 * J ^ (-10 : ℝ) ∧
      ((⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im = 0 → (⟨E, J ^ (-10 : ℝ)⟩ : ℂ) = E) := by
    refine ⟨hη0.le, ?_, fun h => absurd h hη0.ne'⟩
    have : (⟨E, J ^ (-10 : ℝ)⟩ : ℂ) - E = ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [← upper_eq]; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    linarith
  have hn1N₀ : (n : ℝ) ^ (-N₀) ≤ (n : ℝ) ^ (-N₀f) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg (le_max_left _ _))
  obtain ⟨⟨g, hg⟩, hall⟩ := hCf M hMf c hc hdeg j n hn2 (cube a₀ n) n ⟨a₀, rfl⟩ le_rfl 𝒢 h𝒢 E hE H (hHerm _ c).1
    (hHerm _ c).2 _ _ (Or.inr ⟨rfl, rfl⟩) ⟨E, J ^ (-10 : ℝ)⟩ g₁ hnear0 h1 h2 h3 (h4.trans hεaf) (h5.trans hεaf)
    (fun Q hQ => (h6 Q hQ).trans hεaf) h7 (QD.Lib.BlockTails.blockTails_mono h8 le_rfl hn1N₀)
  refine ⟨g, hg, ?_, fun z gz hz0 hz1 hz2 hzs => ?_⟩
  · -- the conjugate error at `E`
    have hmOf : (fun z : ℂ => if z.im = 0 then mscBoundary z.re else scStieltjes z) ⟨E, J ^ (-10 : ℝ)⟩ =
        scStieltjes ⟨E, J ^ (-10 : ℝ)⟩ := by simp [hJ0.ne']
    rw [hmOf] at h4 h5
    have hR1 : 1 ≤ J ^ (2 * p.γ₁) := a8
    have hγJ : 2 * Cz ≤ J ^ p.γ₁ := hC0c.trans b3
    have hJγ0 : 0 < J ^ p.γ₁ := Real.rpow_pos_of_pos hJ0 _
    have hJ2γ : J ^ (2 * p.γ₁) = J ^ p.γ₁ * J ^ p.γ₁ := by
      rw [two_mul, Real.rpow_add hJ0]
    have hK0 : 0 ≤ Cpr * p.qMid * J := by positivity
    have hblk : ∀ x y : cube a₀ n, matOpNorm (block (shiftedResolvent H S s ⟨E, J ^ (-10 : ℝ)⟩ g₁) x y) ≤
        J ^ (2 * p.γ₁) := fun x y => by
      refine (h2 x y).trans ?_
      have hpr := QD.Lib.ProfileBounds.profile_le_one (Cpr := Cpr) (by linarith) hq0.le hJ0.le x.1 y.1
      have hpr0 : 0 ≤ profile Cpr p.qMid J x.1 y.1 := by
        unfold profile; positivity
      rw [hJ2γ]
      calc 2 * Cz * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1 ≤ 2 * Cz * J ^ p.γ₁ * 1 :=
            mul_le_mul_of_nonneg_left hpr (by positivity)
        _ ≤ J ^ p.γ₁ * J ^ p.γ₁ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hγJ hJγ0.le
    have hIm : ∀ x : cube a₀ n, (matImPart (block (shiftedResolvent H S s ⟨E, J ^ (-10 : ℝ)⟩ g₁) x x) -
        (((J ^ (2 * p.γ₁))⁻¹ : ℝ) : ℂ) • 1).PosSemidef := fun x => by
      refine QD.Lib.PosSemidefShift.posSemidef_sub_smul_of_le (h3 x) ?_
      rw [hJ2γ, Real.rpow_neg hJ0.le, ← mul_inv]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hγJ hJγ0.le)
    have hτ5 : 0 ≤ τ * J ^ (-5 : ℝ) := by positivity
    have a5' := a5
    rw [mul_add] at a5'
    have a7' := a7
    have hsmall0 : εa + τ * (2 * (256 / (4 - A ^ 2)) +
        32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * τ⁻¹ ^ 2) ≤ 1 / 2 := by
      rw [mul_add]; linarith
    have hback := full_back hEnd hc0 hc1 ⟨a₀, rfl⟩ hc hdeg hM1 (hHerm _ c).1 hJ2 hA2 hEA a4
      (fun z z' g' => hps J (le_of_max_le_left a2) cstar hc0 hc1 n (cube a₀ n) ⟨a₀, rfl⟩ c hc hdeg M hM0 H
        (hHerm _ c).1 z z' g')
      hup hR1 hblk hIm h4 h5 hsmall0 a9 (a10 n hn2) hg
    refine hback.trans ?_
    linarith
  · obtain ⟨hb, -, ht, -⟩ := hall z gz ⟨hz0, hz1, hz2⟩ hzs
    exact ⟨hb, ht⟩

end QD.Lib.M9FullCore
