module

public import QD.Statements.M9.M9Removal
public import QD.Statements.M9.M9Tails
public import QD.Statements.M9.M9Change
public import QD.Lib.M9FullCore.Prefix
public import QD.Lib.M9FullCore.SubHyps
public import QD.Lib.M9FullCore.SubStep
public import QD.Lib.M9FullCore.ParSub
public import QD.Lib.M9FullCore.SubEv
public import QD.Lib.M9CellsShared
public import QD.Lib.FContinuationShared
public import QD.Lib.BlockTails

/-!
# Lemma 14.20: the subcube package (Step 1 with its constants)

"On this intersection Lemma 14.17 and Lemma 14.18 apply on each subcube, with
the precision required by both uses of Lemma 14.19. Use Lemma 14.19 on the subcubes to pass to `E + iJ^{-10}`."
`sub_pkg` is a consequence of the input statements Lemma 14.2, Lemma 14.17, Lemma 14.18, Lemma 14.19 and Proposition 12.1, in
the quantifier order of the paper after the common prefix (`M9Prefix`): for the constant `C_cor` of
Lemma 14.16 there are `Cz` (the block constant at `z₀`, from Lemma 14.19 with `N = 0`, independent of the tail precision
`N_big`, see the quantifier note in `QD/Proofs/M9Full.lean`) and `C_tl`; for every `N_big` a profile order `q₁₀`; for every
`δ > 0` a precision `ε₀`; then for `ε ≤ ε₀`, `q₁ ≥ q₁₀`, `C_𝖺, C_𝖾` and large `M`, on every subcube of side `⌈J^{80}⌉` (inside a
cube of side `n ≤ J^{B³}`) with the events `DirEv`, `CorrEv` of Lemma 14.17: the positive branch `g` at `E` with the bounds
of Lemma 14.17 and Lemma 14.18, the errors `≤ 2ε`, and the upper solution `g'` at `z₀ = E + iJ^{-10}` with the block
profile `CzJ^{γ₁}p`, the floor, the tails `n^{-N_big}` beyond `J^{1+γ₄/5}`, displacement `≤ 2δ`, the comparisons of
Proposition 12.1, the errors at `z₀` `≤ 3ε` and the cell root mean squares `≤ 3ε` against `msc(z₀)`.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.Lib.M9FullCore

/-- **The subcube package.** -/
theorem sub_pkg (hEnd : QD.Endnorm.Stmt) (hRem : QD.M9Removal.Stmt) (hTails : QD.M9Tails.Stmt)
    (hChg : QD.M9Change.Stmt) (hPar : QD.Paramchange.Stmt) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp =>
  ∀ Ccor : ℝ, ∃ Cz : ℝ, 0 < Cz ∧ ∃ Ctl : ℝ, ∀ Nbig : ℝ, ∃ q₁₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∀ Ca Ce : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, 1 ≤ j →
  ∀ n : ℕ, ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ ≤ n → (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf (lengthJ M p.B j)) Λ 𝒢 →
        let S := walkMatrix c Λ
        let J := lengthJ M p.B j
        let Jm := lengthJ M p.B (j - 1)
        let s := timeOf J
        let τ := tauOf J
        let 𝒬 := cellAverage 𝒢
        let m := mscBoundary E
        -- the conclusions of Lemma 14.16 for the correction `V` and the branch `gt` of `H - V`
        let CorrEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
          fun H V gt =>
            let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
            let Xp := twoRes Gt Gtᴴ
            let Xpp := twoRes Gt Gt
            let a' := errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ)
            IsSmallCorrection p.Bs Jm V ∧ IsPositiveBranch (H - V) S s E gt ∧
            IsUnit (1 + (τ : ℂ) • (Xp * (1 - cplx S))) ∧
            relNorm (realU S 𝒬 s E gt) (realC S 𝒬 s E gt Gt - realU S 𝒬 s E gt) ≤
              ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ (j - 1) + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) ∧
            matOpNorm (transfer S τ Xp - (transfer S τ Xp)ᵀ) ≤ Ccor * (J ^ (-p.γ₂) + Jm ^ (-0.1 : ℝ)) ∧
            τ * matOpNorm (Xp - walkKernel S s m (conj m)) ≤ ε ∧
            τ * matOpNorm (Xpp - walkKernel S s m m) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ∧
            (∀ k : Fin 3, displacementError τ 0 k Xp (walkKernel S s m (conj m)) ≤ ε) ∧
            (∀ x y : Λ, matOpNorm (block Gt x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) ∧
            ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q gt m ≤ a' ∧ ExcessesAtMost Cemp a' Q Gt gt
        -- the conclusions of Lemma 14.9 at every site
        let DirEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H =>
          ∀ x : Λ, (∀ y : Λ, matOpNorm (block (scalarResolvent J E H) x y) ≤ J ^ p.γ) ∧
            Matrix.PosSemidef (block (matImPart (scalarResolvent J E H)) x x - ((J ^ (-p.γ) : ℝ) : ℂ) • 1)
      ∀ (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gt : Λ → ℂ),
        H.IsHermitian → IsRangeOne H → DirEv H → CorrEv H V gt →
    ∃ g : Λ → ℂ, IsPositiveBranch H S s E g ∧
      let G := shiftedResolvent H S s (E : ℂ) g
      let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
      let z₀ : ℂ := (E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I
      let m₀ := scStieltjes z₀
      (∀ x y : Λ, matOpNorm (block G x y) ≤ J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - ((J ^ (-p.γ₁) : ℝ) : ℂ) • 1)) ∧
      RegularG2 S Cemp J E (errorBoundA M p.B Ca (j - 1) + Ctl * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))) H g ∧
      IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
      matOpNorm (realC S 𝒬 s E g G - realC S 𝒬 s E gt Gt) + matOpNorm (realU S 𝒬 s E g - realU S 𝒬 s E gt) +
        matOpNorm (transfer S τ (twoRes G Gᴴ) - transfer S τ (twoRes Gt Gtᴴ)) ≤ Ctl * J ^ (-0.35 : ℝ) ∧
      τ * matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ 2 * ε ∧
      τ * matOpNorm (twoRes G G - walkKernel S s m m) ≤ 2 * ε ∧
      (∀ k : Fin 3, displacementError τ 0 k (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ δ) ∧
      ∃ g' : Λ → ℂ, IsUpperSolution H S s z₀ g' ∧
        let G' := shiftedResolvent H S s z₀ g'
        (∀ x y : Λ, matOpNorm (block G' x y) ≤ Cz * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
        (∀ x : Λ, Matrix.PosSemidef (matImPart (block G' x x) - (((Cz⁻¹ * J ^ (-p.γ₁)) : ℝ) : ℂ) • 1)) ∧
        BlockTailsAtMost (J ^ (1 + p.γ₄ / 5)) ((n : ℝ) ^ (-Nbig)) G' ∧
        (∀ k : Fin 3, displacementError τ (J ^ (-10 : ℝ)) k (twoRes G' G'ᴴ) (walkKernel S s m₀ (conj m₀)) ≤ 2 * δ) ∧
        (∀ x x' y : Λ, ‖g' x - g x‖ + matOpNorm (block (G' - G) x' y) ≤ J ^ (-7 : ℝ)) ∧
        matOpNorm (G' - G) ≤ J ^ (-5 : ℝ) ∧
        matOpNorm (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) ∧
        matOpNorm (twoRes G' G' - twoRes G G) ≤ J ^ (-5 : ℝ) ∧
        τ * matOpNorm (twoRes G' G'ᴴ - walkKernel S s m₀ (conj m₀)) ≤ 3 * ε ∧
        τ * matOpNorm (twoRes G' G' - walkKernel S s m₀ m₀) ≤ 3 * ε ∧
        ∀ Q ∈ 𝒢.parts, rmsDeviation Q g' m₀ ≤ 3 * ε := by
  have hR : M9Prefix _ := hRem
  have hT : M9Prefix _ := hTails
  have hC : M9Prefix _ := hChg
  refine ((hR.and hT).and hC).mono fun a b cstar Cpr Cbulk p Cemp hf h => ?_
  obtain ⟨⟨hR, hT⟩, hC⟩ := h
  obtain ⟨ha, hab, hb, hc0, hc1, hCpr, hCbulk, hp, hqs, -, -, hqMid, -, -⟩ := hf
  obtain ⟨-, -, -, hB, -⟩ := QD.Lib.M9CellsShared.parameter_bounds hp hqs
  have hγ0 : 0 < p.γ₁ := hp.2.2.2.2.2.2.2.2.2.1
  have hγ1 : p.γ₁ < 10 ^ (-6 : ℤ) * p.ν₀ := hp.2.2.2.2.2.2.2.2.2.2.1
  have hν : p.ν₀ ≤ 10 ^ (-16 : ℤ) := hp.2.1
  have hγ : p.γ₁ < 0.0005 := by
    have : (10 : ℝ) ^ (-6 : ℤ) * p.ν₀ ≤ 10 ^ (-6 : ℤ) * 10 ^ (-16 : ℤ) :=
      mul_le_mul_of_nonneg_left hν (by positivity)
    norm_num at this hγ1 ⊢
    linarith
  set A₀ := max |a| |b| with hA₀
  have hA₀2 : A₀ < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA₀0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
  have hA₀x : ∀ x ∈ Set.Icc a b, |x| ≤ A₀ := fun x hx => by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]; exact (hx.2.trans (le_abs_self b)).trans (le_max_right _ _)
    · rw [abs_of_nonpos h0]; exact (neg_le_neg hx.1 |>.trans (neg_le_abs a)).trans (le_max_left _ _)
  set A := 3 / 2 + A₀ / 4 with hAdef
  have hA2 : A < 2 := by rw [hAdef]; linarith
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  intro Ccor
  obtain ⟨εr0, qr0, hεr0, hR⟩ := hR Ccor
  obtain ⟨Ctl, εt0, hεt0, hT⟩ := hT Ccor
  obtain ⟨N₀z, Cz, hCz, hC0⟩ := hC 1 1 0 one_pos
  refine ⟨Cz, hCz, Ctl, fun Nbig => ?_⟩
  obtain ⟨N₀b, Cb, -, hCb⟩ := hC 1 1 Nbig one_pos
  obtain ⟨qt0, hT⟩ := hT (max N₀z N₀b)
  refine ⟨max qr0 qt0, fun δ hδ => ?_⟩
  obtain ⟨εz, hεz, M₀z, hC0⟩ := hC0 δ hδ
  obtain ⟨εb, hεb, M₀b, hCb⟩ := hCb δ hδ
  obtain ⟨ε₁, hε₁, hT⟩ := hT (min δ 1) (lt_min hδ one_pos)
  refine ⟨min (min εr0 εt0) (min ε₁ (min (min εz εb / 2) (1 / 48))), by positivity,
    fun ε hε hεle q₁ hq₁ Ca Ce => ?_⟩
  have hεr : ε ≤ εr0 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεt : ε ≤ εt0 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ ε₁ := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεC : ε ≤ min εz εb / 2 :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε48 : ε ≤ 1 / 48 :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨MR, hR⟩ := hR ε hε hεr q₁ ((le_max_left _ _).trans hq₁) Ca Ce
  obtain ⟨MT, hT⟩ := hT ε hε hεt hε1 q₁ ((le_max_right _ _).trans hq₁) Ca Ce
  obtain ⟨h₀, hps⟩ := parStep_of hPar
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (sub_eventually (Ccor := Ccor) (Ctl := Ctl) (Ca := Ca) (h₀ := h₀)
    hB hγ0.le hγ hε hA2 hA0 (show (0 : ℝ) ≤ Cbulk by linarith) (show (0 : ℝ) < 1 / 2 - A₀ / 4 by linarith))
  refine ⟨max (max (max MR MT) (max M₀z M₀b)) (max M₁ 1), fun M hM c hc hdeg j hj n hn1 hn2 Λ hΛ E hE 𝒢 h𝒢 => ?_⟩
  intro S J Jm s τ 𝒬 m CorrEv DirEv H V gt hH hRO hDir hCor
  have hMR : MR ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hM)
  have hMT : MT ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hM)
  have hMz : M₀z ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hM)
  have hMb : M₀b ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hM)
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM0 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, hss, haT, hbulk⟩ := hM₁ M hM1 j hj
  have hJ2 : 2 ≤ J := a1
  have hJ0 : 0 < J := by linarith
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg hJ0.le _
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hEA : |E| ≤ A := by
    have := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hA₀x hE
    rw [hAdef]; linarith
  have hn1' : 1 ≤ n := by
    have h80 : 1 ≤ ⌈J ^ (80 : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact Real.rpow_pos_of_pos hJ0 _)
    exact h80.trans hn1
  have hk1 : 1 ≤ ⌈J ^ (80 : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact Real.rpow_pos_of_pos hJ0 _)
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hk1
  have hk2 : (⌈J ^ (80 : ℝ)⌉₊ : ℝ) ≤ J ^ (p.B ^ 3) := (Nat.cast_le.2 hn1).trans hn2
  -- Lemma 14.17 and Lemma 14.18
  obtain ⟨⟨g, hg⟩, hRall⟩ := hR M hMR c hc hdeg j hj Λ hΛ E hE 𝒢 h𝒢 H V gt hH hRO hDir hCor
  obtain ⟨hblk, him, -, hR1, hR2, -⟩ := hRall g hg
  obtain ⟨htl, hdisp, hG2, hU, hforms⟩ := hT M hMT c hc hdeg j hj Λ hΛ E hE 𝒢 h𝒢 H V gt hH hRO hDir hCor n hn1 hn2 g hg
  obtain ⟨-, -, -, -, -, hC1, hC2, -, -, -⟩ := hCor
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hq : 0 ≤ p.qMid := by obtain ⟨k, hk⟩ := hqMid; rw [hk]; exact Nat.cast_nonneg k
  set u := J ^ (-1 / 2 + p.γ₁) with hu
  set ε₂ := Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) with hε₂
  have hεz' : ε ≤ εz / 2 := hεC.trans (by have := min_le_left εz εb; linarith)
  have hεb' : ε ≤ εb / 2 := hεC.trans (by have := min_le_right εz εb; linarith)
  have hdisp1 : ∀ k : Fin 3, displacementError τ 0 k (twoRes (shiftedResolvent H S s (E : ℂ) g)
      (shiftedResolvent H S s (E : ℂ) g)ᴴ) (walkKernel S s (mscBoundary E) (starRingEnd ℂ (mscBoundary E))) ≤ 1 :=
    fun k => (hdisp k).trans (min_le_right _ _)
  have hyz := change_hyps_sub (ε := εz) hτ0 hg hblk him hR1 hR2 hC1 hC2 (by linarith) (by linarith) hG2 hℓ h𝒢
    (by linarith) hdisp1 (QD.Lib.BlockTails.blockTails_mono htl le_rfl
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1') (neg_le_neg (le_max_left N₀z N₀b))))
  have hyb := change_hyps_sub (ε := εb) hτ0 hg hblk him hR1 hR2 hC1 hC2 (by linarith) (by linarith) hG2 hℓ h𝒢
    (by linarith) hdisp1 (QD.Lib.BlockTails.blockTails_mono htl le_rfl
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1') (neg_le_neg (le_max_right N₀z N₀b))))
  have hnearE : 0 ≤ (E : ℂ).im ∧ ‖(E : ℂ) - E‖ ≤ 1 * J ^ (-10 : ℝ) ∧ ((E : ℂ).im = 0 → (E : ℂ) = E) :=
    ⟨by simp, by rw [sub_self, norm_zero]; positivity, fun _ => rfl⟩
  obtain ⟨-, hall0⟩ := hC0 M hMz c hc hdeg j n hn2 Λ ⌈J ^ (80 : ℝ)⌉₊ hΛ hn1 𝒢 h𝒢 E hE H hH hRO
    (J ^ (1 + p.γ₄ / 10)) (J ^ (1 + p.γ₄ / 5)) (Or.inl ⟨rfl, rfl⟩) (E : ℂ) g hnearE hyz.1 hyz.2.1 hyz.2.2.1
    hyz.2.2.2.1 hyz.2.2.2.2.1 hyz.2.2.2.2.2.1 hyz.2.2.2.2.2.2.1 hyz.2.2.2.2.2.2.2
  obtain ⟨-, hallb⟩ := hCb M hMb c hc hdeg j n hn2 Λ ⌈J ^ (80 : ℝ)⌉₊ hΛ hn1 𝒢 h𝒢 E hE H hH hRO
    (J ^ (1 + p.γ₄ / 10)) (J ^ (1 + p.γ₄ / 5)) (Or.inl ⟨rfl, rfl⟩) (E : ℂ) g hnearE hyb.1 hyb.2.1 hyb.2.2.1
    hyb.2.2.2.1 hyb.2.2.2.2.1 hyb.2.2.2.2.2.1 hyb.2.2.2.2.2.2.1 hyb.2.2.2.2.2.2.2
  -- Proposition 12.1 from `E` to `z₀`
  have hpp := tau_err_le hτ0 hR2 hC2
  have hold := parOld_sub hEnd hc0 hc1 hΛ hc hdeg hM0 hH hJ2 hA2 hEA hg (by linarith) hq hblk him hpp
    (by linarith) a8 a9 (a10 _ hk2)
  set z₀ : ℂ := (E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I with hz₀
  have hz₀im : z₀.im = J ^ (-10 : ℝ) := by
    rw [hz₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have hη0 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hpar := hps J a2 cstar hc0 hc1 ⌈J ^ (80 : ℝ)⌉₊ Λ hΛ c hc hdeg M (by omega) H hH (E : ℂ) z₀ g (by simp)
    (by simpa using hη0) (by rw [hz₀im]; exact hη0) (by rw [hz₀im]) (by rw [hz₀, norm_upper_sub E _ hη0])
    (isStabilityBranch_real hg) hold
  obtain ⟨g', hup, hb', hi', -, hd', -, -, hXp', hXpp', hrms'⟩ :=
    sub_step (𝒢 := 𝒢) hc' hdeg (by linarith) hEA hA2 a4 (le_refl 1) hall0 hpar
  have hupb : M4.IsStabilityBranch H S s z₀ g' := Or.inl hup
  have hnear0 : 0 ≤ z₀.im ∧ ‖z₀ - E‖ ≤ 1 * J ^ (-10 : ℝ) ∧ (z₀.im = 0 → z₀ = E) :=
    ⟨by rw [hz₀im]; exact hη0, by rw [hz₀, norm_upper_sub E _ hη0, one_mul],
      fun h => absurd (h.symm.trans hz₀im) (Real.rpow_pos_of_pos hJ0 _).ne⟩
  have htlb := (hallb z₀ g' hnear0 hupb).2.2.1
  obtain ⟨h7, h5, hXp, hXpp⟩ := hpar.2 g' hupb
  have hy2 := change_hyps_sub (ε := 2 * ε) hτ0 hg hblk him hR1 hR2 hC1 hC2 (by linarith) (by linarith) hG2 hℓ h𝒢
    (by linarith) hdisp1 htl
  have hrms0 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ 2 * ε := by
    intro Q hQ
    simpa using hy2.2.2.2.2.2.1 Q hQ
  have hX1 := tau_err_le hτ0 hR1 hC1
  refine ⟨g, hg, hblk, him, hG2, hU, hforms, le_trans hX1 (by linarith), le_trans hpp (by linarith),
    fun k => (hdisp k).trans (min_le_left _ _), g', hup, hb', hi', htlb,
    fun k => (hd' k).trans (by linarith [hdisp k, min_le_left δ 1]), h7, h5, hXp, hXpp, ?_, ?_,
    fun Q hQ => (hrms' Q hQ).trans (by linarith [hrms0 Q hQ])⟩
  · refine le_trans (mul_le_mul_of_nonneg_left hXp' hτ0) ?_
    linarith [hX1, a5]
  · refine le_trans (mul_le_mul_of_nonneg_left hXpp' hτ0) ?_
    linarith [hpp, a5]

end QD.Lib.M9FullCore
