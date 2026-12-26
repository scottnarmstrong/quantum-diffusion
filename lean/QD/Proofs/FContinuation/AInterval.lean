module

public import QD.Proofs.FContinuation.PartA
public import QD.Proofs.FContinuation.Glue
public import QD.Proofs.FContinuation.Setting

/-!
# Proposition 11.5, part (a) on one doubling interval, for the data of the statement

Source: (statement, (a)) and ("Take `w = J^{0.00005}` ... The change of a block is at most
`C R^{200} ῡ (1 + √(w/M))`, giving (a)."). For the input `H'`, the stop `σ` and the event `B` of the statement (through the
conditions `okFC` up to `σ` and range one), on one doubling interval `[s_a, s_b]`, at a parameter `z ∈ U` and sites `x, y`: the
probability given `ℱ_{s_J}` that, on `B`, a block of the selected resolvent changes by more than `J^{0.00003} h_a^{-1/2}` between
two times of `[s_a, s_b ∧ σ]` is at most `C exp(C M - c J^{0.00005})`.

The regularized family and filtration `ℱ₂` of `exists_regular` carry the stop of the interval (`exists_intervalStop_ok`); on the
event off the null set it is `σ ∧ s_b` with the input of the statement, and `blockChange` applies with `w = J^{0.00005}`; the
factor is `≤ J^{0.00003}` (`block_factor`). For `M = 0` or `s_a = s_b` there is nothing to prove.
-/

@[expose] public section

open MeasureTheory Set QD.Lib.RegularStop QD.Lib.DoublingScales
open scoped NNReal ENNReal

namespace QD.FContinuation

open QD.Lib.CubeBox

/-- `matOpNorm 0 = 0`. -/
lemma matOpNorm_zero' {σ : Type*} [Fintype σ] [DecidableEq σ] : matOpNorm (0 : Matrix σ σ ℂ) = 0 := by
  simp [matOpNorm]

/-- A block of the zero matrix, or of any matrix with `M = 0`, has norm zero. -/
lemma matOpNorm_block_eq_zero {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (x y : Λ)
    (h : M = 0 ∨ Z = 0) : matOpNorm (block Z x y) = 0 := by
  have e : block Z x y = 0 := by
    rcases h with h | h
    · subst h
      exact Subsingleton.elim _ _
    · subst h
      rfl
  rw [e, matOpNorm_zero']

/-- `1 - s_J = J^{-2} ≤ 1/4` for `J ≥ 2`. -/
lemma one_sub_timeOf_le {J : ℝ} (hJ : 2 ≤ J) : 1 - timeOf J ≤ 1 / 4 := by
  rw [one_sub_timeOf, Real.rpow_neg (by linarith), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have : (4 : ℝ) ≤ J ^ 2 := by nlinarith
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

lemma finalTime_le_one {n : ℕ} (hn : 1 ≤ n) (η : ℝ) : M7.finalTime n η ≤ 1 ∧ (η = 0 → M7.finalTime n η < 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  unfold M7.finalTime
  refine ⟨?_, fun h => ?_⟩
  · split_ifs <;> linarith
  · rw [ite_eq_left h]; linarith

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **Part (a) on one doubling interval.** -/
theorem partA_interval (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt) (hex : QD.ExitStopping.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {qStar : ℕ} (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ C c' ε₂₀ J₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (ν₀ : ℝ) (M : ℕ) (J : ℝ), J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Icc a b) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ sF) → ∀ B : Set Ω,
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ sb' : ℝ,
      M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) (heightLength (1 - (t : ℝ)) η) =
        M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - sb') η) (heightLength (1 - (t : ℝ)) η) →
      okFC c n J (J ^ ν₀) ε₂ η U 𝒢 sJ sb' qStar Cd further t (H' t ω) (H' sJ ω)) →
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → IsRangeOne (H' t ω)) →
    ∀ (k : ℕ) (sa sb : ℝ≥0), sJ ≤ sa → sb ≤ sF →
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
    ∀ z ∈ U, ∀ x y : Λ, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧
          J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
            matOpNorm (block (selR c s₂ z (H' s₂ ω) - selR c s₁ z (H' s₁ ω)) x y)}) ≤
        ENNReal.ofReal (C * Real.exp (C * M - c' * J ^ (0.00005 : ℝ))) * P A := by
  have hq1 : 1 ≤ qStar := by
    have : (1 : ℝ) < qStar := lt_of_le_of_lt (by norm_num) hq
    exact_mod_cast this.le
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hε₂₀, hBC⟩ :=
    blockChange hInc hob hstab hc0 hc1 ha hab hb qStar hq1 Cd (by linarith) further hfur
  obtain ⟨J₁, -, hBF⟩ := block_factor (C := C) (Cd := Cd) hC.le (by linarith)
  obtain ⟨δ, m, hδ, hm, hmar⟩ := exists_margin ha hab hb
  refine ⟨C, c', min ε₂₀ (min (δ / 4) (min (m / 4) (1 / 4))), max (max L₀ J₁) 2, hC, hc', by positivity, ?_⟩
  intro ε₂ hε0 hε ν₀ M J hJ n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI σ hσ hσF B hok hr
    k sa sb hJa hbF hak hbm z hz x y A hA
  obtain ⟨hJ2, hν0, hν1, hn1, hMJ, -, hη0, hηJ, hηn, hUim, hU0⟩ := setting_facts hset hUc
  have hJL : L₀ ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJJ₁ : J₁ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hεbc : ε₂ ≤ ε₂₀ := hε.trans (min_le_left _ _)
  have hεδ' : ε₂ ≤ δ / 4 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεm : ε₂ ≤ m / 4 := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε4 : ε₂ ≤ 1 / 4 := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεδ : 2 * ε₂ < δ := by linarith
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  -- times and heights
  have hsJ14 : 1 - (sJ : ℝ) ≤ 1 / 4 := hsJ ▸ one_sub_timeOf_le hJ2
  have hsJ2 : 1 / 2 ≤ (sJ : ℝ) := by linarith
  obtain ⟨hF1', hFη'⟩ := finalTime_le_one hn1 η
  have hF1 : (sF : ℝ) ≤ 1 := hsF ▸ hF1'
  have hFη : η = 0 → (sF : ℝ) < 1 := fun h => hsF ▸ hFη' h
  have hbFR : (sb : ℝ) ≤ sF := hbF
  have hJaR : (sJ : ℝ) ≤ sa := hJa
  have hb1 : (sb : ℝ) ≤ 1 := hbFR.trans hF1
  have hb1η : η = 0 → (sb : ℝ) < 1 := fun h => hbFR.trans_lt (hFη h)
  have hpos : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hposb : 0 < 1 - (sb : ℝ) + η := by linarith
  have hhalf0 : J / 2 ≤ heightLength (1 - timeOf J) η := half_le_heightLength_sJ hJ1 hη0 hηJ
  have hhJ0 : 0 < heightLength (1 - timeOf J) η := by linarith
  have hJ0' : 0 < heightLength (1 - (sJ : ℝ)) η := hsJ ▸ hhJ0
  have hhJa : heightLength (1 - timeOf J) η ≤ heightLength (1 - (sa : ℝ)) η := by
    rw [hak, ← hsJ]
    exact le_mul_of_one_le_left hJ0'.le (one_le_pow₀ (by norm_num))
  have hhalf : J / 2 ≤ heightLength (1 - (sa : ℝ)) η := hhalf0.trans hhJa
  have hapos : 0 < heightLength (1 - (sa : ℝ)) η := by linarith
  set thr : ℝ := J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) with hthr
  have hthr0 : 0 < thr := mul_pos (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_pos_of_pos hapos _)
  -- the trivial cases
  by_cases htriv : M = 0 ∨ sb ≤ sa
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨-, s₁, s₂, h1, h2, h3, -, h5⟩
    refine absurd h5 (not_lt.2 (le_of_eq_of_le (matOpNorm_block_eq_zero x y ?_) hthr0.le))
    rcases htriv with h | h
    · exact Or.inl h
    · have e : s₁ = s₂ := le_antisymm h2 (h3.trans (h.trans h1))
      rw [e, sub_self]
      exact Or.inr rfl
  push Not at htriv
  obtain ⟨hM0, hsab'⟩ := htriv
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 hM0
  -- the margins on `U`
  have hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ ∧
      (η = 0 → z.re ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary z.re).im) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hmar z.re (hUre z hz)
    exact ⟨hUim z hz, h1.le, h2, fun _ => ⟨h1, by linarith⟩⟩
  have hbox : IsBox Λ := isBox_of_isCubeOfSide hΛ hn1
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  -- the regularized family and the stop of the interval
  obtain ⟨N, hNm, hN0, hW₂, hWc, hoff⟩ := exists_regular haug hrc hW
  rcases exists_intervalStop_ok hstab hex hc0 hc1 hbox hc hdeg (Nat.pos_of_ne_zero hM0) hR hη0 hδ hεδ hε0 hU hU0 𝒢
      (by linarith) (fun F hF => by linarith [(hfur F hF).2]) hNm hN0 (fun i t => hW₂.2.2.2.1 i t) hWc hoff hBI hJa
      hsab'.le hbF hF1 hFη (fun _ => by linarith) (k := k) hJ0' hpos hak hbm hσ hσF hok hr with
    hno | ⟨Ht, Ht₀, τ, hτ, hτab, hHm, -, hHc, hfor, hin, hev⟩
  · refine le_trans (measure_mono (t := N) ?_) (by simp [hN0])
    rintro ω ⟨⟨-, hωB⟩, s₁, s₂, h1, h2, -, h4, -⟩
    by_contra hωN
    exact absurd ((h1.trans h2).trans h4) (not_le.2 (hno ω hωB hωN))
  · have hzre : z.re ∈ Icc a b := hUre z hz
    have hzeq : (⟨z.re, η⟩ : ℂ) = z := Complex.ext rfl (hUim z hz).symm
    have hzU : (⟨z.re, η⟩ : ℂ) ∈ U := hzeq ▸ hz
    have hlam := (hmar z.re hzre).2.1
    have hhh : ∀ t : ℝ≥0, sa ≤ t → t ≤ sb →
        heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - (t : ℝ)) η ∧
          heightLength (1 - (t : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η := fun t h1 h2 =>
      heightLength_doubling (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2) hposb hbm
    have hw : (1 : ℝ) ≤ J ^ (0.00005 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    have hA₂ : MeasurableSet[filt₂ P ℱ sa] A := le_filt₂ P ℱ sa _ (ℱ.mono hJa _ hA)
    have key := hBC ν₀ hν0 (by rw [← ten_rpow_neg_sixteen]; exact hν1) J hJL ε₂ hε0 hεbc Λ n hΛ hbox c hc hdeg M hM1 hMJ
      z.re η hzre hη0 hη1 δ hδ hεδ hlam U 𝒢 hzU sJ sa sb hsJ2 hsJ.ge (hJa.trans_lt hsab') hJa hsab'.le hb1 hb1η hhh
      hhJ0 hhJa hhalf Ω mΩ P (filt₂ P ℱ) _ hW₂ τ hτ (fun ω => (hτab ω).1) Ht Ht₀ hHm hHc hfor hin
      (J ^ (0.00005 : ℝ)) hw x y A hA₂
    have hfac := hBF J hJJ₁ ν₀ hν0 hν1 M hM1
    set E' : Set Ω := {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (τ ω) sb ∧
        C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) *
            heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ))) * (1 + √(J ^ (0.00005 : ℝ) / M)) <
          matOpNorm (block (selR c t₂ ⟨z.re, η⟩ (Ht t₂ ω) - selR c t₁ ⟨z.re, η⟩ (Ht t₁ ω)) x y)} with hE'
    have hun : P (A ∩ E' ∪ N) ≤ P (A ∩ E') := by
      calc P (A ∩ E' ∪ N) ≤ P (A ∩ E') + P N := measure_union_le _ _
        _ = P (A ∩ E') := by rw [hN0, add_zero]
    refine le_trans (measure_mono ?_) (hun.trans key)
    rintro ω ⟨⟨hωA, hωB⟩, s₁, s₂, h1, h2, h3, h4, h5⟩
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    have hτω : τ ω = min (σ ω) sb := (hev ω hωB hωN ((h1.trans h2).trans h4)).1
    refine Or.inl ⟨hωA, s₁, s₂, h1, h2, le_min (hτω ▸ le_min h4 h3) h3, ?_⟩
    · obtain ⟨-, -, hHt⟩ := hev ω hωB hωN ((h1.trans h2).trans h4)
      have hs₂F : s₂ ≤ sF := h3.trans hbF
      rw [hzeq, hHt s₁ (hJa.trans h1) (h2.trans hs₂F), hHt s₂ ((hJa.trans h1).trans h2) hs₂F]
      refine lt_of_le_of_lt ?_ h5
      have hh : 0 ≤ heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hapos.le _
      calc C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) *
              heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ))) * (1 + √(J ^ (0.00005 : ℝ) / M))
          = C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp))) *
              (1 + √(J ^ (0.00005 : ℝ) / M)) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ thr := mul_le_mul_of_nonneg_right hfac hh

end QD.FContinuation
