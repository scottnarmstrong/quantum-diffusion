module

public import QD.Proofs.FContinuation.AInterval
public import QD.Lib.PersistShared

/-!
# Proposition 11.5, part (a): the union over the doubling intervals, parameters and blocks

proof of Proposition 11.5 ("Summing the failure bounds over the `O(1 + log n)` intervals, the ... blocks ... gives at
most `C (n + M)^C exp(CM - c J^{0.00005})`"). A doubling interval is fixed by its index `k < n` (`index_le`, and the heights are
injective in the time); there are at most two parameters and `n^6` pairs of sites. With `n, M ≤ e^{R}`, `R = J^{ν₀}`
(`log(n + M) ≤ R`), the failure probability of (a) for the trace fields `gP` (equal on the event to the selected ones) is at
most `K exp(K R - c J^{0.00005})`.
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal ENNReal

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A doubling interval is fixed by its index. -/
lemma doubling_unique {η sJ sF : ℝ} {k : ℕ} {sa sb sa' sb' : ℝ} (hpos : 0 < 1 - sF + η) (ha : sa ≤ sF) (ha' : sa' ≤ sF)
    (hb : sb ≤ sF) (hb' : sb' ≤ sF)
    (hak : heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η)
    (hak' : heightLength (1 - sa') η = 2 ^ k * heightLength (1 - sJ) η)
    (hbm : heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η))
    (hbm' : heightLength (1 - sb') η = min (2 * heightLength (1 - sa') η) (heightLength (1 - sF) η)) :
    sa = sa' ∧ sb = sb' := by
  have e : sa = sa' := eq_of_heightLength_eq (η := η) (by linarith) (by linarith) (hak.trans hak'.symm)
  refine ⟨e, eq_of_heightLength_eq (η := η) (by linarith) (by linarith) ?_⟩
  rw [hbm, hbm', e]

/-- The count `n · 2 · n^6 ≤ 2 e^{7R}` times `C e^{CM}` is at most `K e^{K R}`. -/
lemma count_le {C : ℝ} (hC : 0 < C) {n M : ℕ} {R : ℝ} (hn : 1 ≤ n) (hlog : Real.log (n + M) ≤ R) (hM : (M : ℝ) ≤ R)
    (u : ℕ) (hu : u ≤ 2) (w : ℝ) :
    (n : ℝ) * u * (n ^ 3 * n ^ 3) * (C * Real.exp (C * M - w)) ≤ (2 * C + 7) * Real.exp ((2 * C + 7) * R - w) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR : (n : ℝ) ≤ Real.exp R := by
    calc (n : ℝ) ≤ n + M := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      _ = Real.exp (Real.log (n + M)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp R := Real.exp_le_exp.2 hlog
  have hR0 : 0 ≤ R := le_trans (Nat.cast_nonneg M) hM
  have hu' : (u : ℝ) ≤ 2 := by exact_mod_cast hu
  have h7 : (n : ℝ) * (n ^ 3 * n ^ 3) ≤ Real.exp (7 * R) := by
    calc (n : ℝ) * (n ^ 3 * n ^ 3) = n ^ 7 := by ring
      _ ≤ Real.exp R ^ 7 := pow_le_pow_left₀ hn0.le hnR 7
      _ = Real.exp (7 * R) := by rw [← Real.exp_nat_mul]; norm_num
  have hE : Real.exp (C * M - w) ≤ Real.exp (C * R - w) := Real.exp_le_exp.2 (by nlinarith)
  calc (n : ℝ) * u * (n ^ 3 * n ^ 3) * (C * Real.exp (C * M - w))
      = (u * C) * ((n : ℝ) * (n ^ 3 * n ^ 3)) * Real.exp (C * M - w) := by ring
    _ ≤ (2 * C) * Real.exp (7 * R) * Real.exp (C * R - w) := by
        gcongr
    _ = (2 * C) * Real.exp ((C + 7) * R - w) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (2 * C + 7) * Real.exp ((2 * C + 7) * R - w) := by
        gcongr
        · linarith
        · nlinarith

/-- **Part (a) for all doubling intervals, parameters and blocks.** `GP` is any family equal on the event, up to `σ`, to the
resolvent of the selected trace field. -/
theorem partA_union (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt) (hex : QD.ExitStopping.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {qStar : ℕ} (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ K c' ε₂₀ J₀ : ℝ, 0 < K ∧ 0 < c' ∧ 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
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
    ∀ GP : ℂ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, GP z t ω = selR c t z (H' t ω)) →
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
          heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
          heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
          ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z ∈ U, ∃ x y : Λ,
            J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
              matOpNorm (block (GP z s₂ ω - GP z s₁ ω) x y)}) ≤
        ENNReal.ofReal (K * Real.exp (K * J ^ ν₀ - c' * J ^ (0.00005 : ℝ))) * P A := by
  obtain ⟨C, c', ε₂₀, J₀, hC, hc', hε₂₀, hI⟩ :=
    partA_interval hInc hob hstab haug hrc hex hc0 hc1 ha hab hb hq hCd hfur
  refine ⟨2 * C + 7, c', ε₂₀, J₀, by linarith, hc', hε₂₀, ?_⟩
  intro ε₂ hε0 hε ν₀ M J hJ n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI σ hσ hσF B hok hr
    GP hGP A hA
  obtain ⟨hJ2, -, -, hn1, hMJ, hlog, hη0, hηJ, hηn, -, -⟩ := setting_facts hset hUc
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hpos : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hJh : 1 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_sJ hJ1 hη0 hηJ
    rw [← hsJ] at this
    linarith
  have hFn : heightLength (1 - (sF : ℝ)) η ≤ n := hsF ▸ heightLength_finalTime_le hn1 hηn
  -- the event of one index, parameter and block
  let cond : ℕ → ℝ≥0 → ℝ≥0 → Prop := fun k sa sb => sa ≤ sb ∧ sJ ≤ sa ∧ sb ≤ sF ∧
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η)
  let ev : ℕ → ℂ → Λ → Λ → Set Ω := fun k z x y => A ∩ B ∩ {ω | ∃ sa sb : ℝ≥0, cond k sa sb ∧
    ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧
      J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
        matOpNorm (block (selR c s₂ z (H' s₂ ω) - selR c s₁ z (H' s₁ ω)) x y)}
  set bd : ℝ := C * Real.exp (C * M - c' * J ^ (0.00005 : ℝ)) with hbd
  have hone : ∀ k, ∀ z ∈ U, ∀ x y, P (ev k z x y) ≤ ENNReal.ofReal bd * P A := by
    intro k z hz x y
    by_cases hk : ∃ sa sb, cond k sa sb
    · obtain ⟨sa, sb, hc'⟩ := hk
      refine le_trans (measure_mono ?_) (hI ε₂ hε0 hε ν₀ M J hJ n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF
        hsJ hsF H' hBI σ hσ hσF B hok hr k sa sb hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2 z hz x y A hA)
      rintro ω ⟨hωAB, sa', sb', hc'', h⟩
      have hsF' : ∀ s s' : ℝ≥0, s ≤ s' → s' ≤ sF → (s : ℝ) ≤ sF := fun s s' h h' => NNReal.coe_le_coe.2 (h.trans h')
      obtain ⟨e1, e2⟩ := doubling_unique (η := η) (sJ := sJ) hpos (hsF' _ _ hc''.1 hc''.2.2.1) (hsF' _ _ hc'.1 hc'.2.2.1)
        (hsF' _ _ le_rfl hc''.2.2.1) (hsF' _ _ le_rfl hc'.2.2.1) hc''.2.2.2.1 hc'.2.2.2.1 hc''.2.2.2.2 hc'.2.2.2.2
      have e1' : sa' = sa := NNReal.coe_injective e1
      have e2' : sb' = sb := NNReal.coe_injective e2
      subst e1' e2'
      exact ⟨hωAB, h⟩
    · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨-, sa, sb, hc', -⟩
      exact hk ⟨sa, sb, hc'⟩
  have hU2 : U.toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le U).trans ?_
    rcases hUc with ⟨-, E, rfl⟩ | ⟨-, ⟨hlen, -⟩, -⟩
    · simp
    · omega
  have hsub : A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z ∈ U, ∃ x y : Λ,
        J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
          matOpNorm (block (GP z s₂ ω - GP z s₁ ω) x y)} ⊆
      ⋃ k ∈ Finset.range n, ⋃ z ∈ U.toFinset, ⋃ x : Λ, ⋃ y : Λ, ev k z x y := by
    rintro ω ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z, hz, x, y, hlt⟩
    have hab' : sa ≤ sb := (g1.trans g2).trans g3
    have hk : k < n := index_le hJh (NNReal.coe_le_coe.2 (hab'.trans h2)) hpos hFn h3
    refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, Set.mem_iUnion₂.2 ⟨z, List.mem_toFinset.2 hz,
      Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨y, ⟨hωA, hωB⟩, sa, sb, ⟨hab', h1, h2, h3, h4⟩, s₁, s₂, g1, g2, g3, g4, ?_⟩⟩⟩⟩
    rwa [← hGP ω hωB s₂ ((h1.trans g1).trans g2) g4 z hz, ← hGP ω hωB s₁ (h1.trans g1) (g2.trans g4) z hz]
  have hbd0 : 0 ≤ bd := by positivity
  calc _ ≤ P (⋃ k ∈ Finset.range n, ⋃ z ∈ U.toFinset, ⋃ x : Λ, ⋃ y : Λ, ev k z x y) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range n, ∑ z ∈ U.toFinset, ∑ x : Λ, ∑ y : Λ, P (ev k z x y) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ∑ z ∈ U.toFinset, ∑ x : Λ, ∑ y : Λ, ENNReal.ofReal bd * P A := by
        gcongr with k hk z hz x hx y hy
        exact hone k z (List.mem_toFinset.1 hz) x y
    _ = ((n * U.toFinset.card * (Λ.card * Λ.card) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal bd * P A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        push_cast
        ring
    _ = ENNReal.ofReal ((n * U.toFinset.card * (Λ.card * Λ.card) : ℕ) * bd) * P A := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg (n * U.toFinset.card * (Λ.card * Λ.card))), ENNReal.ofReal_natCast]
        exact (mul_assoc _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [QD.Lib.PersistShared.card_cube hΛ, hbd]
        push_cast
        exact count_le hC hn1 hlog hMJ _ hU2 _

end QD.FContinuation
