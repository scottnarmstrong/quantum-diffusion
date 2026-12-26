module

public import QD.Defs.M8.Stopping
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Library: the comparison path of §13 near a time

The correction times are finitely many, the left limit of the comparison path, and the inserted corrections and drift
increments are Hermitian (§13.2). (Moved from the proof of `M8O11Claim`.)
-/

@[expose] public section

open scoped Matrix ComplexConjugate Topology
open Filter

namespace QD.Lib.M8Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma finite_correctionTimes {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) : {s : ℝ | M8.IsCorrectionTime ℓ ℓin s}.Finite := by
  refine Set.Finite.subset (((Finset.range (⌈ℓ⌉₊ + 1)).image fun i : ℕ => 1 - (2 ^ i * ℓin) ^ (-2 : ℝ)).finite_toSet.union
    (Set.toFinite {M8.startTime ℓin, M8.finTime ℓ})) ?_
  rintro s (h | ⟨i, -, hi, h⟩ | h)
  · exact Or.inr (Or.inl h)
  · refine Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, h.symm⟩))
    have h1 : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ i * ℓin := le_mul_of_one_le_right (by positivity) hL
    have h3 : (i : ℝ) < (⌈ℓ⌉₊ : ℝ) := (h1.trans_le h2).trans (hi.trans_le (Nat.le_ceil ℓ))
    exact Nat.lt_succ_of_lt (by exact_mod_cast h3)
  · exact Or.inr (Or.inr h)

lemma startTime_le_of_isCorrectionTime {ℓ ℓin s : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (h : M8.IsCorrectionTime ℓ ℓin s) :
    M8.startTime ℓin ≤ s := by
  have hL0 : 0 < ℓin := by linarith
  have key : ∀ x : ℝ, ℓin ≤ x → M8.startTime ℓin ≤ 1 - x ^ (-2 : ℝ) := fun x hx => by
    have := Real.rpow_le_rpow_of_nonpos hL0 hx (by norm_num : (-2 : ℝ) ≤ 0)
    unfold M8.startTime
    linarith
  rcases h with h | ⟨i, -, -, h⟩ | h
  · exact h.ge
  · rw [h]
    exact key _ (le_mul_of_one_le_left hL0.le (one_le_pow₀ one_le_two))
  · rw [h]
    exact key _ hLℓ

variable {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma finsum_corrections (hL : 1 ≤ ℓin) (p : ℝ → Prop) [DecidablePred p] :
    (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ p s'), Ytilde s')
      = ∑ s' ∈ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter p, Ytilde s' := by
  have hfin : {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ p s}.Finite :=
    (finite_correctionTimes (ℓ := ℓ) hL).subset fun s h => h.1
  have e : (∑ᶠ (s' : ℝ) (_ : M8.IsCorrectionTime ℓ ℓin s' ∧ p s'), Ytilde s')
      = ∑ᶠ s' ∈ {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ p s}, Ytilde s' := rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum Ytilde hfin]
  refine Finset.sum_congr (Finset.ext fun s => ?_) fun _ _ => rfl
  rw [hfin.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

lemma comparisonPathLeft_eq (hL : 1 ≤ ℓin) (t : ℝ) : M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t
    = Hhat t + ∑ s' ∈ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· < t), Ytilde s' := by
  rw [M8.comparisonPathLeft, finsum_corrections hL (· < t)]

lemma comparisonPath_eq (hL : 1 ≤ ℓin) (t : ℝ) : M8.comparisonPath ℓ ℓin Hhat Ytilde t
    = Hhat t + ∑ s' ∈ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t), Ytilde s' := by
  rw [M8.comparisonPath, finsum_corrections hL (· ≤ t)]

lemma comparisonPath_of_not (hL : 1 ≤ ℓin) {t : ℝ} (ht : ¬ M8.IsCorrectionTime ℓ ℓin t) :
    M8.comparisonPath ℓ ℓin Hhat Ytilde t = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t := by
  rw [comparisonPath_eq hL, comparisonPathLeft_eq hL]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun s hs => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset] at hs
  exact ⟨fun h => lt_of_le_of_ne h fun e => ht (e ▸ hs), le_of_lt⟩

lemma comparisonPath_of_isCorrectionTime (hL : 1 ≤ ℓin) {t : ℝ} (ht : M8.IsCorrectionTime ℓ ℓin t) :
    M8.comparisonPath ℓ ℓin Hhat Ytilde t = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t + Ytilde t := by
  rw [comparisonPath_eq hL, comparisonPathLeft_eq hL, add_assoc]
  congr 1
  have e : (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t)
      = insert t ((finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· < t)) := by
    ext s
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hs, h⟩
      rcases h.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hs, h⟩
    · rintro (rfl | ⟨hs, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hs, h.le⟩
  have hnm : t ∉ (finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· < t) := fun h =>
    lt_irrefl t (Finset.mem_filter.1 h).2
  rw [e, Finset.sum_insert hnm, add_comm]

lemma comparisonPathLeft_startTime (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) :
    M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin) = Hhat (M8.startTime ℓin) := by
  rw [comparisonPathLeft_eq hL, Finset.sum_eq_zero, add_zero]
  intro s hs
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hs
  exact absurd (startTime_le_of_isCorrectionTime hL hLℓ hs.1) (not_le.2 hs.2)

/-- The left limit of the comparison path is the limit of its left values. -/
lemma tendsto_comparisonPathLeft (hL : 1 ≤ ℓin) (hH : Continuous Hhat) (t : ℝ) :
    Tendsto (fun u => M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (𝓝[<] t)
      (𝓝 (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t)) := by
  set C := (finite_correctionTimes (ℓ := ℓ) hL).toFinset with hC
  have hev : ∀ᶠ u in 𝓝[<] t, C.filter (· < u) = C.filter (· < t) := by
    have h1 : ∀ᶠ u in 𝓝[<] t, ∀ s ∈ C.filter (· < t), s < u := by
      refine (eventually_all_finset _).2 fun s hs => ?_
      exact nhdsWithin_le_nhds (lt_mem_nhds (Finset.mem_filter.1 hs).2)
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hut
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.trans hut⟩, fun h => ⟨h.1, hu s (Finset.mem_filter.2 h)⟩⟩
  rw [comparisonPathLeft_eq hL, ← hC]
  refine (((hH.tendsto t).mono_left nhdsWithin_le_nhds).add_const (∑ s' ∈ C.filter (· < t), Ytilde s')).congr' ?_
  filter_upwards [hev] with u hu
  rw [comparisonPathLeft_eq hL, ← hC, hu]

lemma isHermitian_comparisonPathLeft (hL : 1 ≤ ℓin) (hH : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) (t : ℝ) :
    (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t).IsHermitian := by
  rw [comparisonPathLeft_eq hL]
  refine (hH t).add ?_
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
    fun s hs => hY s ?_
  exact (finite_correctionTimes (ℓ := ℓ) hL).mem_toFinset.1 (Finset.mem_filter.1 hs).1

lemma one_le_correctionsFrom (hL : 1 ≤ ℓin) {t : ℝ} (ht : M8.IsCorrectionTime ℓ ℓin t) :
    1 ≤ M8.correctionsFrom ℓ ℓin t :=
  by
  have hfin : {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ t ≤ s}.Finite :=
    (finite_correctionTimes (ℓ := ℓ) hL).subset fun s h => h.1
  exact (Set.ncard_pos hfin).2 ⟨t, ht, le_rfl⟩

/-! ### The inserted matrices -/

lemma isHermitian_truncatedCorrection (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ) :
    (M8.truncatedCorrection ℓin qmax γ Ψ B assign xQ Y).IsHermitian := by
  unfold M8.truncatedCorrection
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
    fun i _ => ?_
  have hbox : ∀ (Q : Finset (Fin 3 → ℤ)) (C : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ),
      C.IsHermitian → (M8.boxEmbed Q C).IsHermitian := by
    intro Q C hC
    refine Matrix.IsHermitian.ext fun p q => ?_
    unfold M8.boxEmbed
    by_cases hp : p.1.1 ∈ Q <;> by_cases hq : q.1.1 ∈ Q <;> simp only [hp, hq, dite_true, dite_false, star_zero]
    exact hC.apply _ _
  refine hbox _ _ ?_
  unfold M8.truncatedBoxPart M8.spectralTruncate
  have hsa : ∀ (f : ℝ → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), (cfc f A).IsHermitian :=
    fun f _ _ _ A => (cfc_predicate f A : IsSelfAdjoint (cfc f A))
  have h1 := hsa (fun t : ℝ => (Real.sqrt t)⁻¹)
    (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψ)
  have h2 := Matrix.isHermitian_mul_mul_conjTranspose
    (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψ))
    (hsa (fun t : ℝ => if |t| ≤ ℓin ^ (-10000 : ℝ) then t else 0)
      (cfc Real.sqrt (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψ)
        * M8.boxRestrict (M8.layerEnlarge Λ (B i))
          (∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y r)
        * cfc Real.sqrt (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qmax Ψ)))
  rw [h1.eq] at h2
  exact h2

lemma isHermitian_driftIncrement {Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ∀ u, (Hdot u).IsHermitian)
    (a b : ℝ) : (M8.driftIncrement Hdot a b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  have e : (fun u => Hdot u p q) = fun u => conj (Hdot u q p) := funext fun u => ((h u).apply p q).symm
  simp only [M8.driftIncrement, Matrix.of_apply, e, intervalIntegral.intervalIntegral_conj]
  rfl

lemma isRangeOne_driftIncrement {Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : ∀ u, IsRangeOne (Hdot u))
    (a b : ℝ) : IsRangeOne (M8.driftIncrement Hdot a b) := by
  intro x y hxy hnn
  ext i j
  have e : (fun u => Hdot u (x, i) (y, j)) = fun _ => 0 :=
    funext fun u => congrFun (congrFun (h u x y hxy hnn) i) j
  change (∫ u in a..b, Hdot u (x, i) (y, j)) = 0
  rw [e, intervalIntegral.integral_zero]

end QD.Lib.M8Path
