module

public import QD.Proofs.Persist.Parts
public import QD.Proofs.Persist.P3Jumps
public import QD.Proofs.Persist.SchattenGood

/-!
# Persistence, part 3 (Schatten): the tested pairs and boxes, the start and the jumps

Proposition 8.11 (Steps 4 and 5) and §8.2 ((P3)). `schattenK_of_testPart`: part 3 of the tests at
a time gives the Schatten test of every tested pair `(γ_F, k)` on every box of `𝒦` (the start, with `θ = 1/8` at `s_in`);
`exists_bad_of_not_testPart3`: if part 3 fails, it fails for some family `F`, tested `k` and box `Λ'`; `schatten_jump_sum`: the
jumps of the maximum of the two sides of the Schatten test on `Λ` over the corrections `≤ t` after which `k` is tested sum to at
most `1/8`, by (P3) and `normSchatten_eq`.
-/

public section

open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The boxes of part 3 at time `t`: `𝒦(h₀)` for the continuation, `{Λ}` with jumps. -/
@[expose] def BoxAt (cont : Bool) (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (η t sIn sFin : ℝ) (Λ' : Finset (Fin 3 → ℤ)) : Prop :=
  if cont then M4.IsContinuationBox Λ n
    (M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - t) η)) Λ'
  else Λ' = Λ

/-- **Part 3 of the tests gives the Schatten test of each tested pair on each box.** -/
lemma schattenK_of_testPart {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : TestPart 3 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm)
    (F : Option (ℕ × ℝ)) (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) (k : Fin 3 → ℕ)
    (hk1 : cont = true → multiIndexAbs k = famOrd qstar F)
    (hk2 : cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) (Λ' : Finset (Fin 3 → ℤ))
    (hΛ' : BoxAt cont Λ n η t sIn sFin Λ') :
    SchattenK θ (if cont then M4.fCont (heightLength (1 - t) η) else M4.fJump L) (heightLength (1 - t) η)
      (if cont then 10 ^ 9 else qpol) S g₀ (famGamma cont L J Cd η qstar F t) k G Λ' := by
  cases cont
  · simp only [TestPart, OrbPart, BoxAt, Bool.false_eq_true, ite_false, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide] at h hΛ' ⊢
    have hF' : F = none := by
      rcases hF with h' | ⟨h', -⟩
      · exact h'
      · exact absurd h' (by decide)
    subst hF'
    exact h (famGamma false L J Cd η qstar none t, k) ((mem_jumpTested (J := J) (Cd := Cd)).2 ⟨rfl, hk2 rfl⟩) Λ' hΛ'
  · simp only [TestPart, OrbPart, BoxAt, ite_true, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ite_false] at h hΛ' ⊢
    have hF' : F = none ∨ ∃ F' ∈ further, F = some F' := by
      rcases hF with h' | ⟨-, h'⟩
      · exact Or.inl h'
      · exact Or.inr h'
    exact h (famGamma true L J Cd η qstar F t, k) (mem_continuationTested.2 ⟨F, hF', rfl, hk1 rfl⟩) Λ' hΛ'

/-- **If part 3 fails, it fails for a tested pair and a box.** -/
lemma exists_bad_of_not_testPart3 {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : ¬ TestPart 3 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm) :
    ∃ (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ) (Λ' : Finset (Fin 3 → ℤ)),
      (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧
      (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) ∧ BoxAt cont Λ n η t sIn sFin Λ' ∧
      ¬ SchattenK θ (if cont then M4.fCont (heightLength (1 - t) η) else M4.fJump L) (heightLength (1 - t) η)
        (if cont then 10 ^ 9 else qpol) S g₀ (famGamma cont L J Cd η qstar F t) k G Λ' := by
  by_contra hne
  push Not at hne
  apply h
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ite_false, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
    rintro ⟨γ, k⟩ hp Λ' hΛ'
    obtain ⟨h1, h2, h3⟩ := (mem_jumpTested (J := J) (Cd := Cd) (η := η)).1 hp
    simp only at h1 h2 h3
    subst h1
    have := hne none k Λ' (Or.inl rfl) (fun h => absurd h (by decide)) (fun _ => ⟨h2, h3⟩)
      (by simpa [BoxAt] using hΛ')
    simpa using this
  · simp only [TestPart, OrbPart, ite_true, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ite_false]
    rintro ⟨γ, k⟩ hp Λ' hΛ'
    obtain ⟨F, hF, h1, h2⟩ := (mem_continuationTested (L := L)).1 hp
    simp only at h1 h2
    subst h1
    have hF' : F = none ∨ (true = true ∧ ∃ F' ∈ further, F = some F') := by
      rcases hF with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, h'⟩
    have := hne F k Λ' hF' (fun _ => h2) (fun h => absurd h (by decide)) (by simpa [BoxAt] using hΛ')
    simpa using this

/-- **The jumps of the Schatten test with jumps** sum to at most `1/8` ((P3)). -/
lemma schatten_jump_sum {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L J Cd η : ℝ}
    {qpol qstar : ℕ} (hq : 1 ≤ qpol) {qmax : ℝ≥0 → ℕ} {C : Finset ℝ≥0}
    {G Gpre : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hP3 : M4.PersistP3 S g₀ G₀ L η qpol qstar qmax C Gpre G)
    (hL : 0 < L) {k : Fin 3 → ℕ} {Tw : Finset ℝ≥0} {t : ℝ≥0}
    (hsub : ∀ e ∈ Tw, e ≤ t → e ∈ C ∧ qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax e) {ξ : ℝ → ℝ}
    (hξ : ∀ e ∈ Tw, e ≤ t → ξ e = famGamma false L J Cd η qstar none e (multiIndexAbs k) ^ 2 *
      (M4.fJump L * heightLength (1 - e) η ^ 2) ^ 2 ∧ 0 < ξ e) (adj : Bool) (x₀ : Λ) {ψ : Fin M → ℂ}
    (hψ : M3.IsUnitVec ψ) :
    let X : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ := fun i G' =>
      schattenNorm (2 * qpol) (sideL M Λ i * M4.weightedDisplaced S g₀ (fun _ => 1) k
        (Matrix.of (Matrix.of.symm (if adj then G'ᴴ else G'))) * sideR M Λ i) ^ 2
    ∑ e ∈ Tw with e ≤ t, |max (X false (G e) / ξ e) (X true (G e) / ξ e) -
      max (X false (Gpre e) / ξ e) (X true (Gpre e) / ξ e)| ≤ 1 / 8 := by
  intro X
  classical
  have hfam : ∀ e : ℝ≥0, famGamma false L J Cd η qstar none e = M3.jumpDenominators L (heightLength (1 - e) 0) qstar :=
    fun e => rfl
  have h1 : ∀ e ∈ Tw.filter (· ≤ t), |max (X false (G e) / ξ e) (X true (G e) / ξ e) -
      max (X false (Gpre e) / ξ e) (X true (Gpre e) / ξ e)| =
      |M4.normSchatten (M4.fJump L) (heightLength (1 - e) η) qpol
          (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - e) 0) qstar) k
            (if adj then (G e)ᴴ else G e)) Λ -
        M4.normSchatten (M4.fJump L) (heightLength (1 - e) η) qpol
          (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - e) 0) qstar) k
            (if adj then (Gpre e)ᴴ else Gpre e)) Λ| := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hξe, hξ0⟩ := hξ e he.1 he.2
    rw [hfam] at hξe
    have hfh0 : 0 ≤ M4.fJump L * heightLength (1 - e) η ^ 2 := by
      unfold M4.fJump
      positivity
    have hfh : 0 < M4.fJump L * heightLength (1 - e) η ^ 2 := by
      refine lt_of_le_of_ne hfh0 fun h0 => ?_
      rw [← h0] at hξe
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hξe
      exact hξ0.ne' hξe
    have hγ : M3.jumpDenominators L (heightLength (1 - e) 0) qstar (multiIndexAbs k) ≠ 0 := by
      intro h0
      rw [h0] at hξe
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hξe
      exact hξ0.ne' hξe
    rw [normSchatten_eq hq adj (G e) S g₀ hγ hfh hξe Λ, normSchatten_eq hq adj (Gpre e) S g₀ hγ hfh hξe Λ]
  rw [Finset.sum_congr rfl h1]
  have hsub' : Tw.filter (· ≤ t) ⊆ C.filter fun e => qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax e := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hC, hk⟩ := hsub e he.1 he.2
    exact Finset.mem_filter.2 ⟨hC, hk⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun e _ _ => abs_nonneg _).trans ?_
  exact (hP3 adj x₀ ψ hψ k).2.2.1

end QD.Persist
