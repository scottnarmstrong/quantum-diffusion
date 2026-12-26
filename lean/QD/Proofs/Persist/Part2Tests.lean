module

public import QD.Proofs.Persist.Parts
public import QD.Proofs.Persist.P3Jumps

/-!
# Persistence, part 2 (block): the tested pairs, the start and the jumps

Proposition 8.11 (Step 4) and §8.2 ((P3)). `blockK_of_testPart`: part 2 of the tests at a time
gives the block test of every tested pair `(γ_F, k)` (the start, with `θ = 1/8` at `s_in`); `exists_bad_of_not_testPart`: if
part 2 fails, it fails for some family `F` and tested `k`; `block_jump_sum`: the jumps of the scalar block tests at unit
vectors over the corrections `≤ t` after which `k` is tested sum to at most `1/8`, by (P3) and `blockJump_le`.
-/

public section

open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Part 2 of the tests gives the block test of each tested pair.** -/
lemma blockK_of_testPart {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : TestPart 2 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm)
    (F : Option (ℕ × ℝ)) (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) (k : Fin 3 → ℕ)
    (hk1 : cont = true → multiIndexAbs k = famOrd qstar F)
    (hk2 : cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) :
    BlockK θ (if cont then M4.bCont J (heightLength (1 - t) η) else M4.bJump L) (famGamma cont L J Cd η qstar F t) k G := by
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ite_false, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, ite_true] at h ⊢
    have hF' : F = none := by
      rcases hF with h' | ⟨h', -⟩
      · exact h'
      · exact absurd h' (by decide)
    subst hF'
    exact h (famGamma false L J Cd η qstar none t, k) ((mem_jumpTested (J := J) (Cd := Cd)).2 ⟨rfl, hk2 rfl⟩)
  · simp only [TestPart, OrbPart, ite_false, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      ite_true] at h ⊢
    have hF' : F = none ∨ ∃ F' ∈ further, F = some F' := by
      rcases hF with h' | ⟨-, h'⟩
      · exact Or.inl h'
      · exact Or.inr h'
    exact h (famGamma true L J Cd η qstar F t, k) (mem_continuationTested.2 ⟨F, hF', rfl, hk1 rfl⟩)

/-- **If part 2 fails, it fails for a tested pair.** -/
lemma exists_bad_of_not_testPart {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : ¬ TestPart 2 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm) :
    ∃ (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧
      (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) ∧
      ¬ BlockK θ (if cont then M4.bCont J (heightLength (1 - t) η) else M4.bJump L) (famGamma cont L J Cd η qstar F t) k
        G := by
  by_contra hne
  push Not at hne
  apply h
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ite_false, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, ite_true]
    rintro ⟨γ, k⟩ hp
    obtain ⟨h1, h2, h3⟩ := (mem_jumpTested (J := J) (Cd := Cd) (η := η)).1 hp
    simp only at h1 h2 h3
    subst h1
    have := hne none k (Or.inl rfl) (fun h => absurd h (by decide)) (fun _ => ⟨h2, h3⟩)
    simpa using this
  · simp only [TestPart, OrbPart, ite_false, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ite_true]
    rintro ⟨γ, k⟩ hp
    obtain ⟨F, hF, h1, h2⟩ := (mem_continuationTested (L := L)).1 hp
    simp only at h1 h2
    subst h1
    have hF' : F = none ∨ (true = true ∧ ∃ F' ∈ further, F = some F') := by
      rcases hF with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, h'⟩
    have := hne F k hF' (fun _ => h2) (fun h => absurd h (by decide))
    simpa using this

/-- **The jumps of the block tests with jumps** sum to at most `1/8` ((P3)). -/
lemma block_jump_sum {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L J Cd η : ℝ}
    {qpol qstar : ℕ} {qmax : ℝ≥0 → ℕ} {C : Finset ℝ≥0} {G Gpre : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hP3 : M4.PersistP3 S g₀ G₀ L η qpol qstar qmax C Gpre G) (hL : 0 < L) {k : Fin 3 → ℕ} {Tw : Finset ℝ≥0}
    {t : ℝ≥0} (hsub : ∀ e ∈ Tw, e ≤ t → e ∈ C ∧ qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax e) {ξ : ℝ → ℝ}
    (hξ : ∀ e ∈ Tw, e ≤ t → ξ e = famGamma false L J Cd η qstar none e (multiIndexAbs k) * M4.bJump L ∧ 0 < ξ e)
    (adj : Bool) (x y : Λ) {u u' : Fin M → ℂ} (hu : M3.IsUnitVec u) (hu' : M3.IsUnitVec u') :
    ∑ e ∈ Tw with e ≤ t, |blockTest (M := M) k x y (oriL adj (G e), (u, u')) / (posFactor 1 * ξ e) -
      blockTest (M := M) k x y (oriL adj (Gpre e), (u, u')) / (posFactor 1 * ξ e)| ≤ 1 / 8 := by
  classical
  have hb : 0 < M4.bJump L := by unfold M4.bJump; positivity
  have hfam : ∀ e : ℝ≥0, famGamma false L J Cd η qstar none e = M3.jumpDenominators L (heightLength (1 - e) 0) qstar :=
    fun e => rfl
  have h1 : ∀ e ∈ Tw.filter (· ≤ t), |blockTest (M := M) k x y (oriL adj (G e), (u, u')) / (posFactor 1 * ξ e) -
      blockTest (M := M) k x y (oriL adj (Gpre e), (u, u')) / (posFactor 1 * ξ e)| ≤
      matOpNorm (M4.normBlock (M4.bJump L)
          (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - e) 0) qstar) k (if adj then (G e)ᴴ else G e)) x y -
        M4.normBlock (M4.bJump L) (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - e) 0) qstar) k
          (if adj then (Gpre e)ᴴ else Gpre e)) x y) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hξe, hξ0⟩ := hξ e he.1 he.2
    have hγ : 0 < M3.jumpDenominators L (heightLength (1 - e) 0) qstar (multiIndexAbs k) := by
      rw [← hfam]
      exact pos_of_mul_pos_left (hξe ▸ hξ0) hb.le
    exact blockJump_le adj (G e) (Gpre e) k x y hu hu' hγ hb (by rw [hξe, hfam])
  refine (Finset.sum_le_sum h1).trans ?_
  have hsub' : Tw.filter (· ≤ t) ⊆ C.filter fun e => qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax e := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hC, hk⟩ := hsub e he.1 he.2
    exact Finset.mem_filter.2 ⟨hC, hk⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun e _ _ => norm_nonneg _).trans ?_
  exact (hP3 adj x u hu k).2.2.2 x y

end QD.Persist
