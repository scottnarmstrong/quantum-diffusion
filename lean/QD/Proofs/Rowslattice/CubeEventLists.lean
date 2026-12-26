module

public import QD.Proofs.Rowslattice.CubeSize

/-!
# Proposition 18.2, piece (a): the hypotheses of the list events at a mesh energy

proof of Proposition 18.2. At a mesh energy `E ∈ [a, b] ⊂ (a₀, b₀)`, the list `meshList r J ν₁ E` and the comparison
times `taSet r J ν₂ (meshList r J ν₁ E)` satisfy the list hypotheses of x.rows-event (entries with their data at level `j`) and
of Lemma 18.6 (the real reference is listed, every `s_b` is a comparison time). Sizes: `length_meshList_le`, `card_taSet_le`.
-/

@[expose] public section

namespace QD.Rowslattice

/-- The energy of every entry of the list lies within `2J^{ν₁}r⁻²` of the reference. -/
lemma abs_fst_sub_le_of_mem_meshList {r J ν₁ E : ℝ} (hJ : 0 < J) {e : ℝ × ℝ × List ℂ} (he : e ∈ meshList r J ν₁ E) :
    |e.1 - E| ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by
  have hw : 0 ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by positivity
  rcases mem_meshList.1 he with rfl | rfl | ⟨p, hp, rfl⟩
  · simpa using hw
  · simpa using hw
  · classical
    simp only [meshPoints, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨-, h₁, -⟩, -⟩ := hp
    obtain ⟨η, E₁, E₂⟩ := p
    have hrange : E - 2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ E + 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by linarith
    have h₁I := mem_Icc_of_mem_grid hrange (by positivity) h₁
    by_cases hE : E₁ = E₂
    · have e1 : meshEntry E (η, E₁, E₂) = (E₁, η, [(E₁ : ℂ) + (η : ℂ) * Complex.I]) := by
        simp [meshEntry, hE]
      rw [e1]
      exact abs_sub_le_iff.2 ⟨by linarith [h₁I.2], by linarith [h₁I.1]⟩
    · have e1 : meshEntry E (η, E₁, E₂) =
          (E, η, [(E₁ : ℂ) + (η : ℂ) * Complex.I, (E₂ : ℂ) + (η : ℂ) * Complex.I]) := by
        simp [meshEntry, hE]
      rw [e1]
      simpa using hw

/-- The real reference `(E, 0, [E])` is listed (hypothesis of Lemma 18.6). -/
lemma real_mem_meshList (r J ν₁ E : ℝ) : (E, (0 : ℝ), [(E : ℂ)]) ∈ meshList r J ν₁ E :=
  mem_meshList.2 (Or.inl rfl)

/-- **The list hypothesis of x.rows-event** at a mesh energy `E ∈ [a, b]`: every entry is an entry for the reference `E`
with its datum at level `j` on `I₀ = [a₀, b₀]`. -/
lemma meshList_entries_ok {M : ℕ} {B Cbulk r ν₁ E a b a₀ b₀ : ℝ} {j n : ℕ} {Λ : Finset (Fin 3 → ℤ)}
    {𝒢 : Finpartition Λ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hC : 0 ≤ Cbulk) (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n)
    (hn₁ : lengthJ M B j ^ (90 : ℝ) ≤ n) (hn₂ : (n : ℝ) ≤ lengthJ M B j ^ (B ^ 3))
    (hnJ : (n : ℝ) ^ (-2 : ℝ) ≤ lengthJ M B j ^ (-10 : ℝ)) (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) Λ 𝒢)
    (hE : E ∈ Set.Icc a b) (ha : a₀ + 2 * lengthJ M B j ^ ν₁ * (r ^ 2)⁻¹ ≤ a)
    (hb : b + 2 * lengthJ M B j ^ ν₁ * (r ^ 2)⁻¹ ≤ b₀) (hr : 1 ≤ r) (hJ : 1 ≤ lengthJ M B j) (hν₁ : 0 < ν₁)
    (hsmall : 2 * lengthJ M B j ^ ν₁ * (r ^ 2)⁻¹ ≤ lengthJ M B j ^ (-10 : ℝ))
    (hnr : (n : ℝ) ^ (-2 : ℝ) ≤ lengthJ M B j ^ (-ν₁) * (r ^ 2)⁻¹)
    (hA : √(1 + (4 * lengthJ M B j ^ (2 * ν₁)) ^ 2 / 4) ≤ lengthJ M B j ^ (0.005 : ℝ)) :
    ∀ e ∈ meshList r (lengthJ M B j) ν₁ E, M13.IsRowsEntry (lengthJ M B j) E r ν₁ n e.1 e.2.1 e.2.2 ∧
      IsDatumAtLevel (Set.Icc a₀ b₀) M B Cbulk j Λ n e.1 𝒢 (if e.2.1 = 0 then [] else e.2.2) := by
  intro e he
  have hent := isRowsEntry_of_mem_meshList (n := n) hr hJ hν₁ hsmall hnr hA he
  have hnear := abs_sub_le_iff.1 (abs_fst_sub_le_of_mem_meshList (by linarith) he)
  have hE' : e.1 ∈ Set.Icc a₀ b₀ := ⟨by linarith [hE.1], by linarith [hE.2]⟩
  exact ⟨hent, isDatumAtLevel_entry ha₀ hb₀ hC hΛ hn hn₁ hn₂ hnJ h𝒢 hE' hent⟩

/-- **The comparison-time hypothesis of Lemma 18.6**: `s_b` of every positive height of the list is in `taSet`. -/
lemma lastTime_mem_taSet_meshList (r J ν₁ ν₂ E : ℝ) :
    ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
      (lastTime r J ν₂ e.2.1).toNNReal ∈ taSet r J ν₂ (meshList r J ν₁ E) :=
  fun _ he hη _ => mem_taSet he hη

end QD.Rowslattice
