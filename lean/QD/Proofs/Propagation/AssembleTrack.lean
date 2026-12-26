module

public import QD.Proofs.Propagation.AssembleStop
public import QD.Proofs.Propagation.BadEvent
public import QD.Proofs.Propagation.BadPersistStop

/-!
# Proposition 11.1: the tracked estimates up to the common stop, along one path

proof of Proposition 11.1. Along a path whose state stays in the set of the stop up to `σ`, off the event of
Proposition 8.11 the tests hold with `3/4` up to `σ` (`tests_of_persistOK`), hence with the factor one and the base family
alone, so
the path is in the event `B` of Proposition 11.5 (`mem_fcB`); off its event, `FCGood` gives (a), (b). With the path norms and
Step 2's displacement bounds this is `Tracked` up to `σ` (`tracked_upto`). `Tracked` only reads the input on `[s_J, T]`, so it
passes to an input equal there (`tracked_congr`), and it weakens with the threshold of the stop (`Tracked.mono_eps`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

/-- The list of parameters is nonempty and has at most two entries. -/
lemma length_params (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : (∃ z, z ∈ U) ∧ U.length ≤ 2 := by
  rcases hst.params with ⟨-, E, hUE⟩ | ⟨-, ⟨hlen, -⟩, -⟩
  · subst hUE
    exact ⟨⟨_, List.mem_singleton_self _⟩, by simp⟩
  · refine ⟨List.exists_mem_of_length_pos (by omega), by omega⟩

/-- Proposition 11.5 (a), (b) only read the input at `s₁` and `s₂`. -/
lemma fcStep_congr {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {H₁ H₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {sa s₁ s₂ : ℝ≥0} (h1 : H₂ s₁ = H₁ s₁) (h2 : H₂ s₂ = H₁ s₂) (h : FCStep S 𝒬 U η J H₁ sa s₁ s₂) :
    FCStep S 𝒬 U η J H₂ sa s₁ s₂ := by
  unfold FCStep at h ⊢
  simpa only [h1, h2] using h

/-- **`Tracked` only reads the input on `[s_J, T]`.** -/
lemma tracked_congr {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ} {T : ℝ≥0}
    {H₁ H₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H₁) (hJT : sJ ≤ T)
    (e : ∀ t, sJ ≤ t → t ≤ T → H₂ t = H₁ t) :
    Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H₂ := by
  have eJ := e sJ le_rfl hJT
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  refine ⟨fun t a b => ?_, fun k sa sb a b c d s₁ s₂ p q r w => ?_, fun t a b => ?_, fun ε a b c' t p q r => ?_,
    fun t a b => ?_, fun t a b => ?_⟩
  · have ep : pathState sJ t H₂ = pathState sJ t H₁ := by simp only [pathState, e t a b, eJ]
    rw [ep]
    exact h1 t a b
  · exact fcStep_congr (e s₁ (a.trans p) (q.trans w)) (e s₂ ((a.trans p).trans q) w) (h2 k sa sb a b c d s₁ s₂ p q r w)
  · simpa only [e t a b] using h3 t a b
  · simpa only [e t p q] using h4 ε a b c' t p q r
  · simpa only [e t a b, eJ] using h5 t a b
  · rw [e t a b]
    exact h6 t a b

/-- **The path is in the event `B` of Proposition 11.5**: in the set of the stop (at `εStop`) and the tests with the
factor one for the base family, up to `σ`. -/
theorem mem_fcB (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ}
    (hCd : 0 < Cd) {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, 0 < F.2) {ε₂ : ℝ}
    (hε : ε₂ ≤ εStop hy B qStar Cd) {Ω : Type} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    {ω : Ω} (hHc : Continuous fun t => H t ω) (hJσ : sJ ≤ σ ω) (hσF : σ ω ≤ sF)
    (hF : ∀ t, sJ ≤ t → t ≤ σ ω → pathState sJ t (fun u => H u ω) ∈
      stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢)
    (hok : ∀ z ∈ U, PersistOK (walkMatrix c Λ) n J (J ^ ν₀) ε₂ η z sJ sF qStar Cd further fun t => H t ω) :
    ω ∈ fcB c U η n J ν₀ (εStop hy B qStar Cd) (εDist hy B qStar Cd) 𝒢 sJ sF qStar Cd H σ := by
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have h2 : 2 * ε₂ < bulkC B := by
    have := two_mul_εStop_lt_bulkC hy B qStar Cd
    linarith only [this, hε]
  intro t ht1 ht2
  refine ⟨stopSet_mono_eps hR hε (hF t ht1 ht2), fun z hz => ?_⟩
  have h34 := tests_of_persistOK hy hst hM h2 hCd hfur hHc hJσ hσF hF hz (hok z hz) t ht1 ht2
  have hb := basic_of_mem hy hst hM (ht2.trans hσF) (hF t ht1 ht2) hz
  exact continuationTests_nil (continuationTests_mono_theta (by norm_num) (by norm_num)
    (testU_nonneg_of_basicBounds hR hb) h34)

/-- **Tracked up to `σ`** from the set of the stop, Proposition 11.5, Proposition 8.11, the path norms and Step 2.
-/
theorem tracked_upto (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ}
    (hCd : 0 < Cd) {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, 0 < F.2) {ε₂ μ : ℝ}
    (hε : ε₂ ≤ εStop hy B qStar Cd) {δ M₁ : ℝ → ℝ} {Ω : Type} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {σ : Ω → ℝ≥0} {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {ω : Ω} (hHc : Continuous fun t => H t ω)
    (hJσ : sJ ≤ σ ω) (hσF : σ ω ≤ sF)
    (hF : ∀ t, sJ ≤ t → t ≤ σ ω → pathState sJ t (fun u => H u ω) ∈
      stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢)
    (hok : ∀ z ∈ U, PersistOK (walkMatrix c Λ) n J (J ^ ν₀) ε₂ η z sJ sF qStar Cd further fun t => H t ω)
    (hgood : FCGood c U η J 𝒢 sJ sF H σ Y ω)
    (hnorm : ∀ t : ℝ≥0, sJ ≤ t → t ≤ sF →
      matOpNorm (H t ω) ≤ (J ^ ν₀) ^ 2 / 2 ∧ matOpNorm (H t ω - ∑ x, siteProj M x * H t ω * siteProj M x) ≤ (J ^ ν₀) ^ 2 / 2)
    (hA : ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
      (twoRes (resOf (walkMatrix c Λ) (H t ω) t z) (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
      (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) < 1 / 2)
    (hB : ∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
      J ^ (40 : ℝ) ≤ heightLength (1 - t) η → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
        (twoRes (resOf (walkMatrix c Λ) (H t ω) t z) (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ ε) :
    Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ (σ ω) sF
      fun t => H t ω := by
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have h2 : 2 * ε₂ < bulkC B := by
    have := two_mul_εStop_lt_bulkC hy B qStar Cd
    linarith only [this, hε]
  exact ⟨hF, fun k sa sb a b c' d s₁ s₂ p q r w => (hgood k sa sb a b c' d s₁ s₂ p q r w).1, hA, hB,
    fun t ht1 ht2 z hz => tests_of_persistOK hy hst hM h2 hCd hfur hHc hJσ hσF hF hz (hok z hz) t ht1 ht2,
    fun t ht1 ht2 => hnorm t ht1 (ht2.trans hσF)⟩

end QD.Propagation
