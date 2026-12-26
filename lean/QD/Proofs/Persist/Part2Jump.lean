module

public import QD.Proofs.Persist.Part2Tests
public import QD.Proofs.Persist.Part2Num
public import QD.Proofs.Persist.PieceNorm

/-!
# Persistence, part 2 (block): the jumps and the rate, in both systems

Proposition 8.11 and §8.2. `block_jumps`: the hypothesis on the jumps of
`QD.Persist.Setup.block_part` — none for the continuation (`T = ∅`), (P3) with jumps through `block_jump_sum`, the corrections
`≤ t` of the window being corrections up to the exit after which `k` is still tested (`q_max` decreases). `block_rate`: the rate
`r = (3/8 |k| - 1/4) h²` (continuation, `|k| ≥ 1`) or `0` (jumps) is nonnegative and continuous.
-/

public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The jumps of the block tests**, in both systems. -/
lemma block_jumps {Ω : Type*} {cont : Bool} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn qstar qpol : ℕ}
    {S : Matrix Λ Λ ℝ} {g₀ : Ω → Λ → ℂ} {G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {G Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sEx : Ω → ℝ} {sIn w : ℝ≥0} {k : Fin 3 → ℕ}
    {F : Option (ℕ × ℝ)} {L J Cd η ε : ℝ} {ξ : ℝ → ℝ} {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N)
    (hT0 : cont = true → T = ∅)
    (hP3 : cont = false → ∀ ω, M4.PersistP3 S (g₀ ω) (G₀ ω) L η qpol qstar qmax (T.filter fun t => (t : ℝ) ≤ sEx ω)
      (fun t => Gpre t ω) (fun t => G t ω))
    (hq : cont = false → ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) (hL : 0 < L)
    (hF : cont = false → F = none)
    (hξ : ∀ u : ℝ≥0, sIn ≤ u → u ≤ w → ξ u = famGamma cont L J Cd η qstar F u (multiIndexAbs k) *
      (if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L) ∧ 0 < ξ u) :
    ∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ sEx ω → t ≤ w →
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) → ∀ (adj : Bool) (x y : Λ),
      ∀ u ∈ N, ∀ u' ∈ N, ∀ j : Fin 4, ∑ e ∈ T.filter (fun u => sIn < u ∧ u ≤ w) with e ≤ t,
        |blockTest (M := M) k x y (oriL adj (G e ω), (u.ofLp, Complex.I ^ (j : ℕ) • u'.ofLp)) / (posFactor 1 * ξ e) -
          blockTest (M := M) k x y (oriL adj (Gpre e ω), (u.ofLp, Complex.I ^ (j : ℕ) • u'.ofLp)) /
            (posFactor 1 * ξ e)| ≤ 1 / 8 := by
  intro ω t ht1 ht2 htw hk adj x y u hu u' hu' j
  cases cont
  · refine block_jump_sum (hP3 rfl ω) hL (J := J) (Cd := Cd) (k := k) (t := t) ?_ ?_ adj x y
      (isUnitVec_ofLp (hN.1 _ hu)) (isUnitVec_rot _ (isUnitVec_ofLp (hN.1 _ hu')))
    · intro e he het
      simp only [Finset.mem_filter] at he
      exact ⟨Finset.mem_filter.2 ⟨he.1, (NNReal.coe_le_coe.2 het).trans ht2⟩, (hk rfl).1,
        (hk rfl).2.trans (qmax_antitone (hq rfl) het)⟩
    · intro e he het
      simp only [Finset.mem_filter] at he
      obtain ⟨h1, h2⟩ := hξ e he.2.1.le he.2.2
      rw [hF rfl] at h1
      exact ⟨h1, h2⟩
  · simp [hT0 rfl]

/-- **The rate of the block test** is nonnegative and continuous. -/
lemma block_rate {cont : Bool} {k : Fin 3 → ℕ} {η a w : ℝ} (hpos : 0 < 1 - w + η)
    (hk : cont = true → 1 ≤ multiIndexAbs k) :
    (∀ u ∈ Icc a w, 0 ≤ (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * heightLength (1 - u) η ^ 2 else 0)) ∧
      ContinuousOn (fun u => if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * heightLength (1 - u) η ^ 2 else 0)
        (Icc a w) := by
  cases cont
  · exact ⟨fun _ _ => le_rfl, continuousOn_const⟩
  · have hk' : (1 : ℝ) ≤ multiIndexAbs k := by exact_mod_cast hk rfl
    have h0 : 0 ≤ 3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4 := by linarith
    simp only [ite_true]
    exact ⟨fun u _ => by positivity, continuousOn_const.mul
      (((continuousOn_heightLength hpos).mono Icc_subset_Iic_self).pow 2)⟩

end QD.Persist
