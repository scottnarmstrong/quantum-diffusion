module

public import QD.Statements.M6.M6EntriesClaim
public import QD.Proofs.M6Relative.MatrixPart
public import QD.Proofs.M6Relative.SharedPath
public import QD.Proofs.M6Relative.CentredCond
public import QD.Proofs.M6Relative.CentredSums
public import QD.Proofs.M6Relative.CentredStep5
public import QD.Proofs.M6Relative.GenericCond
public import QD.Proofs.M6Relative.GenericPath

/-!
# Lemma 10.7 for `C°_{τ'}`: the closed set of the stopped path lies in the closed conditions (§10.2, proof of Lemma 10.7)

The stopped path of `shared_path` stays in `F = closure (okSet …)`. At a point of `okSet` the branch and the stopping bounds
hold, so `M6ToStopClaim` and `M6EntriesClaim` give the conditions read by the coefficient bounds of `C°`: `circCond`
(distance,
inverse Jacobian, entries), `locCond` (`‖H‖ ≤ C_H`, `Re X⁺ ≤ C_pos p²`) and `normCond` (`‖J‖ ≤ C`, `‖G‖ ≤ Ch²`, with the
constant `C` of `M6ToStopClaim` fixed after `C_pr`, before `b` and `q`). All are closed, hence hold on `F` (`circ_good`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The closed set of the stopped path lies in the closed conditions of `C°`.** -/
theorem circ_good (hEnt : QD.M6EntriesClaim.Stmt) (hStop : QD.M6ToStopClaim.Stmt) {a b' : ℝ} (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {A : ℝ} (hA : 0 < A) :
    ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ C : ℝ, 0 < C ∧
    ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
    ∃ K : ℝ, 0 < K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
    ∀ (T : ℝ) (len : ℝ → ℝ), T ≤ 1 → (η = 0 → T < 1) → Continuous len → (∀ t, 0 < len t) →
    (∀ t, t ≤ T → len t = heightLength (1 - t) η) →
    (∀ t, 0 ≤ t → t ≤ T → heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n)) →
    closure (okSet (walkMatrix cd Λ) ⟨E, η⟩ T
        (okPred (M := M) (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop E η ⟨E, η⟩ (mscOf ⟨E, η⟩))) ⊆
      circCond (walkMatrix cd Λ) η (mscOf ⟨E, η⟩) T ((M : ℝ) ^ (-0.49 : ℝ)) K len ∩
        locCond (walkMatrix cd Λ) T CH Cpos Cpr q len ∩ normCond T C len := by
  obtain ⟨CprE, hCprE, hE1⟩ := hEnt a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprE CprT, hCprE.trans (le_max_left _ _), fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprE.trans (le_max_left _ _)).trans hCpr
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  refine ⟨C, hC, fun CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  obtain ⟨K, hK, M₀E, hE2⟩ := hE1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  refine ⟨K, hK, max M₀E M₀T, fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη T len hT1 hTη hlenc hlen0 hlenEq
    hheight => ?_⟩
  have hME : M₀E ≤ M := le_trans (le_max_left _ _) hM
  have hMT : M₀T ≤ M := le_trans (le_max_right _ _) hM
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  obtain ⟨-, -, -, hSnorm, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cd) (Λ := Λ) hcd0 hdeg
  set m : ℂ := mscOf ⟨E, η⟩ with hmdef
  let A' : ℝ := max |a| |b'|
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hEa).trans ((neg_le_abs a).trans (le_max_left _ _))
  obtain ⟨-, hm2, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 (m := m) rfl
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hmim
    have : 0 < (4 - A' ^ 2) / 64 := by
      have hA0 : 0 ≤ A' := (abs_nonneg E).trans hEA
      apply div_pos _ (by norm_num)
      nlinarith only [hA2, hA0]
    exact absurd hmim (not_le.2 (Real.sqrt_pos.2 this))
  have hlam : T < ‖walkLambda m (conj m)‖ := by
    have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm0
    have h1 : 1 + η ≤ ‖walkLambda m (conj m)‖ := by
      rw [walkLambda, norm_inv, norm_mul, Complex.norm_conj, le_inv_comm₀ (by linarith only [hη0]) (by positivity),
        ← one_div, le_div_iff₀ (by linarith only [hη0])]
      nlinarith only [hm2]
    rcases hη0.lt_or_eq with h0 | h0
    · linarith only [h1, hT1, h0]
    · linarith only [h1, hTη h0.symm, h0]
  have hL : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  refine closure_okSet_subset (((isClosed_circCond _ hSnorm η m T _ K len hlenc hlam).inter
    (isClosed_locCond _ T CH Cpos Cpr q hL hlenc hlen0)).inter (isClosed_normCond T C hlenc)) ?_
  intro t v g ht0 htT ⟨hbr, hstop⟩
  have ht1 : t ≤ 1 := htT.trans hT1
  have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
  have hH' := isHermitian_input (walkMatrix cd Λ) v
  have hR := QD.Lib.RangeOne.isRangeOne_sum_direction (walkMatrix cd Λ) v
  obtain ⟨-, -, -, hGn, -, -, hU, -, hJn, -⟩ :=
    hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη (hheight t ht0 htT) _ hH' hR g hbr hstop
  obtain ⟨hxy, hfam⟩ := hE2 M hME n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη (hheight t ht0 htT) _ hH' hR g
    hbr hstop _ (Or.inr rfl)
  have hlt := hlenEq t htT
  have hinv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hd := (distOpp_parts hε0 hstop.2.1).2.1
  rw [norm_specGap_conj (z := ⟨E, η⟩) hη0] at hd
  have hall := hfam Finset.univ
  simp only [Finset.mem_univ, ite_true] at hall
  refine ⟨⟨⟨⟨⟨ht0, htT⟩, hinv, hd, ?_, ?_⟩, ⟨⟨ht0, htT⟩, hinv⟩, fun x => ?_, fun x => ?_, fun ℬ => ?_, fun ℬ => ?_⟩,
    mem_locCond_of_stopping ⟨ht0, htT⟩ hlt v g _ hstop⟩, ⟨ht0, htT⟩, ?_, ?_⟩
  · rw [hlt]; exact hall.1
  · rw [hlt]; exact hall.2
  · rw [hlt]; exact (hxy x x).1
  · rw [hlt]; exact (hxy x x).2.1
  · rw [hlt]; exact (hfam ℬ).1
  · rw [hlt]; exact (hfam ℬ).2
  · have h0 : 0 ≤ (1 - t) * matOpNorm (twoRes (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t ⟨E, η⟩ g)
        (shiftedResolvent (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t ⟨E, η⟩ g)ᴴ) :=
      mul_nonneg (by linarith) (norm_nonneg _)
    change matOpNorm _ ≤ C
    linarith
  · change matOpNorm _ ≤ _
    rw [hlt]
    exact hGn

end QD.M6Relative
