module

public import QD.Lib.RowsTestCore.Pair
public import QD.Lib.RowsTestCore.Major
public import QD.Lib.OrbSiteFacts
public import QD.Lib.M9RemovalBlocks

/-!
# Lemma 18.6: the imaginary parts of the trace fields on the event of §18 (proof of Lemma 18.6)

The sums of Lemma 5.7 at `s_b` are `η^{-1}` times imaginary traces at `s_b`. On the event of §18 these are at most
`R + J^{-1/4}`: at `s_J` the crude bounds of Definition 10.2 (i) give `Im G_{xx} ⪯ R`, and the block changes of Proposition 11.1
move the
diagonal blocks by at most `J^{-1/4}` up to `s_b`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Lib.RowsTestCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma coe_timeOf {J : ℝ} (hJ : 1 ≤ J) : (((timeOf J).toNNReal : ℝ≥0) : ℝ) = timeOf J := by
  refine Real.coe_toNNReal _ ?_
  unfold timeOf
  have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  linarith

lemma timeOf_lt_one {J : ℝ} (hJ : 1 ≤ J) : timeOf J < 1 := by
  unfold timeOf
  have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hJ) _
  linarith

/-- **The imaginary trace field on the last interval**: `Im g_s(z) ≤ R + J^{-1/4}` for `s_J ≤ s ≤ 1` on the event of §18. -/
theorem im_upSel_le {p : M9.Params} {κ : M13.RowsConstants} {μ : ℝ} {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {j : ℕ} (hM : 0 < M) [Nonempty Λ] {n : ℕ} {𝒢 : Finpartition Λ}
    {𝓛 : List (ℝ × ℝ × List ℂ)} {Ta : Finset ℝ≥0} {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : ∀ s, (Hs s).IsHermitian) (hRE : M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta Hs) (hJ : 1 ≤ lengthJ M p.B j)
    {e : ℝ × ℝ × List ℂ} (he : e ∈ 𝓛) (hη : 0 < e.2.1) (hU : ∀ z ∈ e.2.2, 0 < z.im) {z : ℂ} (hz : z ∈ e.2.2)
    {s : ℝ≥0} (hsJ : (timeOf (lengthJ M p.B j)).toNNReal ≤ s) (hs1 : s ≤ 1) (x : Λ) :
    (upSel (walkMatrix c Λ) s z (Hs s) x).im ≤ lengthJ M p.B j ^ p.ν₀ + lengthJ M p.B j ^ (-(1 / 4 : ℝ)) := by
  have hsJc := coe_timeOf hJ
  have hsJ1 : (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [hsJc]; exact (timeOf_lt_one hJ).le
  have hF : M7.finalTime n e.2.1 = 1 := by simp [M7.finalTime, hη.ne']
  obtain ⟨-, hinit, hprop, -, -⟩ := hRE e he
  rw [ite_eq_right_iff.2 (fun h => absurd h hη.ne')] at hinit
  obtain ⟨-, -, gU, hgU, hcrude, -⟩ := hinit
  have hsF : s ≤ (M7.finalTime n e.2.1).toNNReal := by rw [hF]; simpa using hs1
  obtain ⟨-, -, hblock, -⟩ := hprop _ (Finset.mem_insert_self _ _) (hsJ.trans hsF)
  have hbr : ∀ t : ℝ≥0, t ≤ 1 → ∀ z' ∈ e.2.2,
      M4.IsStabilityBranch (Hs t) (walkMatrix c Λ) t z' (upSel (walkMatrix c Λ) t z' (Hs t)) :=
    fun t ht z' hz' => Or.inl (upSel_spec hM hc hdeg (hH t) t.coe_nonneg (by exact_mod_cast ht) (hU z' hz'))
  have hb := (hblock _ s le_rfl hsJ hsF (fun z' => upSel (walkMatrix c Λ) _ z' (Hs (timeOf (lengthJ M p.B j)).toNNReal))
    (fun z' => upSel (walkMatrix c Λ) s z' (Hs s)) (hbr _ (by exact_mod_cast hsJ1)) (hbr s hs1) z hz x x).2
  dsimp only at hb
  -- the solution at `s_J` is the one of the initial estimate
  have hgU' : IsUpperSolution (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
      (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) z (gU z) := by
    rw [hsJc]
    exact hgU z hz
  have heq := upSel_eq hM hc hdeg (hH _) (NNReal.coe_nonneg _) hsJ1 hgU'
  rw [heq, hsJc] at hb
  have him := im_siteTrace_le hM _ x ((hcrude z hz).2.1 x).2
  have hs := (upSel_spec hM hc hdeg (hH s) s.coe_nonneg (by exact_mod_cast hs1) (hU z hz)).2.1.2 x
  have h0 := (hgU z hz).2.1.2 x
  rw [← h0] at him
  have hsub := QD.Lib.M9RemovalBlocks.norm_siteTrace_le (shiftedResolvent (Hs s) (walkMatrix c Λ) s z
    (upSel (walkMatrix c Λ) s z (Hs s)) - shiftedResolvent (Hs (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
      (timeOf (lengthJ M p.B j)) z (gU z)) x
  rw [QD.Lib.OrbSiteFacts.siteTrace_sub, ← hs, ← h0, Matrix.cstar_norm_def, ← matOpNorm] at hsub
  have hre : (upSel (walkMatrix c Λ) s z (Hs s) x).im ≤ (gU z x).im + ‖upSel (walkMatrix c Λ) s z (Hs s) x - gU z x‖ := by
    have := Complex.abs_im_le_norm (upSel (walkMatrix c Λ) s z (Hs s) x - gU z x)
    rw [Complex.sub_im] at this
    linarith [le_abs_self ((upSel (walkMatrix c Λ) s z (Hs s) x).im - (gU z x).im)]
  linarith

end QD.Lib.RowsTestCore
