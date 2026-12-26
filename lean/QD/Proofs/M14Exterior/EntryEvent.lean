module

public import QD.Proofs.M14Exterior.NormStep
public import QD.Proofs.M14Exterior.Law
public import QD.Proofs.M14Exterior.Numerics

/-!
# Lemma 19.6, Step 4 with the parameters

For the cut law at time `s ≥ 1/2` (`s₀ = 1/(2√M)` within a site), the threshold
`τ = J^{-ν_e}`, the entry bound `L = J^{3ν_e}/(M|Sh|)²` and the count `q = M - ⌊M/8⌋` of Step 3 on single sites, the event
`EntryBad` has probability at most `J^{-D}` (`entry_event`): "Here this gives at most `(C_l J^{-2ν_e})^{M/2}` for each choice
of column. Summing over the nets and the polynomial lists proves the norm bound."
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.RegionPaths

/-- **Step 4 with the parameters.** -/
theorem entry_event (hGB : QD.GaussBallClaim.Stmt) {Λ' : Finset Site} {M : ℕ} (c : Cond) (hc0 : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs : 1 / 2 ≤ s) (Bs : Finset Λ') (Sh : Finset Site)
    (hSh : ∀ x ∈ Sh, x ∈ Λ') (hne : Sh.Nonempty) {K : ℕ} (hShc : Sh.card ≤ K) {z : ℂ} (hz : 0 < z.im) (hM : 16 ≤ M)
    {νe x D : ℝ} (h1 : 4 * Real.exp 1 * (K : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ Real.exp (νe * x))
    (h2 : 2 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ Real.exp x) (h3 : (D + 1) * x ≤ νe * x * M / 2) :
    gaussMatLaw (decoupleSd (orbitalsOf M Bs) fun p q : Λ' × Fin M => √(s * walkMatrix c Λ' p.1 q.1 / M))
      (EntryBad ((Finset.univ : Finset (Sh × Fin M)).map (orbEmb Sh hSh)) siteOrb z (Real.exp (-(νe * x)))
        (Real.exp (3 * νe * x) / ((Sh.card * M : ℕ) : ℝ) ^ 2) (M - M / 8)) ≤
      ENNReal.ofReal (Real.exp (-(D * x))) := by
  classical
  have hP : 1 ≤ Sh.card * M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hne.card_pos.ne' (by omega))
  have hPr : (0 : ℝ) < ((Sh.card * M : ℕ) : ℝ) := by exact_mod_cast hP
  have hsd : ∀ a ∈ (Finset.univ : Finset (Sh × Fin M)).map (orbEmb Sh hSh), ∀ r ∈ siteOrb a,
      √(1 / (4 * M)) ≤ decoupleSd (orbitalsOf M Bs) (fun p q : Λ' × Fin M => √(s * walkMatrix c Λ' p.1 q.1 / M)) r a := by
    intro a _ r hr
    have hra : r.1 = a.1 := by
      rw [siteOrb, mem_orbitalsOf] at hr
      exact Finset.mem_singleton.1 hr
    refine sd_site_ge c hc0 hdeg hs (orbitalsOf M Bs) hra ?_
    rw [mem_orbitalsOf, mem_orbitalsOf, hra]
  refine (measure_entry_bad_le hGB _ _ siteOrb (by positivity) hsd (q := M - M / 8) (by omega) hz (Real.exp_pos _)
    (div_pos (Real.exp_pos _) (by positivity))).trans ?_
  have hcard : ((Finset.univ : Finset (Sh × Fin M)).map (orbEmb Sh hSh)).card = Sh.card * M := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  rw [hcard, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hPK : ((Sh.card * M : ℕ) : ℝ) ≤ K * M := by
    push_cast
    gcongr
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  refine entry_le hP (by omega) (by omega) (by omega) rfl ?_ rfl ?_ ?_ h3
  · rw [Real.sq_sqrt (by positivity)]
  · calc 4 * Real.exp 1 * ((Sh.card * M : ℕ) : ℝ) ^ 2 * M ≤ 4 * Real.exp 1 * ((K : ℝ) * M) ^ 2 * M := by gcongr
      _ = 4 * Real.exp 1 * (K : ℝ) ^ 2 * (M : ℝ) ^ 3 := by ring
      _ ≤ _ := h1
  · calc 2 * ((Sh.card * M : ℕ) : ℝ) ^ 2 ≤ 2 * ((K : ℝ) * M) ^ 2 := by gcongr
      _ = 2 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 := by ring
      _ ≤ _ := h2

end QD.M14Exterior
