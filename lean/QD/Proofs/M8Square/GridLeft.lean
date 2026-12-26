module

public import QD.Proofs.M8Square.GridRho

/-!
# Lemma 13.10, item (1''): through the end of a stretch

On `E_{i+1}` off the null set `N i` of stretch `i`: the free path stays in `stretchF` up to the clause stop
(`freePath_mem_stretchF_stop`), so the stop `ρ_i` of `stretch_pack` is the clause stop, which is `a_{i+1}` there
(`gridRho_eq_end`, the `ρE` of `GridIdent`); and the free path of stretch `i` at `a_{i+1}` is the left value
`comparisonPathLeft a_{i+1}` (no correction strictly inside a stretch: `freePath_eq_left`, `gridA_hcons`), so the stopped
value at the end of stretch `i` is the left value (`gridVal_end_eq_left`, the `left` of `GridIdent`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **On a stretch without inner corrections, the free path is the left value** on `(s_a, s_b]`. -/
lemma freePath_eq_left {Ω : Type} (S : Matrix Λ Λ ℝ) {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin)
    (What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {sa sb : ℝ}
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {t : ℝ≥0} (ht : sa < t) (htb : (t : ℝ) ≤ sb)
    (ω : Ω) : freePath S ℓ ℓin What Ytilde sa t ω = M8.comparisonPathLeft ℓ ℓin (hatPath S What ω) (Ytilde ω) t := by
  rw [comparisonPathLeft_stretch hL hcons ht htb, hatPath_coe]
  rfl

variable {d : Det} {Kc : DriftConsts}

/-- No correction time lies strictly inside a stretch of the grid. -/
lemma gridA_hcons (hn : NumHyp d Kc) (i : ℕ) :
    ∀ s', M8.IsCorrectionTime d.ℓ d.ℓin s' → ¬ ((gridA d i : ℝ) < s' ∧ s' < gridA d (i + 1)) := by
  intro s' hs'
  rw [gridA_coe hn, gridA_coe hn]
  exact not_mem_between (corr_mem_gridSet hn.one_le_ℓin hs')

/-- After `gridK d` the grid is constant. -/
lemma gridA_succ_of_le (hn : NumHyp d Kc) {i : ℕ} (hi : gridK d ≤ i) : gridA d (i + 1) = gridA d i := by
  unfold gridA
  rw [grid_gridSet_K hn.one_le_ℓin hn.hs₀F.le hi, grid_gridSet_K hn.one_le_ℓin hn.hs₀F.le (by omega)]

variable (X : Setting d)

/-- **On `E'_i` off `N i` the stop of stretch `i` is its clause stop.** -/
lemma gridRho_eq_stop (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {N : ℕ → Set X.Ω} {W' : Fam X}
    (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) {ρ : ℕ → X.Ω → ℝ≥0} {i : ℕ}
    (hi : i < gridK d) (hρ : PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i)
      (gridA d (i + 1)) (gridStop X W' i) (ρ i))
    {ω : X.Ω} (hA : ω ∈ gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (hN : ω ∉ N i) :
    ρ i ω = gridStop X W' i ω := by
  have hL := hn.one_le_ℓin
  have hCq : 0 ≤ d.Cpr * (d.qin : ℝ) * d.ℓin := by
    have := hD.hCpr
    positivity
  have h1 := gridA_Icc hn i
  have h2 := gridA_Icc hn (i + 1)
  have hb1 := (gridA_lt_one hn (i + 1)).le
  have hFc := isClosed_stretchF (Λ := d.Λ) (M := d.M) hD.hc0 hD.hcond hD.hdeg hn.hM (by linarith [hn.hR]) hn.hη
    hn.hE4 hn.hδ hn.hlam ⟨by linarith [hn.hs₀], by linarith [hn.hs₀F, hn.hsF1]⟩ (M8.sideLength d.ℓ) (μ := d.μ)
    (E := d.E) (c := d.c) hb1 (sa := gridA d i)
  have hfree := freePath_mem_stretchF_stop hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM hL hCq
    (Nat.cast_nonneg _) hn.hη hn.hη1 hn.hre hn.hA' (by linarith [hD.hμ16]) hn.hRb hn.hRi hn.hlog hn.hθ hb1
    (fun j hj u hu1 hu2 => hn.hhn j hj u (h1.1.trans hu1) (hu2.trans h2.2))
    (fun j hj u hu1 hu2 => hn.hhL j hj u (h1.1.trans hu1) (hu2.trans h2.2)) hFc ((hF i).off ω hN)
    (fun k => (hF i).cont ω k) (X.hYH ω) (gridE_subset_init X W' (gridA d) i hA.1)
    (start_mem_gridF X hstab hD hn hF hi ω hA hN) (𝒬 := d.𝒬) (qpol := d.qpol) (qstar := d.qStar)
  exact hρ.2.2.1 ω hA hN hfree

/-- **Through the end of stretch `i` the stop is its end** (`ρE`). -/
lemma gridRho_eq_end (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {N : ℕ → Set X.Ω} {W' : Fam X}
    (hF : ∀ i, FamFacts X (N i) (W' i) (gridA d i) (gridA d (i + 1))) {ρ : ℕ → X.Ω → ℝ≥0}
    (hρ : ∀ i, (i < gridK d → PackOut X Kc (N i) (gridE X W' (gridA d) i ∩ gridC X W' (gridA d) i) (gridA d i)
      (gridA d (i + 1)) (gridStop X W' i) (ρ i)) ∧ (gridK d ≤ i → ρ i = fun _ => gridA d i))
    (i : ℕ) {ω : X.Ω} (hω : ω ∈ gridE X W' (gridA d) (i + 1)) (hN : ω ∉ N i) : ρ i ω = gridA d (i + 1) := by
  by_cases hi : i < gridK d
  · rw [gridRho_eq_stop X hstab hD hn hF hi ((hρ i).1 hi) hω.1 hN]
    exact hω.2.1
  · rw [(hρ i).2 (not_lt.1 hi), gridA_succ_of_le hn (not_lt.1 hi)]

/-- **The value at the end of a stretch is the left value** (`left`): the stopped value of stretch `i` at `a_{i+1}`, when
the stop is `a_{i+1}`. -/
lemma gridVal_end_eq_left (hn : NumHyp d Kc) {i : ℕ} (hi : i < gridK d) (j : ℕ) {ρ : X.Ω → ℝ≥0} {ω : X.Ω}
    (hρ : ρ ω = gridA d (i + 1)) :
    d.val Kc.Cf j (max (gridA d i) (min (gridA d (i + 1)) (ρ ω)))
      (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (gridA d i) (max (gridA d i) (min (gridA d (i + 1)) (ρ ω))) ω) =
    d.val Kc.Cf j (gridA d (i + 1))
      (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (gridA d (i + 1))) := by
  have hlt := gridA_lt_succ hn hi
  rw [hρ, min_self, max_eq_right hlt.le, freePath_eq_left d.S hn.one_le_ℓin X.What X.Ytilde (gridA_hcons hn i)
    (NNReal.coe_lt_coe.2 hlt) le_rfl ω]
  rfl

end QD.M8Square
