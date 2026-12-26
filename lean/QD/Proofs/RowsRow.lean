module

public import QD.Statements.M13.RowsRow
public import QD.Statements.M1.M1Walk
public import QD.Statements.M13.RowsInitial
public import QD.Statements.M7.Columns
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M13.RowsWalkClaim
public import QD.Proofs.RowsRow.Sums
public import QD.Lib.LengthLarge

/-!
# Lemma 18.4 (moments of the row) : the proof

On the event of §18 the column bounds of Proposition 11.7 hold (`QD.M13.ColumnsGood`), and Lemma 18.3 compares the initial
resolvent at the upper parameter with the one at the real reference within `J^{-7}`; `RowsRow/Columns` turns this into the
two column bounds for inputs with `U(ψ) = 1`. The rows of `K_s` are summed with the moments of Lemma 5.5 on the cube, and
`RowsRow/Sums` does the three summations.

The hypotheses `QD.Columns.Stmt` (its conclusion is part of the event), `QD.ExistLevel.Stmt` (the level is given) and
`QD.RowsWalkClaim.Stmt` (replaced by the moments of Lemma 5.5) are not used.
-/

public section

open scoped Matrix ComplexConjugate NNReal ComplexOrder
open Filter

namespace QD.RowsRow

/-- **Lemma 18.4**. -/
theorem proof : QD.M1Walk.Stmt → QD.RowsInitial.Stmt → QD.Columns.Stmt → QD.ExistLevel.Stmt → QD.RowsWalkClaim.Stmt →
    QD.RowsRow.Stmt := by
  intro walk rowsInit _ _ _ cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₀max, γ₂max, hν₀, hγ₂, Cemp₀, qStar₀, m₀, H⟩ := rowsInit cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨ν₀max, γ₂max, hν₀, hγ₂, Cemp₀, qStar₀, m₀,
    fun p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hqS hqm hm a b haa hab hbb κ hκ1 hκ2 hκ3 hκ4 => ?_⟩
  obtain ⟨Ci, μ₁, M₀i, -, hμ₁, Hri⟩ :=
    H p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hqS hqm hm a b haa hab hbb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨Cw, cw, -, -, Cm, hwalk⟩ := walk cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀ 1 le_rfl 1 one_pos
  have hB : 1 ≤ p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith
  have hev : ∀ᶠ J : ℝ in atTop, J ^ (-10 : ℝ) ≤ min (min (a - a₀) (b₀ - b)) 1 ∧ 1 ≤ J :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).eventually_le_const
      (lt_min (lt_min (sub_pos.2 haa) (sub_pos.2 hbb)) one_pos)).and (eventually_ge_atTop 1)
  obtain ⟨M₀e, hM₀e⟩ := eventually_atTop.1 (QD.Lib.LengthLarge.eventually_forall_lengthJ hB hev)
  set D : ℝ := |κ.Cm| with hDdef
  set Ck : ℝ := 2 ^ κ.qStar * ∑ m ∈ Finset.range (κ.qStar + 1), (|Cm 0| + |Cm m|) with hCkdef
  have hD : 0 ≤ D := abs_nonneg _
  have hCk : 0 ≤ Ck := mul_nonneg (pow_nonneg zero_le_two _)
    (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  set C₃ : ℝ := 2 ^ κ.qStar * (D + Ck) * (4 * D) with hC3def
  have hC3 : 0 ≤ C₃ := mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg hD hCk))
    (mul_nonneg (by norm_num) hD)
  set C : ℝ := √D + 4 * D + C₃ + 1 with hCdef
  have hsD : 0 ≤ √D := Real.sqrt_nonneg D
  refine ⟨C, μ₁, max M₀i (max M₀e 1), by linarith, hμ₁,
    fun μ hμ0 hμ M hM c hc hdeg j r hlev ν₁ hν₁ Λ _ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent => ?_⟩
  intro J S sJ n gE hgE GE w e he hη z₁ hz₁ z₂ hz₂ up₁ up₂ s hs1 hs2 h hJh hhn gs hgs G₁ G₂ X K x₀ y ψ₂ ψ₁
    hψ₂ hψ₁ hU₁ hU₂ Y
  have hMi : M₀i ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hJ10, hJ1⟩ : J ^ (-10 : ℝ) ≤ min (min (a - a₀) (b₀ - b)) 1 ∧ 1 ≤ J :=
    hM₀e M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) j
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hcS : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  have hS : ∀ x x', 0 ≤ S x x' := QD.Lib.Walk.walkMatrix_nonneg hcS hdeg
  have hrow : ∀ x, ∑ x', S x x' = 1 := QD.Lib.Walk.walkMatrix_row_sum
  -- the entry of the prescribed family
  obtain ⟨-, hent⟩ := h𝓛 e he
  rcases hent with ⟨hη0, -⟩ | ⟨-, hηJ, hU, -, -⟩
  · exact absurd hη0 hη.ne'
  have hη1 : e.2.1 ≤ 1 := hηJ.trans (hJ10.trans (min_le_right _ _))
  have hre : ∀ z ∈ e.2.2, z.re ∈ Set.Icc a₀ b₀ := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_le.1 (hU z hz).2
    have h3 := hJ10.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h4 := hJ10.trans ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hEa, hEb⟩ := hE
    exact ⟨by linarith, by linarith⟩
  have hsfin : (s : ℝ) ≤ 1 := by
    simpa only [M7.finalTime, ite_eq_right hη.ne'] using hs2
  have hsJF : (sJ : ℝ) ≤ M7.finalTime n e.2.1 := le_trans (by exact_mod_cast hs1) hs2
  have hh1 : 1 ≤ h := le_trans (one_le_pow₀ hJ1) hJh
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  -- the initial comparison
  have hri := ((Hri μ hμ0 hμ M hMi c hc hdeg j r hlev ν₁ hν₁ Λ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent).2 gE hgE).1 e he hη
  set δ : ℝ := J ^ (-7 : ℝ) with hδdef
  have hδJ : δ ≤ J ^ (-(1 / 10 ^ 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hPSD : (matImPart GE).PosSemidef := posSemidef_im_branch (hHs sJ).1 hgE
  have hSgE : ∀ x, 0 ≤ (S *ᵥ fun x' => (gE x').im) x := fun x => (hgE.2.2.1 x).le
  -- the columns of the event
  obtain ⟨-, -, -, -, hcols⟩ := hevent e he
  have hsJF' : sJ ≤ (M7.finalTime n e.2.1).toNNReal := by
    rw [← NNReal.coe_le_coe]
    exact hsJF.trans (Real.le_coe_toNNReal _)
  have hsF' : s ≤ (M7.finalTime n e.2.1).toNNReal := by
    rw [← NNReal.coe_le_coe]
    exact hs2.trans (Real.le_coe_toNNReal _)
  choose g₁ hg₁ using hcols.1 sJ le_rfl hsJF'
  set g₀ : ℂ → Λ → ℂ := fun z => if hz : z ∈ e.2.2 then g₁ z hz else 0 with hg₀def
  have hg₀ : ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sJ) S sJ z (g₀ z) := by
    intro z hz
    simp only [hg₀def, hz, ↓reduceDIte]
    exact hg₁ z hz
  have hcol : ∀ z ∈ e.2.2, ∀ G' ∈ ({shiftedResolvent (Hs s) S s z (gs z), (shiftedResolvent (Hs s) S s z (gs z))ᴴ} :
      Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      ColBound S (g₀ z) (shiftedResolvent (Hs sJ) S sJ z (g₀ z)) G' κ.Cm h κ.qStar := by
    intro z hz G' hG' y' φ hφ
    have key := hcols.2 s hs1 hsF' hJh hhn g₀ gs hg₀ hgs z hz G' hG' y' φ hφ
    exact ⟨key.1, fun q hq => (key.2 q hq).1⟩
  have hcmp : ∀ z ∈ e.2.2,
      (∀ x x' : Λ, matOpNorm (block (shiftedResolvent (Hs sJ) S sJ z (g₀ z) - GE) x x') ≤ δ) ∧
      ∀ x, 1 ≤ M7.columnWeightW S (g₀ z) (shiftedResolvent (Hs sJ) S sJ z (g₀ z)) x ∧
        M7.columnWeightW S gE GE x ≤ 4 * M7.columnWeightW S (g₀ z) (shiftedResolvent (Hs sJ) S sJ z (g₀ z)) x := by
    intro z hz
    have hcl : ∀ x x' : Λ, matOpNorm (block (shiftedResolvent (Hs sJ) S sJ z (g₀ z) - GE) x x') ≤ δ :=
      fun x x' => (hri z hz sJ le_rfl hsJF (g₀ z) (hg₀ z hz) x x').2 rfl
    have hsol : SolvesShifted (Hs sJ) S sJ z (g₀ z) := by
      rcases hg₀ z hz with h1 | ⟨h1, h2⟩
      · exact h1.2.1
      · have e1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl h1.symm
        simpa only [e1] using h2.2.1
    refine ⟨hcl, fun x => weight_compare hS hrow hSgE (fun x' => ?_) hcl hδ1 x⟩
    rw [hsol.2 x', hgE.2.1.2 x']
    exact abs_im_siteTrace_sub_le hM1 hcl x'
  -- the two orientations
  have hG₁ : G₁ ∈ ({shiftedResolvent (Hs s) S s z₁ (gs z₁), (shiftedResolvent (Hs s) S s z₁ (gs z₁))ᴴ} :
      Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    cases up₁
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hG₂ : G₂ᴴ ∈ ({shiftedResolvent (Hs s) S s z₂ (gs z₂), (shiftedResolvent (Hs s) S s z₂ (gs z₂))ᴴ} :
      Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    cases up₂
    · exact Or.inl (Matrix.conjTranspose_conjTranspose _)
    · exact Or.inr rfl
  have hcol₁ := hcol z₁ hz₁ G₁ hG₁
  have hcol₂ := hcol z₂ hz₂ G₂ᴴ hG₂
  obtain ⟨hcl₁, hW₁⟩ := hcmp z₁ hz₁
  obtain ⟨hcl₂, hW₂⟩ := hcmp z₂ hz₂
  obtain ⟨hsq₁, hwt₁⟩ := input_bounds hcol₁ le_rfl hh0 hW₁ hPSD hcl₁ hJ0 hδJ y ψ₁ hψ₁ hU₁
  obtain ⟨hsq₂, hwt₂⟩ := input_bounds hcol₂ le_rfl hh0 hW₂ hPSD hcl₂ hJ0 hδJ x₀ ψ₂ hψ₂ hU₂
  have hY : ∀ x, ‖Y x‖ ≤ √(mass G₂ᴴ ψ₂ x) * √(mass G₁ ψ₁ x) := norm_rowVector_le G₂ G₁ ψ₂ ψ₁
  have hw1 : ∀ x, 1 ≤ w x := one_le_columnWeightW hS hSgE
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
  refine ⟨?_, fun q hq => ?_⟩
  · refine (sqrt_sum_norm_sq_le (mass_nonneg _ _) (mass_nonneg _ _) hY hD hsq₁ hsq₂).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hqQ : q ≤ κ.qStar := by omega
  have hP : ∀ x x' : Λ, 0 ≤ 1 + (supDist x.1 x'.1 : ℝ) / h := fun x x' =>
    add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hh0)
  have hYw : ∑ x, w x * (1 + (supDist x.1 x₀.1 : ℝ) / h) ^ q * ‖Y x‖ ≤ 4 * D * h ^ 2 := by
    refine sum_weighted_norm_le (mass_nonneg _ _) (mass_nonneg _ _) hY hw0 _ (fun x => pow_nonneg (hP _ _) _)
      (mul_nonneg (mul_nonneg (by norm_num) hD) (sq_nonneg _)) ?_ ?_
    · simpa only [← pow_mul, mul_comm q 2] using hwt₂ (2 * q) hq
    · simpa only [pow_zero, mul_one] using hwt₁ 0 (Nat.zero_le _)
  refine ⟨hYw.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), ?_⟩
  -- the rows of `X_s` and `K_s`
  have hXrow : ∀ y' : Λ, ∑ x, (1 + (supDist x.1 y'.1 : ℝ) / h) ^ q * ‖X y' x‖ ≤
      D * h ^ 2 * M7.columnWeightU GE y' := by
    intro y'
    refine sum_twoRes_row_le hM1 G₂ G₁ y' _ (fun x => pow_nonneg (hP _ _) _) (fun o => ?_) (fun o => ?_)
    · exact basis_column_le hcol₂ le_rfl hh0 (fun x => (hW₂ x).1) hcl₂ hδ1 y' o q hqQ
    · exact basis_column_le hcol₁ le_rfl hh0 (fun x => (hW₁ x).1) hcl₁ hδ1 y' o q hqQ
  have hKrow : ∀ y' : Λ, ∑ x, (1 + (supDist x.1 y'.1 : ℝ) / h) ^ q * ‖K y' x‖ ≤ Ck * h ^ 2 := by
    obtain ⟨o, hcube⟩ := hΛ
    have hn : (1 : ℤ) ≤ (n : ℤ) := by
      have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos (hh1.trans hhn)
      exact_mod_cast h0
    set lo : Fin 3 → ℤ := fun i => o i + 1
    set hi : Fin 3 → ℤ := fun i => o i + (n : ℤ)
    have hlohi : lo ≤ hi := fun i => by
      change o i + 1 ≤ o i + (n : ℤ)
      omega
    have hsides : ∀ i, boxSide lo hi i = (n : ℤ) := fun i => by
      change o i + (n : ℤ) - (o i + 1) + 1 = n
      omega
    have hbox := (hwalk Λ lo hi n hlohi hcube (fun i => (hsides i).le)
      (fun i => by rw [hsides i, one_mul, Int.cast_natCast]) c hc hdeg).2.2.2.2
    have h01 : 0 < (1 - (s : ℝ)) + e.2.1 := add_pos_of_nonneg_of_pos (sub_nonneg.2 hsfin) hη
    obtain ⟨-, -, -, hmom⟩ := hbox z₂.re z₁.re e.2.1 (hre z₂ hz₂) (hre z₁ hz₁) hη.le hη1 up₂ up₁ s s.2 hsfin h01
      (by rw [one_mul]; exact hhn)
    have hsign : ∀ (up : Bool) (z : ℂ), z.im = e.2.1 →
        (if 0 < e.2.1 then scStieltjes ⟨z.re, if up then e.2.1 else -e.2.1⟩
          else if up then mscBoundary z.re else conj (mscBoundary z.re)) = M13.signedMsc up z := by
      intro up z hz
      have hz0 : 0 < z.im := hz.symm ▸ hη
      rw [ite_eq_left hη]
      unfold M13.signedMsc M13.mscUp M13.mscLow
      rw [ite_eq_left hz0, ite_eq_left hz0, ← hz]
      cases up
      · exact rfl
      · exact rfl
    rw [hsign up₂ z₂ (hU z₂ hz₂).1, hsign up₁ z₁ (hU z₁ hz₁).1] at hmom
    exact fun y' => sum_walk_row_le hh0 Cm (fun m hm0 x => (hmom m hm0).1 x) hqQ y'
  refine (sum_row_matrix_le hS hrow (QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero) hh1 hD hCk Y
    (fun y' x => ‖X y' x‖ + ‖K y' x‖) (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (M7.columnWeightU GE) w (fun x => zero_le_one.trans (one_le_columnWeightU GE x))
    (one_add_mulVec_columnWeightU_le hSgE) x₀ q (fun y' => ?_) hYw).trans ?_
  · simp only [mul_add, Finset.sum_add_distrib]
    exact (add_le_add (hXrow y') (hKrow y')).trans_eq (by ring)
  · have h2 : (2 : ℝ) ^ q ≤ 2 ^ κ.qStar := pow_le_pow_right₀ one_le_two hqQ
    have h3 : 2 ^ q * h ^ 2 * (D + Ck) * (4 * D * h ^ 2) = 2 ^ q * (D + Ck) * (4 * D) * h ^ 4 := by ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh0 _)
    have h4 : 2 ^ q * (D + Ck) * (4 * D) ≤ C₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (add_nonneg hD hCk)) (mul_nonneg (by norm_num) hD)
    linarith

end QD.RowsRow
