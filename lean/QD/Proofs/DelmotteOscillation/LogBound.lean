module

public import QD.Proofs.DelmotteOscillation.DeGiorgi
public import QD.Lib.BoxPoincare

/-!
# The lower bound for positive harmonic functions that are at least `1/2` on half of a ball

For `V > 0` harmonic on the ball of radius `4R - 1` about `x`, with `V ≥ 1/2` on at least half of the ball `P` of radius
`2R`, the function `w = (-log 2V)₊` vanishes on half of `P`, is subharmonic (Jensen), and its bond increments are bounded
by `(∇V)²/(V V')`. The box Poincaré inequality of `QD.Lib.BoxPoincare` and the logarithmic Caccioppoli inequality bound
`∑_P w² ≤ C R³` with `C` depending only on `c_*`; the local maximum principle then bounds `w` on the ball of radius `R`,
that is `V ≥ e^{-2K}/2` there (`lower_bound`).
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.BoxPoincare

namespace QD.DelmotteOscillation

variable {c : Cond} {cstar : ℝ}

lemma card_ball (x : Site) (n : ℕ) : ((ball x n).card : ℝ) = (2 * n + 1) ^ 3 := by
  have h : ∀ i, (x i + n + 1 - (x i - n)).toNat = 2 * n + 1 := fun i => by omega
  simp only [ball, box, Pi.card_Icc, Int.card_Icc, Fin.prod_univ_three, h]
  push_cast
  ring

/-- A function vanishing on half of `P` is controlled by its deviation from any constant. -/
lemma sum_sq_le_of_half (P A : Finset Site) (hA : A ⊆ P) (h2 : P.card ≤ 2 * A.card) (w : Site → ℝ)
    (hw : ∀ z ∈ A, w z = 0) (a : ℝ) : ∑ z ∈ P, w z ^ 2 ≤ 6 * ∑ z ∈ P, (w z - a) ^ 2 := by
  have hAS : ∑ z ∈ A, (w z - a) ^ 2 ≤ ∑ z ∈ P, (w z - a) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have hAa : ∑ z ∈ A, (w z - a) ^ 2 = A.card * a ^ 2 := by
    rw [Finset.sum_congr rfl fun z hz => by rw [hw z hz], Finset.sum_const, nsmul_eq_mul]
    ring
  have hP : ∑ z ∈ P, w z ^ 2 ≤ ∑ z ∈ P, (2 * (w z - a) ^ 2 + 2 * a ^ 2) :=
    Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (w z - 2 * a)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hP
  have h2' : (P.card : ℝ) ≤ 2 * A.card := by exact_mod_cast h2
  nlinarith [sq_nonneg a]

/-- The constant of the local maximum principle in `lower_bound`. -/
noncomputable def KL (cstar : ℝ) : ℝ :=
  3000000 / cstar / (cstar ^ 2 / 2 ^ 40) + 1

/-- **Lower bound.** -/
theorem lower_bound (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site)
    {R : ℕ} (hR : 1 ≤ R) (V : Site → ℝ) (hharm : ∀ y, supDist x y + 1 ≤ 4 * R → op c V y = V y)
    (hpos : ∀ y, supDist x y ≤ 4 * R → 0 < V y)
    (hhalf : (ball x (2 * R)).card ≤ 2 * ((ball x (2 * R)).filter (fun z => 1 / 2 ≤ V z)).card) :
    ∀ z, supDist x z ≤ R → Real.exp (-(2 * KL cstar)) / 2 ≤ V z := by
  classical
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set w : Site → ℝ := fun z => max (-Real.log (2 * V z)) 0 with hw
  set P := ball x (2 * R) with hP
  -- the cut-off of the logarithmic Caccioppoli inequality
  have hg0 : (0 : ℝ) < 2 * R - 1 := by linarith
  set η : Site → ℝ := fun z => cut (4 * R - 1) (2 * R - 1) (supDist x z) with hη
  have hηlt : ∀ z, η z ≠ 0 → (supDist x z : ℝ) < 4 * R - 1 := fun z h => lt_of_cut_ne_zero hg0 h
  have hle4 : ∀ z, (supDist x z : ℝ) < 4 * R → supDist x z ≤ 4 * R := fun z h => by
    have : (supDist x z : ℝ) < ((4 * R : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le
  have hηfs : η.HasFiniteSupport := (ball x (4 * R)).finite_toSet.subset fun z hz =>
    mem_ball_iff.2 (hle4 z (by linarith [hηlt z hz]))
  have hbond : ∀ z i, (η z ≠ 0 ∨ η (z + coordVec i) ≠ 0) →
      supDist x z ≤ 4 * R ∧ supDist x (z + coordVec i) ≤ 4 * R := by
    intro z i h
    have d1 : (supDist x (z + coordVec i) : ℝ) ≤ supDist x z + 1 := by exact_mod_cast supDist_add_le x z i
    have d2 : (supDist x z : ℝ) ≤ supDist x (z + coordVec i) + 1 := by exact_mod_cast supDist_le_add x z i
    rcases h with h | h
    · have := hηlt _ h
      exact ⟨hle4 z (by linarith), hle4 _ (by linarith)⟩
    · have := hηlt _ h
      exact ⟨hle4 z (by linarith), hle4 _ (by linarith)⟩
  have hlc := log_caccioppoli hc0 hηfs (fun z => cut_nonneg _ _ _)
    (fun z i h => ⟨hpos z (hbond z i h).1, hpos _ (hbond z i h).2⟩) fun z h => hharm z (by
      have := hηlt z h
      have : ((supDist x z + 1 : ℕ) : ℝ) ≤ ((4 * R : ℕ) : ℝ) := by
        push_cast
        have h' : (supDist x z : ℝ) + 1 < 4 * R := by linarith
        have : supDist x z + 1 < 4 * R := by exact_mod_cast h'
        exact_mod_cast this.le
      exact_mod_cast this)
  -- the energy of the cut-off
  have hY : ∑ᶠ z, ∑ i, c z i * (η (z + coordVec i) - η z) ^ 2 ≤ 3 / 2 * (1 / (2 * R - 1)) ^ 2 * (8 * R + 1) ^ 3 := by
    have hBB : ∀ z i, η (z + coordVec i) ≠ η z → z ∈ ball x (4 * R) ∧ z + coordVec i ∈ ball x (4 * R) := by
      intro z i hne
      have h : η z ≠ 0 ∨ η (z + coordVec i) ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hne (h'.2.trans h'.1.symm)
      exact ⟨mem_ball_iff.2 (hbond z i h).1, mem_ball_iff.2 (hbond z i h).2⟩
    have := cacc_rhs_le hc0 hdeg (f := fun _ => 1) (L := 1 / (2 * R - 1))
      (fun z i => (abs_cut_sub_le hg0 _ _).trans (by
        rw [div_le_div_iff_of_pos_right hg0]
        exact abs_supDist_sub_le x z i)) hBB
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [card_ball] at this
    convert this using 2
    push_cast
    ring
  -- the bonds of `P`
  set lo : Site := fun i => x i - (2 * R : ℕ) with hlo
  set hi : Site := fun i => x i + (2 * R : ℕ) with hhi
  have hPb : P = box lo hi := rfl
  set F : Site → ℂ := fun z => (w z : ℂ) with hF
  have hbondP : ∀ z ∈ P, ∀ k : Fin 3, z k < hi k → z + coordVec k ∈ P := by
    intro z hz k hk
    rw [hPb, QD.Lib.Box.mem_box_iff] at hz ⊢
    intro i
    have := hz i
    simp only [Pi.add_apply, coordVec_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  have hdist : ∀ z ∈ P, supDist x z ≤ 2 * R := fun z hz => mem_ball_iff.1 hz
  have hPos : ∀ z, supDist x z ≤ 2 * R + 1 → 0 < V z := fun z hz => hpos z (by omega)
  have hη1 : ∀ z ∈ P, η z = 1 := by
    intro z hz
    refine cut_eq_one hg0 ?_
    have : (supDist x z : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hdist z hz
    push_cast at this
    linarith
  have hX : cstar * ∑ k, boxSq F lo hi k ≤ ∑ᶠ z, ∑ i, c z i * (min (η z) (η (z + coordVec i)) ^ 2 *
      ((V (z + coordVec i) - V z) ^ 2 / (V z * V (z + coordVec i)))) := by
    have hnn : ∀ z i, 0 ≤ c z i * (min (η z) (η (z + coordVec i)) ^ 2 *
        ((V (z + coordVec i) - V z) ^ 2 / (V z * V (z + coordVec i)))) := by
      intro z i
      by_cases h : η z = 0 ∧ η (z + coordVec i) = 0
      · simp [h.1, h.2]
      · have h' : η z ≠ 0 ∨ η (z + coordVec i) ≠ 0 := by tauto
        have p1 := hpos z (hbond z i h').1
        have p2 := hpos _ (hbond z i h').2
        exact mul_nonneg (hc0 z i) (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos p1 p2).le))
    have hfs : (fun z => ∑ i, c z i * (min (η z) (η (z + coordVec i)) ^ 2 *
        ((V (z + coordVec i) - V z) ^ 2 / (V z * V (z + coordVec i))))).HasFiniteSupport :=
      fs_of_bond hηfs _ fun z h0 hj => Finset.sum_eq_zero fun i _ => by simp [h0, hj i]
    refine le_trans ?_ (QD.Lib.Nash.sum_le_finsum hfs (fun z => Finset.sum_nonneg fun i _ => hnn z i) P)
    simp only [boxSq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · have hz' := hbondP z hz k hk
      rw [hη1 z hz, hη1 _ hz', min_self, one_pow, one_mul]
      have p1 := hPos z (by have := hdist z hz; omega)
      have p2 := hPos (z + coordVec k) (by have := hdist (z + coordVec k) hz'; omega)
      have hb : bondSq F k z ≤ (V (z + coordVec k) - V z) ^ 2 / (V z * V (z + coordVec k)) := by
        simp only [bondSq, hF, hw]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact sq_sub_negLog_le p1 p2
      exact mul_le_mul (hc z k) hb (bondSq_nonneg F k z) (hc0 z k)
    · rw [mul_zero]
      exact hnn z k
  -- the Poincaré inequality
  have hlohi : lo ≤ hi := fun i => by simp only [hlo, hhi]; omega
  have hside : ∀ i, (boxSide lo hi i : ℝ) ≤ 5 * R := by
    intro i
    simp only [boxSide, hlo, hhi]
    push_cast
    linarith
  have hpoin := box_poincare F lo hi hlohi hside
  set avg := boxAvg F (box lo hi)
  have hreal : ∀ z, ‖F z - avg‖ ^ 2 ≥ (w z - avg.re) ^ 2 := by
    intro z
    have : |w z - avg.re| ≤ ‖F z - avg‖ := by
      have h := Complex.abs_re_le_norm (F z - avg)
      simpa [hF] using h
    rw [ge_iff_le, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hwA : ∀ z ∈ P.filter (fun z => 1 / 2 ≤ V z), w z = 0 := by
    intro z hz
    have h := (Finset.mem_filter.1 hz).2
    refine max_eq_right ?_
    have : 0 ≤ Real.log (2 * V z) := Real.log_nonneg (by linarith)
    linarith
  have hhalf' := sum_sq_le_of_half P _ (Finset.filter_subset _ _) hhalf w hwA avg.re
  -- the bound on `∑_P w²`
  have hsum : ∑ z ∈ P, max (w z) 0 ^ 2 ≤ 3000000 / cstar * (R : ℝ) ^ 3 := by
    have e1 : ∑ z ∈ P, max (w z) 0 ^ 2 = ∑ z ∈ P, w z ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [max_eq_left (le_max_right _ _)]
    have hdev : ∑ z ∈ P, (w z - avg.re) ^ 2 ≤ 3 * (5 * R) ^ 2 * ∑ k, boxSq F lo hi k :=
      (Finset.sum_le_sum fun z _ => hreal z).trans hpoin
    have hboxS : ∑ k, boxSq F lo hi k ≤ 6 * (3 / 2 * (1 / (2 * R - 1)) ^ 2 * (8 * R + 1) ^ 3) / cstar := by
      rw [le_div_iff₀ hcs]
      linarith
    have hgeom : 6 * (3 / 2 * (1 / (2 * (R : ℝ) - 1)) ^ 2 * (8 * R + 1) ^ 3) ≤ 6561 * R := by
      rw [div_pow, one_pow]
      have h1 : (R : ℝ) ^ 2 ≤ (2 * R - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : ((8 : ℝ) * R + 1) ^ 3 ≤ 729 * R ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) (show (8 : ℝ) * R + 1 ≤ 9 * R by linarith) 3
        linarith [show ((9 : ℝ) * R) ^ 3 = 729 * R ^ 3 by ring]
      have hpos2 : (0 : ℝ) < (2 * R - 1) ^ 2 := by positivity
      rw [show 6 * (3 / 2 * (1 / (2 * (R : ℝ) - 1) ^ 2) * (8 * R + 1) ^ 3) = 9 * (8 * R + 1) ^ 3 / (2 * R - 1) ^ 2 by
        field_simp; ring, div_le_iff₀ hpos2]
      nlinarith
    have hbox0 : 0 ≤ ∑ k, boxSq F lo hi k := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact bondSq_nonneg F k z
      · exact le_rfl
    have hboxS' : ∑ k, boxSq F lo hi k ≤ 6561 * R / cstar := hboxS.trans (by gcongr)
    rw [e1]
    calc ∑ z ∈ P, w z ^ 2 ≤ 6 * ∑ z ∈ P, (w z - avg.re) ^ 2 := hhalf'
      _ ≤ 6 * (3 * (5 * R) ^ 2 * (6561 * R / cstar)) := by gcongr; exact hdev.trans (by gcongr)
      _ ≤ 3000000 / cstar * (R : ℝ) ^ 3 := by
        rw [show 6 * (3 * (5 * (R : ℝ)) ^ 2 * (6561 * R / cstar)) = 2952450 / cstar * R ^ 3 by ring]
        gcongr
        norm_num
  -- the local maximum principle
  have hK : 0 < KL cstar := by unfold KL; positivity
  have hKsq : 3000000 / cstar ≤ cstar ^ 2 / 2 ^ 40 * KL cstar ^ 2 := by
    have hε : 0 < cstar ^ 2 / 2 ^ 40 := by positivity
    have h1 : 3000000 / cstar / (cstar ^ 2 / 2 ^ 40) ≤ KL cstar := by unfold KL; linarith
    have h0 : 0 ≤ 3000000 / cstar / (cstar ^ 2 / 2 ^ 40) := by positivity
    have h1' : 1 ≤ KL cstar := by unfold KL; linarith
    have h2 : KL cstar ≤ KL cstar ^ 2 := by nlinarith
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hlm := local_max hcs hc hdeg x hR w (fun z hz => negLog_le_op hc0 hdeg (hharm z (by omega))
    fun y hy => hPos y ((supDist_le_of_mem_unit x z y hy).trans (by omega))) hK
    (hsum.trans (by gcongr))
  intro z hz
  have h1 := hlm z hz
  have p := hpos z (by omega)
  have h2 : -(2 * KL cstar) ≤ Real.log (2 * V z) := by
    have := le_max_left (-Real.log (2 * V z)) 0
    simp only [hw] at h1
    linarith
  have h3 := Real.exp_le_exp.2 h2
  rw [Real.exp_log (by positivity)] at h3
  linarith

end QD.DelmotteOscillation
