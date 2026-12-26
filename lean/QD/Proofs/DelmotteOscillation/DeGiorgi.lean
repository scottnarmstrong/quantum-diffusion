module

public import QD.Proofs.DelmotteOscillation.FaberKrahn

/-!
# De Giorgi's iteration: the local maximum principle for subharmonic functions

For `w` subharmonic on the ball of radius `2R` with `∑_{Q_{2R}} (w₊)² ≤ ε₀ K² R³`, `ε₀ = c_*²/2⁴⁰`, we get `w ≤ 2K` on the
ball of radius `R`. Levels `k_j = K(1 - 2^{-j})`, radii `ρ_j = R(1 + 2^{-j})`, and
`A_j = ∑_{|z - x|_∞ ≤ ρ_j} ((w - k_j)₊)²`. Caccioppoli (with the cut-off between `ρ_{j+1}` and `ρ_j - 1`), Chebyshev for the
measure of `{w > k_{j+1}}` and Faber–Krahn give `A_{j+1}³ ≤ D 1024^j A_j⁵ / (K⁴ R⁶)` (`dg_step`), as long as `2^{j+2} ≤ R`;
then `A_j ≤ A_0 / 32^j` (`dg_iter`), and `j = log₂ R - 1` steps suffice (`local_max`).
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash QD.Lib.CondHalf

namespace QD.DelmotteOscillation

variable {c : Cond} {cstar : ℝ}

/-- The radii `ρ_j = R + R/2^j`. -/
noncomputable def rad (R : ℕ) (j : ℕ) : ℝ :=
  R + R / 2 ^ j

/-- The levels `k_j = K (1 - 1/2^j)`. -/
noncomputable def lev (K : ℝ) (j : ℕ) : ℝ :=
  K * (1 - 1 / 2 ^ j)

/-- The truncated energies `A_j`. -/
noncomputable def dgA (x : Site) (R : ℕ) (w : Site → ℝ) (K : ℝ) (j : ℕ) : ℝ :=
  ∑ z ∈ (ball x (2 * R)).filter (fun z => (supDist x z : ℝ) ≤ rad R j), max (w z - lev K j) 0 ^ 2

lemma dgA_nonneg (x : Site) (R : ℕ) (w : Site → ℝ) (K : ℝ) (j : ℕ) : 0 ≤ dgA x R w K j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **One step of De Giorgi's iteration.** -/
lemma dg_step (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site) {R : ℕ}
    (w : Site → ℝ) (hsub : ∀ z, supDist x z ≤ 2 * R → w z ≤ op c w z) {K : ℝ} (hK : 0 < K) {j : ℕ}
    (hj : 2 ^ (j + 2) ≤ R) :
    dgA x R w K (j + 1) ^ 3 ≤
      2 ^ 21 * 16 * 13824 / cstar ^ 3 * 1024 ^ j * dgA x R w K j ^ 5 / (K ^ 4 * (R : ℝ) ^ 6) := by
  classical
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  set s : ℝ := 2 ^ j with hs
  have hs0 : 0 < s := by positivity
  have h4s : 4 * s ≤ R := by
    have : ((2 ^ (j + 2) : ℕ) : ℝ) ≤ R := by exact_mod_cast hj
    rw [hs]
    push_cast at this
    linarith [show (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j by ring]
  have hR0 : (0 : ℝ) < R := by linarith
  have hradj : rad R j = R + R / s := rfl
  have hradj1 : rad R (j + 1) = R + R / (2 * s) := by simp only [rad, hs, pow_succ, mul_comm]
  have hrad2R : rad R j ≤ 2 * R := by
    rw [hradj]
    have : R / s ≤ R := div_le_self hR0.le (by rw [hs]; exact one_le_pow₀ (by norm_num))
    linarith
  set gap : ℝ := rad R j - 1 - rad R (j + 1) with hgap
  have ht1 : 1 ≤ (R : ℝ) / (4 * s) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hgap_eq : gap = 2 * (R / (4 * s)) - 1 := by
    rw [hgap, hradj, hradj1]
    field_simp
    ring
  have hgap_ge : (R : ℝ) / (4 * s) ≤ gap := by rw [hgap_eq]; linarith
  have hgap0 : 0 < gap := by linarith
  set Q := ball x (2 * R) with hQ
  set B := Q.filter (fun z => (supDist x z : ℝ) ≤ rad R j) with hB
  have hinB : ∀ z, (supDist x z : ℝ) ≤ rad R j → z ∈ B := by
    intro z hz
    refine Finset.mem_filter.2 ⟨mem_ball_iff.2 ?_, hz⟩
    have : (supDist x z : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set η : Site → ℝ := fun z => cut (rad R j - 1) gap (supDist x z) with hη
  set F : Site → ℝ := fun z => max (w z - lev K (j + 1)) 0 with hF
  set g : Site → ℝ := fun z => η z * F z with hg
  have hηlt : ∀ z, η z ≠ 0 → (supDist x z : ℝ) < rad R j - 1 := fun z h => lt_of_cut_ne_zero hgap0 h
  have hηfs : η.HasFiniteSupport := Q.finite_toSet.subset fun z hz => by
    have := hinB z ((hηlt z hz).le.trans (by linarith))
    exact (Finset.mem_filter.1 this).1
  have hgfs : g.HasFiniteSupport := hηfs.subset fun z hz h => hz (by simp [hg, h])
  have hF0 : ∀ z, 0 ≤ F z := fun z => le_max_right _ _
  -- Caccioppoli
  have hcacc := caccioppoli (c := c) hηfs hF0 fun z hz => by
    have h1 := hηlt z hz
    have h2 : supDist x z ≤ 2 * R := by
      have : (supDist x z : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact max_sub_le_op hc0 hdeg (hsub z h2) _
  have hL : ∀ z i, |η (z + coordVec i) - η z| ≤ 1 / gap := by
    intro z i
    refine (abs_cut_sub_le hgap0 _ _).trans ?_
    rw [div_le_div_iff_of_pos_right hgap0]
    exact abs_supDist_sub_le x z i
  have hBB : ∀ z i, η (z + coordVec i) ≠ η z → z ∈ B ∧ z + coordVec i ∈ B := by
    intro z i hne
    have d1 : (supDist x (z + coordVec i) : ℝ) ≤ supDist x z + 1 := by exact_mod_cast supDist_add_le x z i
    have d2 : (supDist x z : ℝ) ≤ supDist x (z + coordVec i) + 1 := by exact_mod_cast supDist_le_add x z i
    by_cases h : η z = 0
    · have h' : η (z + coordVec i) ≠ 0 := fun h'' => hne (h''.trans h.symm)
      have := hηlt _ h'
      exact ⟨hinB z (by linarith), hinB _ (by linarith)⟩
    · have := hηlt _ h
      exact ⟨hinB z (by linarith), hinB _ (by linarith)⟩
  have hrhs := cacc_rhs_le hc0 hdeg (f := F) hL hBB
  have hFle : ∑ z ∈ B, F z ^ 2 ≤ dgA x R w K j := by
    refine Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (hF0 z) ?_ 2
    have : lev K j ≤ lev K (j + 1) := by
      unfold lev
      have : (1 : ℝ) / 2 ^ (j + 1) ≤ 1 / 2 ^ j :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      nlinarith
    exact max_le_max (by linarith) le_rfl
  set A := dgA x R w K j with hAdef
  have hA0 : 0 ≤ A := dgA_nonneg x R w K j
  -- the gradient bound
  have hgrad : cstar * grad g ≤ 24 * s ^ 2 * A / (R : ℝ) ^ 2 := by
    have hE : cstar * grad g ≤ ∑ᶠ z, ∑ i, c z i * (η (z + coordVec i) * F (z + coordVec i) - η z * F z) ^ 2 := by
      unfold grad
      rw [mul_finsum]
      refine finsum_le_finsum ?_ ?_ fun z => ?_
      · exact fs_cmul (fs_of_bond hgfs _ fun z h0 hj => Finset.sum_eq_zero fun i _ => by simp [h0, hj i]) _
      · exact fs_of_bond hgfs _ fun z h0 hj => Finset.sum_eq_zero fun i _ => by
          have e1 : η z * F z = 0 := h0
          have e2 : η (z + coordVec i) * F (z + coordVec i) = 0 := hj i
          simp [e1, e2]
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc z i) (sq_nonneg _)
    have hLsq : (1 / gap) ^ 2 ≤ 16 * s ^ 2 / (R : ℝ) ^ 2 := by
      have h1 : 1 / gap ≤ 4 * s / R := by
        rw [div_le_div_iff₀ hgap0 hR0]
        have := hgap_ge
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      calc (1 / gap) ^ 2 ≤ (4 * s / R) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 16 * s ^ 2 / (R : ℝ) ^ 2 := by ring
    calc cstar * grad g ≤ 3 / 2 * (1 / gap) ^ 2 * ∑ z ∈ B, F z ^ 2 := hE.trans (hcacc.trans hrhs)
      _ ≤ 3 / 2 * (16 * s ^ 2 / (R : ℝ) ^ 2) * A := by
          gcongr
      _ = 24 * s ^ 2 * A / (R : ℝ) ^ 2 := by ring
  have hG0 : 0 ≤ grad g := finsum_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hG : grad g ≤ 24 * s ^ 2 * A / (cstar * (R : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := hgrad
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the measure of the level set
  set U := B.filter (fun z => lev K (j + 1) < w z) with hU
  have hgU : ∀ z, g z ≠ 0 → z ∈ U := by
    intro z hz
    have hη' : η z ≠ 0 := fun h => hz (by simp [hg, h])
    have hF' : F z ≠ 0 := fun h => hz (by simp [hg, h])
    refine Finset.mem_filter.2 ⟨hinB z ((hηlt z hη').le.trans (by linarith)), ?_⟩
    by_contra h
    exact hF' (max_eq_right (by linarith))
  have hlevd : lev K (j + 1) - lev K j = K / (2 * s) := by
    simp only [lev, hs, pow_succ]
    field_simp
    ring
  have hN : (U.card : ℝ) ≤ 4 * s ^ 2 * A / K ^ 2 := by
    have h1 : (U.card : ℝ) * (K / (2 * s)) ^ 2 ≤ A := by
      have := Finset.card_nsmul_le_sum U (fun z => max (w z - lev K j) 0 ^ 2) ((K / (2 * s)) ^ 2) fun z hz => by
        have hz' := (Finset.mem_filter.1 hz).2
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact le_max_of_le_left (by linarith)
      rw [nsmul_eq_mul] at this
      refine this.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    rw [le_div_iff₀ (by positivity)]
    have e : (U.card : ℝ) * (K / (2 * s)) ^ 2 * (4 * s ^ 2) = U.card * K ^ 2 := by field_simp; ring
    nlinarith [e]
  -- Faber–Krahn
  have hfk := faber_krahn hgfs U hgU
  have hA1 : dgA x R w K (j + 1) ≤ ∑ᶠ z, g z ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_))
      (sum_le_finsum (fs_sq hgfs) (fun z => sq_nonneg _) _)
    have hz' := (Finset.mem_filter.1 hz).2
    have : η z = 1 := by
      refine cut_eq_one hgap0 ?_
      rw [hgap]
      linarith
    simp [hg, hF, this]
  have hA10 : 0 ≤ dgA x R w K (j + 1) := dgA_nonneg x R w K (j + 1)
  have h1024 : (1024 : ℝ) ^ j = s ^ 10 := by
    rw [hs, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hNn : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  calc dgA x R w K (j + 1) ^ 3 ≤ (∑ᶠ z, g z ^ 2) ^ 3 := pow_le_pow_left₀ hA10 hA1 3
    _ ≤ 2 ^ 21 * (U.card : ℝ) ^ 2 * grad g ^ 3 := hfk
    _ ≤ 2 ^ 21 * (4 * s ^ 2 * A / K ^ 2) ^ 2 * (24 * s ^ 2 * A / (cstar * (R : ℝ) ^ 2)) ^ 3 := by gcongr
    _ = 2 ^ 21 * 16 * 13824 / cstar ^ 3 * 1024 ^ j * A ^ 5 / (K ^ 4 * (R : ℝ) ^ 6) := by
        rw [h1024]
        field_simp
        ring

/-- The iteration of `Y_{j+1}³ ≤ D 1024^j Y_j⁵` from a small start. -/
lemma dg_iter (Y : ℕ → ℝ) {D Y₀ : ℝ} (hY : ∀ j, 0 ≤ Y j) (h0 : Y 0 ≤ Y₀) (hD0 : 0 ≤ D)
    (hD : D * Y₀ ^ 2 * 32 ^ 3 ≤ 1) (J : ℕ) (hstep : ∀ j < J, Y (j + 1) ^ 3 ≤ D * 1024 ^ j * Y j ^ 5) :
    ∀ j ≤ J, Y j ≤ Y₀ / 32 ^ j := by
  have hY0 : 0 ≤ Y₀ := (hY 0).trans h0
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    set t : ℝ := 32 ^ j with ht
    have ht0 : 0 < t := by positivity
    have h1 : Y (j + 1) ^ 3 ≤ (Y₀ / 32 ^ (j + 1)) ^ 3 := by
      calc Y (j + 1) ^ 3 ≤ D * 1024 ^ j * Y j ^ 5 := hstep j (by omega)
        _ ≤ D * 1024 ^ j * (Y₀ / t) ^ 5 := by gcongr; exact hY j
        _ = (D * Y₀ ^ 2) * (Y₀ / t) ^ 3 := by
            rw [show (1024 : ℝ) ^ j = t ^ 2 by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num]
            field_simp
        _ ≤ (1 / 32 ^ 3) * (Y₀ / t) ^ 3 := by
            gcongr
            rw [le_div_iff₀ (by norm_num)]
            linarith
        _ = (Y₀ / 32 ^ (j + 1)) ^ 3 := by rw [ht, pow_succ]; field_simp; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

/-- **The local maximum principle.** -/
theorem local_max (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site)
    {R : ℕ} (hR : 1 ≤ R) (w : Site → ℝ) (hsub : ∀ z, supDist x z ≤ 2 * R → w z ≤ op c w z) {K : ℝ} (hK : 0 < K)
    (hA : ∑ z ∈ ball x (2 * R), max (w z) 0 ^ 2 ≤ cstar ^ 2 / 2 ^ 40 * K ^ 2 * (R : ℝ) ^ 3) :
    ∀ z, supDist x z ≤ R → w z ≤ 2 * K := by
  classical
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hcs2 : cstar ≤ 1 / 2 := (hc x 0).trans (cond_le_half hc0 hdeg x 0)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set Y : ℕ → ℝ := fun j => dgA x R w K j / (K ^ 2 * (R : ℝ) ^ 3) with hYdef
  have hKR : 0 < K ^ 2 * (R : ℝ) ^ 3 := by positivity
  set D : ℝ := 2 ^ 21 * 16 * 13824 / cstar ^ 3 with hDdef
  set ε₀ : ℝ := cstar ^ 2 / 2 ^ 40 with hε
  set J : ℕ := Nat.log 2 R - 1 with hJ
  have hlog : 2 ^ Nat.log 2 R ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hlog' : R < 2 ^ (Nat.log 2 R).succ := Nat.lt_pow_succ_log_self (by norm_num) R
  have hY0 : Y 0 ≤ ε₀ := by
    rw [hYdef, div_le_iff₀ hKR]
    refine le_trans ?_ (hA.trans (le_of_eq (by ring)))
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _) |>.trans
      (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    simp [lev]
  have hiter := dg_iter Y (D := D) (Y₀ := ε₀) (fun j => div_nonneg (dgA_nonneg _ _ _ _ _) hKR.le) hY0
    (by positivity) (by
      rw [hDdef, hε]
      field_simp
      nlinarith [pow_pos hcs 3, pow_pos hcs 4]) J (fun j hj => by
      have h2j : 2 ^ (j + 2) ≤ R :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlog
      have := dg_step hcs hc hdeg x w hsub hK h2j
      rw [hYdef]
      dsimp only
      rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
      refine this.trans (le_of_eq ?_)
      rw [hDdef]
      field_simp) J le_rfl
  have hAJ : dgA x R w K J ≤ K ^ 2 := by
    have h1 : dgA x R w K J ≤ ε₀ * K ^ 2 * (R : ℝ) ^ 3 / 32 ^ J := by
      have := hiter
      rw [hYdef] at this
      dsimp only at this
      rw [div_le_div_iff₀ hKR (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hRJ : (R : ℝ) < 2 ^ (J + 2) := by
      have : R < 2 ^ (J + 2) := lt_of_lt_of_le hlog' (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hR3 : (R : ℝ) ^ 3 ≤ 64 * 8 ^ J := by
      have := pow_le_pow_left₀ hR0.le hRJ.le 3
      calc (R : ℝ) ^ 3 ≤ (2 ^ (J + 2)) ^ 3 := this
        _ = 64 * 8 ^ J := by
          rw [← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
          ring
    have h832 : (8 : ℝ) ^ J ≤ 32 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have hε64 : ε₀ * 64 ≤ 1 := by
      rw [hε]
      nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hε0 : 0 ≤ ε₀ := by positivity
    calc ε₀ * K ^ 2 * (R : ℝ) ^ 3 ≤ ε₀ * K ^ 2 * (64 * 32 ^ J) := by gcongr; linarith
      _ = (ε₀ * 64) * (K ^ 2 * 32 ^ J) := by ring
      _ ≤ 1 * (K ^ 2 * 32 ^ J) := by gcongr
      _ = K ^ 2 * 32 ^ J := one_mul _
  intro z hz
  have hzR : (supDist x z : ℝ) ≤ R := by exact_mod_cast hz
  have hmem : z ∈ (ball x (2 * R)).filter (fun z => (supDist x z : ℝ) ≤ rad R J) := by
    refine Finset.mem_filter.2 ⟨mem_ball_iff.2 (by omega), ?_⟩
    unfold rad
    have : (0 : ℝ) ≤ R / 2 ^ J := by positivity
    linarith
  have hsingle : max (w z - lev K J) 0 ^ 2 ≤ dgA x R w K J :=
    Finset.single_le_sum (f := fun z => max (w z - lev K J) 0 ^ 2) (fun _ _ => sq_nonneg _) hmem
  have h1 : max (w z - lev K J) 0 ≤ K :=
    le_of_pow_le_pow_left₀ (by norm_num) hK.le (hsingle.trans hAJ)
  have h2 : lev K J ≤ K := by
    unfold lev
    have : (0 : ℝ) ≤ 1 / 2 ^ J := by positivity
    nlinarith
  linarith [le_max_left (w z - lev K J) 0]

end QD.DelmotteOscillation
