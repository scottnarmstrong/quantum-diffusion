module

public import QD.Proofs.M9Change.Blocks
public import QD.Proofs.M9Change.Displacement
public import QD.Proofs.M9Change.Large
public import QD.Proofs.M9Change.Scalar
public import QD.Lib.SiteFacts

/-!
# Lemma 14.19: the displacement errors change by `o(1)`

With `Y = (X - K) - (X₀ - K₀)` for the two-resolvent matrices `X = 𝒳(G, G^*)`,
`X₀ = 𝒳(G₀, G₀^*)` and their references: `‖Y‖ ≤ DJ^{-5}`, the weight `(x_k - y_k)^{200}` costs `J^{200+50γ₄}` on the
cutoff `J^{1+γ₄/4}`, and beyond it `Y` is controlled by the tails of `G`, `G₀` and by (14.32).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The far sums of `𝒳(G, G^*)` are at most the square of the far sums of the blocks of `G`. -/
lemma sum_norm_twoRes_le_sq (hM : 1 ≤ M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {t : ℝ} {ι : Type*} (s : Finset ι)
    (u v : ι → Λ) (h : ∑ i ∈ s, ‖block G (u i) (v i)‖ ≤ t) : ∑ i ∈ s, ‖twoRes G Gᴴ (u i) (v i)‖ ≤ t ^ 2 := by
  refine (Finset.sum_le_sum fun i _ => norm_twoRes_conjTranspose_le hM G (u i) (v i)).trans
    ((Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _).trans ?_)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) h 2

/-- **The change of the reference** is at most `2ρ c^{-5} J^{-5}` (proof of Lemma 14.19, "at most
`CJ^{-6}`"). -/
lemma norm_refK_change_le {A J ρ : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) (hJ : 1 ≤ J) (hρ : 0 ≤ ρ) {z w : ℂ}
    (hz : |z.re| ≤ A) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1) (hw : |w.re| ≤ A) (hw0 : 0 ≤ w.im) (hw1 : w.im ≤ 1)
    (hzw : ‖z - w‖ ≤ 2 * ρ * J ^ (-10 : ℝ)) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    ‖refK (walkMatrix c Λ) (timeOf J) z - refK (walkMatrix c Λ) (timeOf J) w‖ ≤
      2 * ρ / mscFloor A ^ 5 * J ^ (-5 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hτ : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτs : 1 - timeOf J = J ^ (-2 : ℝ) := by
    unfold timeOf
    ring
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J < 1 := by linarith
  have hcpos := pow_pos (mscFloor_pos hA0 hA) 5
  refine (norm_refK_sub hA0 hA hz hz0 hz1 hw hw0 hw1 hc hdeg hs0 hs1).trans ?_
  have e1 : (1 - timeOf J)⁻¹ ^ 2 = J ^ (4 : ℝ) := by
    rw [hτs, Real.rpow_neg hJ0.le, inv_inv, ← Real.rpow_mul_natCast hJ0.le]
    norm_num
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hzw hcpos.le)
    (Real.rpow_nonneg hJ0.le (4 : ℝ))).trans ?_
  have e2 : J ^ (4 : ℝ) * (2 * ρ * J ^ (-10 : ℝ) / mscFloor A ^ 5) = 2 * ρ / mscFloor A ^ 5 * J ^ (-6 : ℝ) := by
    have e3 : J ^ (-6 : ℝ) = J ^ (4 : ℝ) * J ^ (-10 : ℝ) := by
      rw [← Real.rpow_add hJ0]
      norm_num
    rw [e3]
    ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num))
    (div_nonneg (mul_nonneg two_pos.le hρ) hcpos.le)

/-- The absolute sum of `Y` beyond the cutoff, after the factor `n^{200}`. -/
lemma far_sum_le {C : Consts} {J t : ℝ} (hL : Large C J) {n : ℕ} (hn : (n : ℝ) ≤ J ^ (C.B ^ 3))
    (hCw : 0 ≤ C.Cw) (ht0 : 0 ≤ t) (ht : (n : ℝ) ^ 100 * t ≤ 1) :
    (n : ℝ) ^ 200 * (2 * t ^ 2 + 2 * ((n : ℝ) ^ 3 * (C.Cw * Real.exp (-C.cw * J ^ (C.γ₄ / 4))))) ≤ 3 := by
  set e : ℝ := C.Cw * Real.exp (-C.cw * J ^ (C.γ₄ / 4)) with he
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hL.h16
  have he0 : 0 ≤ e := mul_nonneg hCw (Real.exp_pos _).le
  have h2 : ((n : ℝ) ^ 100 * t) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg (pow_nonneg n.cast_nonneg _) ht0) ht
  have h3 : (n : ℝ) ^ 203 ≤ J ^ (203 * C.B ^ 3) := by
    refine (pow_le_pow_left₀ n.cast_nonneg hn 203).trans_eq ?_
    rw [← Real.rpow_mul_natCast hJ0.le, mul_comm]
    norm_num
  have h4 : 2 * ((n : ℝ) ^ 203 * e) ≤ 1 := by
    refine le_trans ?_ hL.far
    have := mul_le_mul_of_nonneg_right h3 he0
    have e1 : 2 * C.Cw * J ^ (203 * C.B ^ 3) * Real.exp (-C.cw * J ^ (C.γ₄ / 4)) = 2 * (J ^ (203 * C.B ^ 3) * e) := by
      rw [he]
      ring
    rw [e1]
    linarith
  have e5 : (n : ℝ) ^ 200 * (2 * t ^ 2 + 2 * ((n : ℝ) ^ 3 * e)) =
      2 * ((n : ℝ) ^ 100 * t) ^ 2 + 2 * ((n : ℝ) ^ 203 * e) := by
    ring
  rw [e5]
  linarith

/-- The arithmetic of the weighted norm of `Y`. -/
lemma weighted_le {C : Consts} {J τ η W : ℝ} (hL : Large C J) (hτ : τ = J ^ (-2 : ℝ)) (hη0 : 0 ≤ η) (hη : η ≤ τ)
    (hW0 : 0 ≤ W) (hW : W ≤ J ^ (200 + 50 * C.γ₄) * (C.Cψ * (C.D * J ^ (-5 : ℝ))) + 3) :
    (τ + η) ^ 101 * W ≤ C.δ / 2 := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hL.h16
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact Real.rpow_pos_of_pos hJ0 _
  have hweight : (τ + η) ^ 101 ≤ 2 ^ 101 * J ^ (-202 : ℝ) := by
    have e6 : J ^ (-202 : ℝ) = τ ^ 101 := by
      rw [hτ, ← Real.rpow_mul_natCast hJ0.le]
      congr 1
      norm_num
    rw [e6, ← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg hτ0.le hη0) (by linarith) _
  refine (mul_le_mul hweight hW hW0 (mul_nonneg (by positivity) (Real.rpow_nonneg hJ0.le _))).trans ?_
  refine le_trans (le_of_eq ?_) hL.disp
  have e7 : J ^ (-7 + 50 * C.γ₄) = J ^ (-202 : ℝ) * J ^ (200 + 50 * C.γ₄) * J ^ (-5 : ℝ) := by
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    congr 1
    ring
  rw [e7]
  ring

/-- **The displacement errors change by at most `δ`** (proof of Lemma 14.19). -/
lemma disp_persist {C : Consts} {J : ℝ} (hL : Large C J) {n n' : ℕ} (hcube : IsCubeOfSide Λ n') (hn' : n' ≤ n)
    (hn : (n : ℝ) ≤ J ^ (C.B ^ 3)) (hn1 : 1 ≤ (n : ℝ)) (hM : 1 ≤ M) {N' r₁ r₂ : ℝ} (hN' : 100 ≤ N')
    (hCw : 0 ≤ C.Cw) (hCψ : 0 ≤ C.Cψ) (hρ : 0 ≤ C.ρ) (h12 : r₁ ≤ r₂)
    (h2a : r₂ ≤ J ^ (1 + C.γ₄ / 4)) {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (htrow : ∀ x : Λ, ∑ y with r₂ < (supDist x.1 y.1 : ℝ), ‖block G x y‖ ≤ (n : ℝ) ^ (-N'))
    (htcol : ∀ y : Λ, ∑ x with r₂ < (supDist x.1 y.1 : ℝ), ‖block G x y‖ ≤ (n : ℝ) ^ (-N'))
    (h0row : ∀ x : Λ, ∑ y with r₁ < (supDist x.1 y.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-N'))
    (h0col : ∀ y : Λ, ∑ x with r₁ < (supDist x.1 y.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-N'))
    {K K₀ : Matrix Λ Λ ℂ}
    (hKfar : ∀ x y : Λ, J ^ (1 + C.γ₄ / 4) < (supDist x.1 y.1 : ℝ) →
      ‖K x y‖ ≤ C.Cw * Real.exp (-C.cw * J ^ (C.γ₄ / 4)) ∧ ‖K₀ x y‖ ≤ C.Cw * Real.exp (-C.cw * J ^ (C.γ₄ / 4)))
    (hYn : ‖(twoRes G Gᴴ - K) - (twoRes G₀ G₀ᴴ - K₀)‖ ≤ C.D * J ^ (-5 : ℝ)) (k : Fin 3) {χ : ℝ → ℝ}
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1) (hχone : ∀ t, |t| ≤ 1 → χ t = 1)
    (hψ : ∀ Y : Matrix Λ Λ ℂ,
      ‖entryMultiplier (fun t => t ^ 200 * χ t) (J ^ (1 + C.γ₄ / 4)) k Y‖ ≤ C.Cψ * ‖Y‖)
    {η η₀ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ C.ρ * J ^ (-10 : ℝ)) (hη₀0 : 0 ≤ η₀) (hη₀ : η₀ ≤ C.ρ * J ^ (-10 : ℝ))
    (hdisp : displacementError (J ^ (-2 : ℝ)) η₀ k (twoRes G₀ G₀ᴴ) K₀ ≤ C.C₁) :
    |displacementError (J ^ (-2 : ℝ)) η k (twoRes G Gᴴ) K -
      displacementError (J ^ (-2 : ℝ)) η₀ k (twoRes G₀ G₀ᴴ) K₀| ≤ C.δ := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hL.h16
  set τ : ℝ := J ^ (-2 : ℝ) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have h108 : C.ρ * J ^ (-10 : ℝ) = C.ρ * J ^ (-8 : ℝ) * τ := by
    rw [hτ, mul_assoc, ← Real.rpow_add hJ0]
    norm_num
  have hρτ : C.ρ * J ^ (-10 : ℝ) ≤ τ := by
    rw [h108]
    exact mul_le_of_le_one_left hτ0.le hL.height
  set Y := (twoRes G Gᴴ - K) - (twoRes G₀ G₀ᴴ - K₀) with hY
  set a : ℝ := J ^ (1 + C.γ₄ / 4) with ha
  set t : ℝ := (n : ℝ) ^ (-N') with ht
  set e : ℝ := C.Cw * Real.exp (-C.cw * J ^ (C.γ₄ / 4)) with he
  have ht0 : 0 ≤ t := Real.rpow_nonneg n.cast_nonneg _
  have he0 : 0 ≤ e := mul_nonneg hCw (Real.exp_pos _).le
  have ha0 : 0 < a := Real.rpow_pos_of_pos hJ0 _
  have hcard : (Fintype.card Λ : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hcube]
    exact_mod_cast Nat.pow_le_pow_left hn' 3
  have hKsum : ∀ (s : Finset Λ) (v : Λ → ℝ), (∀ x ∈ s, v x ≤ e) → ∑ x ∈ s, v x ≤ (n : ℝ) ^ 3 * e := by
    intro s v hv
    refine (Finset.sum_le_card_nsmul _ _ _ hv).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hcard) he0
    exact_mod_cast s.card_le_univ
  have hYe : ∀ x y : Λ, ‖Y x y‖ ≤ ‖twoRes G Gᴴ x y‖ + ‖K x y‖ + (‖twoRes G₀ G₀ᴴ x y‖ + ‖K₀ x y‖) :=
    fun x y => (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  set T : ℝ := 2 * t ^ 2 + 2 * ((n : ℝ) ^ 3 * e) with hT
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  have hsum4 : ∀ (s : Finset Λ) (v₁ v₂ v₃ v₄ w : Λ → ℝ), (∀ x, w x ≤ v₁ x + v₂ x + (v₃ x + v₄ x)) →
      ∑ x ∈ s, v₁ x ≤ t ^ 2 → ∑ x ∈ s, v₂ x ≤ (n : ℝ) ^ 3 * e → ∑ x ∈ s, v₃ x ≤ t ^ 2 →
      ∑ x ∈ s, v₄ x ≤ (n : ℝ) ^ 3 * e → ∑ x ∈ s, w x ≤ T := by
    intro s v₁ v₂ v₃ v₄ w hw h₁ h₂ h₃ h₄
    refine (Finset.sum_le_sum fun x _ => hw x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hT]
    linarith
  have h1a : r₁ ≤ a := h12.trans h2a
  have hrowY : ∀ x : Λ, ∑ y with a < (supDist x.1 y.1 : ℝ), ‖Y x y‖ ≤ T := by
    intro x
    have hsub : ∀ r : ℝ, r ≤ a → Finset.univ.filter (fun y : Λ => a < (supDist x.1 y.1 : ℝ)) ⊆
        Finset.univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)) := fun r hr y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.trans_lt (Finset.mem_filter.1 hy).2⟩
    refine hsum4 _ _ _ _ _ _ (hYe x) ?_ (hKsum _ _ fun y hy => (hKfar x y (Finset.mem_filter.1 hy).2).1) ?_
      (hKsum _ _ fun y hy => (hKfar x y (Finset.mem_filter.1 hy).2).2)
    · refine sum_norm_twoRes_le_sq hM G _ (fun _ => x) (fun y => y) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub r₂ h2a) fun _ _ _ => norm_nonneg _).trans (htrow x)
    · refine sum_norm_twoRes_le_sq hM G₀ _ (fun _ => x) (fun y => y) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub r₁ h1a) fun _ _ _ => norm_nonneg _).trans (h0row x)
  have hcolY : ∀ y : Λ, ∑ x with a < (supDist x.1 y.1 : ℝ), ‖Y x y‖ ≤ T := by
    intro y
    have hsub : ∀ r : ℝ, r ≤ a → Finset.univ.filter (fun x : Λ => a < (supDist x.1 y.1 : ℝ)) ⊆
        Finset.univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)) := fun r hr x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.trans_lt (Finset.mem_filter.1 hx).2⟩
    refine hsum4 _ _ _ _ _ _ (fun x => hYe x y) ?_ (hKsum _ _ fun x hx => (hKfar x y (Finset.mem_filter.1 hx).2).1) ?_
      (hKsum _ _ fun x hx => (hKfar x y (Finset.mem_filter.1 hx).2).2)
    · refine sum_norm_twoRes_le_sq hM G _ (fun x => x) (fun _ => y) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub r₂ h2a) fun _ _ _ => norm_nonneg _).trans (htcol y)
    · refine sum_norm_twoRes_le_sq hM G₀ _ (fun x => x) (fun _ => y) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub r₁ h1a) fun _ _ _ => norm_nonneg _).trans (h0col y)
  have hside : ∀ x y : Λ, |(((x.1 k - y.1 k : ℤ)) : ℝ)| ≤ (n : ℝ) := by
    intro x y
    by_contra h
    have h1 := lt_supDist_of_lt_abs (k := k) (not_le.1 h)
    have h2 := QD.Lib.CubeDist.supDist_le_of_cube hcube x y
    have h3 : (n' : ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  have hW := norm_dispW_le hχ0 hχ1 hχone ha0 n.cast_nonneg hT0 (k := k) (Y := Y) (hψ Y) hside hrowY hcolY
  have htn : (n : ℝ) ^ 100 * t ≤ 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add (lt_of_lt_of_le one_pos hn1)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by push_cast; linarith)
  have hnT : (n : ℝ) ^ 200 * T ≤ 3 := far_sum_le hL hn hCw ht0 htn
  have ha200 : a ^ 200 = J ^ (200 + 50 * C.γ₄) := by
    rw [ha, ← Real.rpow_mul_natCast hJ0.le]
    congr 1
    push_cast
    ring
  have hW' : ‖dispW k Y‖ ≤ J ^ (200 + 50 * C.γ₄) * (C.Cψ * (C.D * J ^ (-5 : ℝ))) + 3 := by
    refine hW.trans (add_le_add ?_ hnT)
    rw [ha200]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYn hCψ) (Real.rpow_nonneg hJ0.le _)
  refine abs_disp_sub_le (u := C.ρ * J ^ (-8 : ℝ)) (C₁ := C.C₁) (δ₂ := C.δ / 2) hτ0
    (mul_nonneg hρ (Real.rpow_nonneg hJ0.le _)) hη0 (hη.trans h108.le) hη₀0 (hη₀.trans h108.le) k _ _ _ _ hdisp
    (weighted_le hL hτ hη0 (hη.trans hρτ) (norm_nonneg _) hW') ?_
  have h := add_le_add_left hL.length (C.δ / 2)
  rwa [add_halves] at h

end QD.M9Change
