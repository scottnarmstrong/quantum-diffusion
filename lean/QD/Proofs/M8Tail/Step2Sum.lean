module

public import QD.Proofs.M8Tail.Step2Rings
public import QD.Lib.InvSqSum

/-!
# Step 2 of Lemma 13.9: the shell sum

"By (8.13) the mass sent from the inner part of `ξ_m` to this shell, divided by `h(s')²`, is bounded by
`CR⁴h(s₁)^{-3/2}(r'')^{3/2}(h(s')/r'')^{200}`. The sum is at most `CR⁴ℓ_in^{(6-198.5)·10^{-8}}`."

* `inner_shell_le`: for `X ≥ 0` with the bound of (8.13) (`hsep`, the first summand of `QD.M3Separated.Stmt`), a
  nonnegative row `ξ`, the ball of radius `a` (`2a ≤ ρ`) about `y` and the far set at radius `ρ`:
  `∑_{|z-y| ≤ a} ξ_z ∑_{|x-y| > ρ} X_{zx} ≤ 2·6·C_s h² ‖ξ|_ball‖₂ √((5ρ)³)(2h/ρ)^{200}`.
  The rings of width `ρ` (`Step2Rings`) replace the dyadic shells: ring `t ≥ 1` has at most `(2ρ(t+1)+1)³ ≤ (5ρt)³` sites
  and distance `≥ ρt - a ≥ ρt/2`, so its term is `≤ √((5ρ)³)(2h/ρ)^{200} t^{-2}`, and `∑ t^{-2} ≤ 2`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma sum_norm_indicator_sq_le (B : Finset (Fin 3 → ℤ)) : ∑ z : Λ, ‖(indicator B z : ℂ)‖ ^ 2 ≤ B.card := by
  have e : ∑ z : Λ, ‖(indicator B z : ℂ)‖ ^ 2 = ((Finset.univ.filter fun z : Λ => z.1 ∈ B).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold indicator
    split_ifs <;> simp
  rw [e]
  exact_mod_cast Finset.card_le_card_of_injOn Subtype.val (fun z hz => (Finset.mem_filter.1 hz).2)
    (fun z _ w _ h => Subtype.ext h)

/-- One ring: `(1 + (ρt - a)/h)^{-200} √((2ρ(t+1)+1)³) ≤ √((5ρ)³)(2h/ρ)^{200}/t²` for `t ≥ 1`, `2a ≤ ρ`. -/
lemma ring_term_le {h : ℝ} (hh : 0 < h) {ρ t a : ℕ} (hρ : 1 ≤ ρ) (ht : 1 ≤ t) (ha : 2 * a ≤ ρ) :
    (1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) * Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3) ≤
      Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200 / (t : ℝ) ^ 2 := by
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hat : a ≤ ρ * t := by nlinarith
  have hd : ((ρ * t - a : ℕ) : ℝ) = ρ * t - a := by push_cast [Nat.cast_sub hat]; ring
  have har : 2 * (a : ℝ) ≤ ρ := by exact_mod_cast ha
  have hρt : (ρ : ℝ) ≤ ρ * t := by nlinarith
  have hpos : 0 < (ρ : ℝ) * t / (2 * h) := by positivity
  -- the distance factor
  have h1 : (1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) ≤ (2 * h / ρ) ^ 200 / (t : ℝ) ^ 200 := by
    rw [zpow_neg]
    have hle : (ρ : ℝ) * t / (2 * h) ≤ 1 + ((ρ * t - a : ℕ) : ℝ) / h := by
      rw [hd, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * h), add_mul]
      have e : ((ρ : ℝ) * t - a) / h * (2 * h) = 2 * ((ρ : ℝ) * t - a) := by field_simp
      rw [e]
      nlinarith
    calc ((1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ 200)⁻¹ ≤ (((ρ : ℝ) * t / (2 * h)) ^ 200)⁻¹ :=
          inv_anti₀ (pow_pos hpos 200) (pow_le_pow_left₀ hpos.le hle 200)
      _ = (2 * h / ρ) ^ 200 / (t : ℝ) ^ 200 := by
          rw [← inv_pow, inv_div, ← div_div, div_pow]
  -- the volume factor
  have h2 : Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3) ≤ Real.sqrt ((5 * ρ : ℝ) ^ 3) * (t : ℝ) ^ 2 := by
    have hb : (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ)) ≤ 5 * ρ * t := by push_cast; nlinarith
    have hb0 : (0 : ℝ) ≤ ((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht3 : (t : ℝ) ^ 3 ≤ ((t : ℝ) ^ 2) ^ 2 := by nlinarith [pow_le_pow_right₀ htr (by norm_num : 3 ≤ 4)]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((pow_le_pow_left₀ hb0 hb 3).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ht3 (by positivity)
  have hS0 : 0 ≤ Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200 := by positivity
  have ht200 : ((t : ℝ) ^ 2) * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 200 := by
    rw [← pow_add]; exact pow_le_pow_right₀ htr (by norm_num)
  calc _ ≤ (2 * h / ρ) ^ 200 / (t : ℝ) ^ 200 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (t : ℝ) ^ 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200 * ((t : ℝ) ^ 2 / (t : ℝ) ^ 200) := by ring
    _ ≤ Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200 * (1 / (t : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hS0
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact ht200
    _ = _ := by ring

lemma sum_Icc_inv_sq_le (N : ℕ) : ∑ t ∈ Finset.Icc 1 N, 1 / ((t : ℝ) ^ 2) ≤ 2 := by
  have e : ∑ t ∈ Finset.Icc 1 N, 1 / ((t : ℝ) ^ 2) = ∑ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2)⁻¹ := by
    refine Finset.sum_nbij' (fun t => t - 1) (fun j => j + 1) (fun t ht => ?_) (fun j hj => ?_)
      (fun t ht => ?_) (fun j _ => by simp) (fun t ht => ?_)
    · simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc] at ht; omega
    · simp only [Finset.mem_Icc] at ht
      rw [one_div, Nat.cast_sub ht.1]
      ring_nf
  rw [e]
  exact Lib.InvSqSum.sum_range_inv_sq_le N

lemma isBox_inter_box {Q Λ' : Finset (Fin 3 → ℤ)} {c d lo hi : Fin 3 → ℤ} (hQ : Q = box c d) (hΛ : Λ' = box lo hi)
    (h : (Q ∩ Λ').Nonempty) : IsBox (Q ∩ Λ') := by
  subst hQ hΛ
  exact isBox_box_inter h

/-- The rings, summed: `∑_{t ≤ N} 6(1 + (ρt - a)/h)^{-200}√((2ρ(t+1)+1)³) ≤ 12√((5ρ)³)(2h/ρ)^{200}`. -/
lemma ring_sum_le {h : ℝ} (hh : 0 < h) {ρ a : ℕ} (hρ : 1 ≤ ρ) (ha : 2 * a ≤ ρ) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, 6 * ((1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) *
      Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3)) ≤ 12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200) := by
  have h1 : ∀ t ∈ Finset.Icc 1 N, 6 * ((1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) *
      Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3)) ≤
        6 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200) * (1 / (t : ℝ) ^ 2) := fun t ht => by
    rw [mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_left (ring_term_le hh hρ (Finset.mem_Icc.1 ht).1 ha) (by norm_num)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h0 : 0 ≤ 6 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le N) h0]

/-- **The shell sum** (proof of Lemma 13.9): the mass sent from the ball of radius `a` (`2a ≤ ρ`) about `y` to the far set
at
radius `ρ`, for `X ≥ 0` with the bound `hsep` of (8.13). -/
theorem inner_shell_le {lo hi : Fin 3 → ℤ} (hΛ : Λ = box lo hi) {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {Cs h : ℝ}
    (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')‖ ≤ Cs * h ^ 2 * (1 + d / h) ^ (-200 : ℤ))
    {ξ : Λ → ℝ} (hξ : ∀ z, 0 ≤ ξ z) (y : Λ) {ρ a Nm : ℕ} (hρ : 1 ≤ ρ) (ha : 2 * a ≤ ρ)
    (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm) :
    ∑ z ∈ Finset.univ.filter (fun z : Λ => supDist z.1 y.1 ≤ a), ξ z * ∑ x ∈ (farSet y.1 ρ : Finset Λ), (X z x).re ≤
      Cs * h ^ 2 * Real.sqrt (∑ z ∈ Finset.univ.filter (fun z : Λ => supDist z.1 y.1 ≤ a), ξ z ^ 2) *
        (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) := by
  set N := Finset.univ.filter (fun z : Λ => supDist z.1 y.1 ≤ a) with hNdef
  set ν := Real.sqrt (∑ z ∈ N, ξ z ^ 2) with hν
  set B'' : ℕ × Fin 3 × Bool → Finset (Fin 3 → ℤ) := fun k => ringBox y.1 ρ k.1 k.2.1 k.2.2 ∩ Λ with hB''
  set s := (Finset.Icc 1 Nm ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter fun k => (B'' k).Nonempty with hs
  have hN : ∀ k ∈ s, ∀ z ∈ N, z.1 ∈ ballBox y.1 a ∩ Λ := fun _ _ z hz =>
    Finset.mem_inter.2 ⟨mem_ballBox.2 (Finset.mem_filter.1 hz).2, z.2⟩
  have hT : ∀ x ∈ (farSet y.1 ρ : Finset Λ), ∃ k ∈ s, x.1 ∈ B'' k := fun x hx => by
    obtain ⟨t, ht, i, sg, hxr⟩ := ring_cover hρ (mem_farSet.1 hx) (hNm x)
    have hmem : x.1 ∈ B'' (t, i, sg) := Finset.mem_inter.2 ⟨hxr, x.2⟩
    exact ⟨(t, i, sg), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht, Finset.mem_univ _⟩, ⟨x.1, hmem⟩⟩, hmem⟩
  have h1 := near_far_le hX hξ N (farSet y.1 ρ) s (fun _ => ballBox y.1 a ∩ Λ) B'' hN hT
  set G : ℕ → ℝ := fun t => Cs * h ^ 2 * ν * ((1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) *
    Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3)) with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hball : (ballBox y.1 a ∩ Λ).Nonempty :=
    ⟨y.1, Finset.mem_inter.2 ⟨mem_ballBox.2 (by rw [Lib.Walk.supDist_self]; exact Nat.zero_le a), y.2⟩⟩
  have h2 : ∀ k ∈ s, ‖Matrix.diagonal (indicator (ballBox y.1 a ∩ Λ)) * X * Matrix.diagonal (indicator (B'' k))‖ *
      ν * Real.sqrt (∑ z : Λ, ‖(indicator (B'' k) z : ℂ)‖ ^ 2) ≤ G k.1 := fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have ht1 : 1 ≤ k.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hk1).1).1
    have hat : a ≤ ρ * k.1 := by nlinarith
    have hsepk := hsep _ _ (isBox_inter_box rfl hΛ hball) (isBox_inter_box rfl hΛ hk2) Finset.inter_subset_right
      Finset.inter_subset_right _ (Nat.cast_nonneg _) fun z hz x hx =>
        ringBox_dist hat (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hx).1
    have hcard : Real.sqrt (∑ z : Λ, ‖(indicator (B'' k) z : ℂ)‖ ^ 2) ≤
        Real.sqrt (((2 * (ρ * (k.1 + 1)) + 1 : ℕ) : ℝ) ^ 3) := by
      refine Real.sqrt_le_sqrt ((sum_norm_indicator_sq_le (B'' k)).trans ?_)
      have := (Finset.card_le_card (Finset.inter_subset_left (s₁ := ringBox y.1 ρ k.1 k.2.1 k.2.2) (s₂ := Λ))).trans
        (ringBox_card y.1 ρ k.1 k.2.1 k.2.2)
      exact_mod_cast this
    have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
    calc _ ≤ Cs * h ^ 2 * (1 + ((ρ * k.1 - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) * ν *
          Real.sqrt (((2 * (ρ * (k.1 + 1)) + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsepk hν0) hcard (Real.sqrt_nonneg _) (by positivity)
      _ = G k.1 := by rw [hG]; ring
  calc _ ≤ _ := h1
    _ ≤ ∑ k ∈ s, G k.1 := Finset.sum_le_sum h2
    _ ≤ ∑ k ∈ Finset.Icc 1 Nm ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), G k.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hG0 k.1
    _ = Cs * h ^ 2 * ν * ∑ t ∈ Finset.Icc 1 Nm, 6 * ((1 + ((ρ * t - a : ℕ) : ℝ) / h) ^ (-200 : ℤ) *
          Real.sqrt (((2 * (ρ * (t + 1)) + 1 : ℕ) : ℝ) ^ 3)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change ∑ _y : Fin 3 × Bool, G t = _
        rw [Finset.sum_const, Finset.card_univ]
        simp only [hG, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Cs * h ^ 2 * ν * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) :=
        mul_le_mul_of_nonneg_left (ring_sum_le hh hρ ha Nm) (by positivity)

end QD.M8Tail
