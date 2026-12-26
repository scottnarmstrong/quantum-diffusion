module

public import QD.Statements.M2.M2Agreement
public import QD.Statements.M1.Stability
public import QD.Proofs.M2Agreement.Bounds
public import QD.Lib.CubeBox
public import QD.Lib.PersistShared

/-!
# Proof of Lemma 6.17: agreement in the interior

Step 1 is in `M2Agreement.Cube` (one cube) and `M2Agreement.Glue` (the comparison matrix
`Ĝ⁻¹`), the estimates of Steps 2 and 3 in `M2Agreement.Estimates`, `M2Agreement.Steps` and `M2Agreement.Bounds`. Here the
contraction is iterated `⌈J²²⌉` times and the constants are chosen.

The input Proposition 5.1 is not used: `-Im G⁻¹ ⪰ η` follows from the equation and `Im g ≥ 0`.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M2Agreement

/-- A power of `J` times `exp(-κ J^m)` is bounded on `J ≥ 1`. -/
lemma exists_pow_mul_exp_le (p m : ℕ) (hm : m ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → J ^ p * Real.exp (-(κ * J ^ m)) ≤ C := by
  refine ⟨(p.factorial : ℝ) / κ ^ p, div_pos (by exact_mod_cast p.factorial_pos) (pow_pos hκ _), fun J hJ => ?_⟩
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have h1 := Real.pow_div_factorial_le_exp (κ * J) (mul_nonneg hκ.le hJ0) p
  have h2 : Real.exp (-(κ * J ^ m)) ≤ (Real.exp (κ * J))⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_self_pow₀ hJ hm) hκ.le))
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hJ0 _)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (pow_pos hκ _), ← mul_pow,
    mul_comm J]
  rw [div_le_iff₀ (by exact_mod_cast p.factorial_pos)] at h1
  linarith

/-- Since `n ≤ J^{B³}`, a fixed power of `n` costs a fixed power of `J`. -/
lemma exists_cube_le (B N : ℝ) (hN : 0 ≤ N) :
    ∃ k : ℕ, ∀ (J : ℝ) (n : ℕ), 1 ≤ J → 1 ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) → (n : ℝ) ^ 3 ≤ J ^ k * (n : ℝ) ^ (-N) := by
  refine ⟨⌈B ^ 3 * (3 + N)⌉₊, fun J n hJ hn hnJ => ?_⟩
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ 3 = (n : ℝ) ^ (3 + N) * (n : ℝ) ^ (-N) := by
    rw [← Real.rpow_add hn0, show 3 + N + -N = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2 : (n : ℝ) ^ (3 + N) ≤ J ^ ⌈B ^ 3 * (3 + N)⌉₊ := by
    refine (Real.rpow_le_rpow hn0.le hnJ (by linarith)).trans ?_
    rw [← Real.rpow_mul hJ0, ← Real.rpow_natCast J]
    exact Real.rpow_le_rpow_of_exponent_le hJ (Nat.le_ceil _)
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)

lemma isBox_of_mem {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) (x : Λ) : IsBox Λ := by
  refine QD.Lib.CubeBox.isBox_of_isCubeOfSide h (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  have h1 := QD.Lib.PersistShared.card_cube h
  rw [h0, zero_pow three_ne_zero, Finset.card_eq_zero] at h1
  exact Finset.notMem_empty x.1 (h1 ▸ x.2)

/-- Iteration of the contraction: the distance to the complement of `𝒜` grows by `R` at every step. -/
lemma iterate_le {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} (𝒜 : Finset (Fin 3 → ℤ)) (w : Λ₂ → ℝ) {R q E W0 : ℝ} (hR : 0 ≤ R)
    (hq1 : q ≤ 1) (hE : 0 ≤ E) (h0 : ∀ y, w y ≤ W0)
    (hstep : ∀ y : Λ₂, (∀ t ∈ Λ₁, t ∉ 𝒜 → R < supDist y.1 t) → ∀ W : ℝ,
      (∀ u : Λ₂, (supDist y.1 u.1 : ℝ) ≤ R → w u ≤ W) → w y ≤ q * W + E)
    (m : ℕ) : ∀ y : Λ₂, (∀ t ∈ Λ₁, t ∉ 𝒜 → R * m < supDist y.1 t) → w y ≤ q ^ m * W0 + m * E := by
  induction m with
  | zero => exact fun y _ => by simpa using h0 y
  | succ m ih =>
    intro y hy
    have hy1 : ∀ t ∈ Λ₁, t ∉ 𝒜 → R < supDist y.1 t := by
      intro t ht h
      refine lt_of_le_of_lt (le_mul_of_one_le_right hR ?_) (hy t ht h)
      exact_mod_cast m.succ_pos
    have h := hstep y hy1 (q ^ m * W0 + m * E) fun u hu => by
      refine ih u fun t ht h => ?_
      have h1 := hy t ht h
      have h2 : (supDist y.1 t : ℝ) ≤ supDist y.1 u.1 + supDist u.1 t := by
        exact_mod_cast QD.Lib.Walk.supDist_triangle y.1 u.1 t
      push_cast at h1
      linarith
    have h3 : q * (m * E) ≤ m * E := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hE) hq1
    refine h.trans ?_
    rw [pow_succ']
    push_cast
    linear_combination h3

theorem proof : QD.M1Ward.Stmt → QD.M2Inverses.Stmt → QD.Stability.Stmt → QD.M2Agreement.Stmt := by
  intro hW hI _ B hB
  obtain ⟨⟨c₀, hc₀, hexp⟩, _⟩ := hI
  have hκ : 0 < c₀ / 4 := by positivity
  refine ⟨1 / 25, 2, by norm_num, two_pos, fun N hN => ?_⟩
  obtain ⟨k, hk⟩ := exists_cube_le B N hN.le
  obtain ⟨C1, hC1, h1⟩ := exists_pow_mul_exp_le (54 + k) 19 (by norm_num) hκ
  obtain ⟨C2, hC2, h2⟩ := exists_pow_mul_exp_le (66 + k) 4 (by norm_num) (κ := 1 / 2) (by norm_num)
  obtain ⟨C3, hC3, h3⟩ := exists_pow_mul_exp_le (106 + k) 19 (by norm_num) hκ
  obtain ⟨C4, hC4, h4⟩ := exists_pow_mul_exp_le (28 + k) 19 (by norm_num) hκ
  set Cδ : ℝ := 50 * C2 + 3600 * C3 with hCδ
  have hCδ0 : 0 < Cδ := by positivity
  refine ⟨1800 * C1 + 3 * Cδ + 144 * C4, by positivity, ?_⟩
  intro J n hJ hn1 hnJ Λ₁ Λ₂ hsub n₁ n₂ hΛ₁ hΛ₂ hn₁ _ cstar hc0 hc1 c₁ c₂ hcl₁ hcd₁ hcl₂ hcd₂ M hM H₁ H₂ hH₁ hH₂
    hr₁ hr₂ hHn₁ hHn₂ E g₁ g₂ hE S₁ S₂ s z ι hg₁ hg₂ 𝒜 h𝒜 hag G₁ G₂ w
  have hJ1 : 1 ≤ J := one_le_two.trans hJ
  have hJ0 : 0 < J := two_pos.trans_le hJ
  have r2 : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by rw [Real.rpow_neg hJ0.le, Real.rpow_ofNat]
  have r10 : J ^ (-10 : ℝ) = (J ^ 10)⁻¹ := by rw [Real.rpow_neg hJ0.le, Real.rpow_ofNat]
  have r18 : J ^ (-18 : ℝ) = (J ^ 18)⁻¹ := by rw [Real.rpow_neg hJ0.le, Real.rpow_ofNat]
  have r30' : J ^ (-30 : ℝ) = (J ^ 30)⁻¹ := by rw [Real.rpow_neg hJ0.le, Real.rpow_ofNat]
  have r10' : J ^ (10 : ℝ) = J ^ 10 := Real.rpow_ofNat _ _
  have r30 : J ^ (30 : ℝ) = J ^ 30 := Real.rpow_ofNat _ _
  have r52 : J ^ (52 : ℝ) = J ^ 52 := Real.rpow_ofNat _ _
  have hs : 1 - s = (J ^ 2)⁻¹ := by
    change 1 - (1 - J ^ (-2 : ℝ)) = _
    rw [sub_sub_cancel, r2]
  have hzim : z.im = (J ^ 10)⁻¹ := by
    change ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I).im = _
    rw [r10, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]
  have hz : ‖z‖ ≤ 3 := by
    change ‖(E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 3
    have h10 : (J ^ 10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, r10, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hcl0₂ : ∀ x j, 0 ≤ c₂ x j := fun x j => hc0.le.trans (hcl₂ x j)
  have A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜 :=
    { hJ := hJ
      hM := hM
      hs := hs
      hzim := hzim
      hz := hz
      herm₁ := hH₁
      herm₂ := hH₂
      range₁ := hr₁
      range₂ := hr₂
      norm₁ := hHn₁
      norm₂ := hHn₂
      F₁ := cubeFacts hW hJ1 hc0 hc1 (fun ⟨x⟩ => isBox_of_mem hΛ₁ x) c₁ hcl₁ hcd₁ hM H₁ hH₁ hHn₁ hs hzim hz g₁ hg₁
      F₂ := cubeFacts hW hJ1 hc0 hc1 (fun ⟨x⟩ => isBox_of_mem hΛ₂ x) c₂ hcl₂ hcd₂ hM H₂ hH₂ hHn₂ hs hzim hz g₂ hg₂
      trace₂ := hg₂.2.1.2
      trace₁ := hg₁.2.1.2
      sub := h𝒜
      rows := hag
      nonneg₂ := QD.Lib.Walk.walkMatrix_nonneg hcl0₂ hcd₂
      stoch₂ := QD.Lib.Walk.walkMatrix_row_sum
      near₂ := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero }
  have hcard : (Λ₁.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube hΛ₁]
    exact_mod_cast Nat.pow_le_pow_left hn₁ 3
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn1)
  have hnk := hk J n hJ1 hn1 hnJ
  set P : ℝ := (n : ℝ) ^ (-N) with hPdef
  have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- a power of `J`, a power of `n` and the exponential
  have habs : ∀ (p : ℕ) (e C : ℝ), 0 ≤ e → J ^ (p + k) * e ≤ C → J ^ p * (n : ℝ) ^ 3 * e ≤ C * P := by
    intro p e C he hC
    calc J ^ p * (n : ℝ) ^ 3 * e ≤ J ^ p * (J ^ k * P) * e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk (by positivity)) he
      _ = J ^ (p + k) * e * P := by ring
      _ ≤ C * P := mul_le_mul_of_nonneg_right hC hP
  set e : ℝ := Real.exp (-(c₀ / 4 * J ^ 19)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set ε : ℝ := 2 * J ^ 10 * e with hε
  have hε0 : 0 ≤ ε := by positivity
  have hfar := A.far hc₀ hexp
  set θ : ℝ := (2 * J ^ 18)⁻¹ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : (1 : ℝ) ≤ J ^ 18 := one_le_pow₀ hJ1
    linarith
  set Err : ℝ := 1800 * (J ^ 54 * (n : ℝ) ^ 3 * e) with hErr
  have hErr0 : 0 ≤ Err := by positivity
  have hcontr : ∀ x : Λ₂, (∀ y ∈ Λ₁, y ∉ 𝒜 → J ^ 30 < supDist x.1 y) → ∀ W : ℝ,
      (∀ t : Λ₂, (supDist x.1 t.1 : ℝ) ≤ J ^ 30 → w t ≤ W) → w x ≤ (1 - θ) * W + Err := by
    intro x hx W hWt
    refine (A.contraction hε0 hfar x hx W hWt).trans (add_le_add le_rfl ?_)
    have h : (Λ₁.card : ℝ) * ε * (36 * J ^ 8 * J ^ 10) * (25 * J ^ 26) ≤
        (n : ℝ) ^ 3 * ε * (36 * J ^ 8 * J ^ 10) * (25 * J ^ 26) := by
      gcongr
    refine h.trans_eq ?_
    rw [hε, hErr]
    ring
  have him₁ : ∀ y, (25 * J ^ 26)⁻¹ ≤ (g₁ y).im := A.F₁.imLower
  have him₂ : ∀ y, (25 * J ^ 26)⁻¹ ≤ (g₂ y).im := A.F₂.imLower
  have h30 : (J ^ 30)⁻¹ ≤ (J ^ 26)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hJ1 (by norm_num))
  have himc : (1 / 25) * J ^ (-30 : ℝ) ≤ (25 * J ^ 26)⁻¹ := by
    rw [r30', mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left h30 (by norm_num)
  refine ⟨⟨?_, ?_, fun x => himc.trans (him₁ x), fun x => himc.trans (him₂ x)⟩, ?_, ?_⟩
  · rw [r10']
    exact A.F₁.normG
  · rw [r10']
    exact A.F₂.normG
  · intro x hx
    rw [r30] at hx ⊢
    rw [r18]
    set W := ⨆ y : {y : Λ₂ // (supDist x.1 y.1 : ℝ) ≤ J ^ 30}, w y.1 with hWdef
    have hbdd : BddAbove (Set.range fun y : {y : Λ₂ // (supDist x.1 y.1 : ℝ) ≤ J ^ 30} => w y.1) :=
      (Set.finite_range _).bddAbove
    have hle : ∀ t : Λ₂, (supDist x.1 t.1 : ℝ) ≤ J ^ 30 → w t ≤ W := fun t ht => le_ciSup hbdd ⟨t, ht⟩
    have hW0 : 0 ≤ W := by
      refine le_trans ?_ (hle x ?_)
      · exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      · rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]
        positivity
    refine (hcontr x hx W hle).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hW0) ?_)
    · have h : θ = 1 / 2 * (J ^ 18)⁻¹ := by rw [hθ, mul_inv, one_div]
      have : 0 ≤ (J ^ 18)⁻¹ := by positivity
      linarith
    · have h := habs 54 e C1 he0 (h1 J hJ1)
      have h' : 0 ≤ (3 * Cδ + 144 * C4) * P := by positivity
      linear_combination 1800 * h + h'
  · intro x hx
    rw [r52] at hx
    set K : ℕ := ⌈J ^ 22⌉₊ with hK
    have hK1 : J ^ 22 ≤ K := Nat.le_ceil _
    have hK2 : (K : ℝ) ≤ 2 * J ^ 22 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ J ^ 22 by positivity)
      have : (1 : ℝ) ≤ J ^ 22 := one_le_pow₀ hJ1
      rw [← hK] at h
      linarith
    have h22 : (4 : ℝ) ≤ J ^ 22 :=
      le_trans (by norm_num) ((pow_le_pow_left₀ zero_le_two hJ 2).trans (pow_le_pow_right₀ hJ1 (by norm_num)))
    have h52 : 4 * J ^ 30 ≤ J ^ 52 := by
      rw [show J ^ 52 = J ^ 22 * J ^ 30 by ring]
      exact mul_le_mul_of_nonneg_right h22 (by positivity)
    have h30pos : 0 < J ^ 30 := by positivity
    have hKR : J ^ 30 * K ≤ J ^ 52 + J ^ 30 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ J ^ 22 by positivity)
      rw [← hK] at h
      refine (mul_le_mul_of_nonneg_left h.le h30pos.le).trans_eq ?_
      ring
    have hw0 : ∀ y, w y ≤ 50 * J ^ 36 := by
      intro y
      have hR : (25 * J ^ 26)⁻¹ ≤ √((g₁ (ι y)).im * (g₂ y).im) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul (him₁ _) (him₂ _) (by positivity) (le_trans (by positivity) (him₁ (ι y)))
      have hd : ‖g₂ y - g₁ (ι y)‖ ≤ 2 * J ^ 10 := by
        refine (norm_sub_le _ _).trans ?_
        rw [two_mul]
        exact add_le_add (A.F₂.normg _) (A.F₁.normg _)
      change ‖g₂ y - g₁ (ι y)‖ / √((g₁ (ι y)).im * (g₂ y).im) ≤ _
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hR)]
      refine hd.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hR (by positivity)))
      rw [show 50 * J ^ 36 = 2 * J ^ 10 * (25 * J ^ 26) by ring,
        mul_inv_cancel_right₀ (by positivity : (25 * J ^ 26 : ℝ) ≠ 0)]
    have hiter := iterate_le (Λ₁ := Λ₁) 𝒜 w (R := J ^ 30) (q := 1 - θ) (E := Err) h30pos.le
      (by linarith) hErr0 hw0 hcontr K
    set δ : ℝ := Cδ * (J ^ 20)⁻¹ * P with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hqK : (1 - θ) ^ K ≤ Real.exp (-(1 / 2 * J ^ 4)) := by
      refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg θ) K).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h := mul_le_mul_of_nonneg_right hK1 hθ0
      have h' : J ^ 22 * θ = 1 / 2 * J ^ 4 := by
        rw [hθ, show J ^ 22 = J ^ 4 * J ^ 18 by ring]
        field_simp
      linarith
    have hdiff : ∀ y : Λ₂, (∀ t ∈ Λ₁, t ∉ 𝒜 → J ^ 30 * K < supDist y.1 t) → ‖g₁ (ι y) - g₂ y‖ ≤ δ := by
      intro y hy
      have hp₁ : 0 < (g₁ (ι y)).im := lt_of_lt_of_le (by positivity) (him₁ _)
      have hp₂ : 0 < (g₂ y).im := lt_of_lt_of_le (by positivity) (him₂ _)
      have hR : √((g₁ (ι y)).im * (g₂ y).im) ≤ J ^ 10 := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        rw [sq]
        exact mul_le_mul ((Complex.im_le_norm _).trans (A.F₁.normg _)) ((Complex.im_le_norm _).trans (A.F₂.normg _))
          hp₂.le (by positivity)
      have hw : w y ≤ Real.exp (-(1 / 2 * J ^ 4)) * (50 * J ^ 36) + 2 * J ^ 22 * Err :=
        (hiter y hy).trans (add_le_add (mul_le_mul_of_nonneg_right hqK (by positivity))
          (mul_le_mul_of_nonneg_right hK2 hErr0))
      have heq : ‖g₁ (ι y) - g₂ y‖ = w y * √((g₁ (ι y)).im * (g₂ y).im) := by
        rw [norm_sub_rev]
        exact (div_mul_cancel₀ _ (Real.sqrt_pos.2 (mul_pos hp₁ hp₂)).ne').symm
      rw [heq]
      refine (mul_le_mul hw hR (Real.sqrt_nonneg _) (by positivity)).trans ?_
      have ha : J ^ 66 * (n : ℝ) ^ 3 * Real.exp (-(1 / 2 * J ^ 4)) ≤ C2 * P :=
        habs 66 _ C2 (Real.exp_pos _).le (h2 J hJ1)
      have hb : J ^ 106 * (n : ℝ) ^ 3 * e ≤ C3 * P := habs 106 e C3 he0 (h3 J hJ1)
      have ha' : J ^ 66 * Real.exp (-(1 / 2 * J ^ 4)) ≤ C2 * P := by
        refine le_trans ?_ ha
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (by positivity) hn3
      rw [hδ, show Cδ * (J ^ 20)⁻¹ * P = (J ^ 20)⁻¹ * (Cδ * P) by ring,
        le_inv_mul_iff₀ (by positivity : (0 : ℝ) < J ^ 20), hCδ, hErr]
      linear_combination 50 * ha' + 3600 * hb
    have hx' : ∀ t ∈ Λ₁, t ∉ 𝒜 → J ^ 30 * K < supDist x.1 t := by
      intro t ht h
      have := hx t ht h
      linarith
    have hxnear : ∀ t ∈ Λ₁, t ∉ 𝒜 → J ^ 30 / 2 < supDist x.1 t := by
      intro t ht h
      have := hx t ht h
      linarith
    have hψ : ∀ t ∈ Agree.nearSet J x, ‖Agree.psi S₁ S₂ s z g₁ g₂ (incl hsub t)‖ ≤ (J ^ 2)⁻¹ * δ := by
      intro t ht
      refine (A.norm_psi_le t ((A.near_spec x hxnear).1 t ht)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h : ∀ u ∈ Finset.univ, S₂ t u * ‖g₁ (incl hsub u) - g₂ u‖ ≤ S₂ t u * δ := by
        intro u _
        rcases eq_or_ne (S₂ t u) 0 with h0 | h0
        · simp [h0]
        refine mul_le_mul_of_nonneg_left (hdiff u fun v hv h𝒜v => ?_) (A.nonneg₂ t u)
        have h5 : (supDist x.1 u.1 : ℝ) ≤ supDist x.1 t.1 + 1 := by
          exact_mod_cast (QD.Lib.Walk.supDist_triangle x.1 t.1 u.1).trans (Nat.add_le_add_left (A.near₂ t u h0) _)
        have h6 : (supDist x.1 v : ℝ) ≤ supDist x.1 u.1 + supDist u.1 v := by
          exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 u.1 v
        have h7 := Agree.mem_nearSet.1 ht
        have h8 := hx v hv h𝒜v
        have h9 : (2 : ℝ) ≤ J ^ 30 := hJ.trans (le_self_pow₀ hJ1 (by norm_num))
        linarith
      refine (Finset.sum_le_sum h).trans_eq ?_
      rw [← Finset.sum_mul, A.stoch₂, one_mul]
    obtain ⟨hrow, hcol⟩ := A.rows_cols hε0 (mul_nonneg (by positivity) hδ0) hfar x hxnear hψ
    have hRC : (J ^ 10 * ((J ^ 2)⁻¹ * δ) + (Λ₁.card : ℝ) * ε * (36 * J ^ 8)) * J ^ 10 ≤
        (Cδ + 72 * C4) * P := by
      have ha : J ^ 28 * (n : ℝ) ^ 3 * e ≤ C4 * P := habs 28 e C4 he0 (h4 J hJ1)
      have h : (J ^ 10 * ((J ^ 2)⁻¹ * δ) + (Λ₁.card : ℝ) * ε * (36 * J ^ 8)) * J ^ 10 ≤
          (J ^ 10 * ((J ^ 2)⁻¹ * δ) + (n : ℝ) ^ 3 * ε * (36 * J ^ 8)) * J ^ 10 := by
        gcongr
      have h' : (J ^ 10 * ((J ^ 2)⁻¹ * δ) + (n : ℝ) ^ 3 * ε * (36 * J ^ 8)) * J ^ 10 =
          Cδ * P * (J ^ 2)⁻¹ + 72 * (J ^ 28 * (n : ℝ) ^ 3 * e) := by
        rw [hδ, hε]
        field_simp
        ring
      have h'' : Cδ * P * (J ^ 2)⁻¹ ≤ Cδ * P :=
        mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hJ1))
      refine h.trans (h'.le.trans ?_)
      linear_combination h'' + 72 * ha
    have hg : ‖g₂ x - g₁ (ι x)‖ ≤ Cδ * P := by
      rw [norm_sub_rev]
      refine (hdiff x hx').trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCδ0.le
        (inv_le_one_of_one_le₀ (one_le_pow₀ hJ1))) hP
    refine (add_le_add (add_le_add hg (hrow.trans hRC)) (hcol.trans hRC)).trans ?_
    have h' : 0 ≤ 1800 * C1 * P := by positivity
    linear_combination h'

end QD.M2Agreement
