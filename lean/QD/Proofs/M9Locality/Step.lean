module

public import QD.Proofs.M9Locality.Branch
public import QD.Proofs.M9Locality.Inverse

/-!
# Lemma 14.10: one step of the path, the trace fields and the resolvents

Between two neighbouring inputs of the path, which differ near the set `Q` only, the changes of
the trace field and of the shifted resolvent are localized near `Q` (the difference form of (14.12)).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site of an orbital index. -/
abbrev opos (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Λ × Fin M → (Fin 3 → ℤ) := fun p => p.1.1

/-! ### Two-resolvent matrices with banded or localized factors -/

variable {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R e a b ρ ε B : ℝ} {Q : Finset (Fin 3 → ℤ)}

lemma band_twoRes (h : Band (opos Λ M) R e G) (h' : Bd b G') (he : 0 ≤ e) (hb : 0 ≤ b) (hM : (M : ℝ) ≤ B) :
    Band Subtype.val R (B * (e * b)) (twoRes G G') := by
  intro x y hxy
  exact (norm_twoRes_apply_le he hb (fun i j => h (x, i) (y, j) hxy) (fun i j => h' _ _)).trans
    (mul_le_mul_of_nonneg_right hM (mul_nonneg he hb))

lemma bd_twoRes (h : Bd a G) (h' : Bd b G') (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : (M : ℝ) ≤ B) :
    Bd (B * (a * b)) (twoRes G G') := fun _ _ =>
  (norm_twoRes_apply_le ha hb (fun _ _ => h _ _) (fun _ _ => h' _ _)).trans
    (mul_le_mul_of_nonneg_right hM (mul_nonneg ha hb))

lemma near_twoRes_left (h : Near (opos Λ M) Q ρ ε G) (h' : Bd b G') (hε : 0 ≤ ε) (hb : 0 ≤ b) (hM : (M : ℝ) ≤ B) :
    Near Subtype.val Q ρ (B * (ε * b)) (twoRes G G') := by
  intro x y hxy
  exact (norm_twoRes_apply_le hε hb (fun i j => h (x, i) (y, j) hxy) (fun i j => h' _ _)).trans
    (mul_le_mul_of_nonneg_right hM (mul_nonneg hε hb))

lemma near_twoRes_right (h : Bd a G) (h' : Near (opos Λ M) Q ρ ε G') (ha : 0 ≤ a) (hε : 0 ≤ ε) (hM : (M : ℝ) ≤ B) :
    Near Subtype.val Q ρ (B * (a * ε)) (twoRes G G') := by
  intro x y hxy
  exact (norm_twoRes_apply_le ha hε (fun i j => h _ _) (fun i j => h' (y, j) (x, i) hxy.symm)).trans
    (mul_le_mul_of_nonneg_right hM (mul_nonneg ha hε))

lemma norm_one_mat_le {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

/-! ### The numerical data of a step -/

/-- The sizes and accuracies of one step: `R` the range of the resolvents, `e` their error, `m` the degree of the polynomial
inverses, `δ` the change of the input. -/
structure Num (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (B δ R e Cf β₀ c' C ε₀ : ℝ) (m : ℕ) : Prop where
  sizes : Sizes Λ M B δ
  range : 1 ≤ R
  err : 0 ≤ e
  err1 : e ≤ 1
  cf : 1 ≤ Cf
  cfB : Cf ≤ B
  cpos : 0 ≤ C
  cB : 3 * C ≤ B
  poly : PolyData (1 + 3 * Cf) β₀ c' C ε₀
  deg : 1 ≤ m
  exp : Real.exp (-(c' * m)) ≤ e
  small : 2 * B ^ 4 * e ≤ ε₀

/-- The range of the polynomial inverses. -/
def invRange (R : ℝ) (m : ℕ) : ℝ := (2 * m + 1) * (R + 1)

variable {δ Cf β₀ c' C ε₀ s : ℝ} {m : ℕ} {S : Matrix Λ Λ ℝ} {z : ℂ}
  {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ}

lemma Num.one_le (h : Num Λ M B δ R e Cf β₀ c' C ε₀ m) : 1 ≤ B := by linarith [h.sizes.big]

lemma Num.delta_le (h : Num Λ M B δ R e Cf β₀ c' C ε₀ m) : δ ≤ 1 := by
  have h1 := h.sizes.pow_mul (k := 0) (by norm_num)
  rw [pow_zero, one_mul] at h1
  linarith [h.sizes.inv_le]

/-- A branch with the bounds and the range used in a step. -/
structure Good (S : Matrix Λ Λ ℝ) (s B Cf R e : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Prop
    extends Core S s B H z g where
  cfX : ‖((1 - s : ℝ) : ℂ) • twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)‖ ≤ Cf
  cfinv : ‖(1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))⁻¹‖ ≤ Cf
  band : Band (opos Λ M) R e (shiftedResolvent H S s z g)

/-- The polynomial approximation of `(1 - τX⁺⁺S)⁻¹` gives it a range. -/
lemma band_repeated (hS : IsWalk S) (hn : Num Λ M B δ R e Cf β₀ c' C ε₀ m) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hg : Good S s B Cf R e H z g) :
    Band Subtype.val (invRange R m) (B ^ 5 * e)
      (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) * cplx S))⁻¹ := by
  have hB := hn.one_le
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have he := hn.err
  set G := shiftedResolvent H S s z g with hG
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1
  have hGbd : Bd B G := Bd.of_norm hg.res
  have hXb := band_twoRes hg.band hGbd he hB0 hn.sizes.orbitals
  have hXd := bd_twoRes (B := B) hGbd hGbd hB0 hB0 hn.sizes.orbitals
  have hXS := Band.mul hXb hS.band hXd hS.bd (by positivity) le_rfl (by positivity) zero_le_one hn.sizes.site
  have hY : Band Subtype.val (R + 1) (B ^ 3 * e) (1 - τ • (twoRes G G * cplx S)) := by
    intro x y hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      linarith [hn.range]
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, norm_neg, Matrix.smul_apply, norm_smul]
    refine (mul_le_mul hτn (hXS x y hxy) (norm_nonneg _) zero_le_one).trans (le_of_eq (by ring))
  have hn1 : ‖1 - τ • (twoRes G G * cplx S)‖ + ‖(1 - τ • (twoRes G G * cplx S))⁻¹‖ ≤ 1 + 3 * Cf := by
    have h1 : ‖1 - τ • (twoRes G G * cplx S)‖ ≤ 1 + Cf := by
      refine (norm_sub_le _ _).trans (add_le_add norm_one_mat_le ?_)
      rw [← Matrix.smul_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul hg.cfX hS.norm_le_one (norm_nonneg _)
        (by linarith [hn.cf])).trans_eq (mul_one _))
    have h2 := hg.cfinv
    rw [← hG, ← hτ] at h2
    linarith [hn.cf]
  have hsm : B * (B ^ 3 * e) ≤ ε₀ := by
    refine le_trans ?_ hn.small
    have : 0 ≤ B ^ 4 * e := by positivity
    linear_combination this
  have h := band_inverse hn.poly hn.cpos hn.deg hg.runit hn1 (by linarith [hn.range]) (by positivity)
    hn.sizes.site hsm hn.exp hY
  refine h.mono le_rfl ?_
  have h3 : B * (B ^ 3 * e) + e ≤ 2 * (B ^ 4 * e) := by
    have : e ≤ B ^ 4 * e := le_mul_of_one_le_left he (one_le_pow₀ hB)
    linear_combination this
  refine (mul_le_mul_of_nonneg_left h3 hn.cpos).trans ?_
  have h4 : 0 ≤ B ^ 4 * e := by positivity
  have h5 := mul_le_mul_of_nonneg_right (show 2 * C ≤ B by linarith [hn.cB, hn.cpos]) h4
  linear_combination h5

/-- What a step gives at one parameter. -/
structure Moved (Q : Finset (Fin 3 → ℤ)) (B δ R e : ℝ) (m : ℕ) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g g' : Λ → ℂ) : Prop where
  trace : VNear Q (1 + 2 * R + invRange R m) (B ^ 17 * (e + δ ^ 2)) (g' - g)
  res : Near (opos Λ M) Q (2 + 4 * R + invRange R m) (B ^ 22 * (e + δ ^ 2)) (G' - G)

variable {Q : Finset (Fin 3 → ℤ)}

/-- The localized change of the trace field. -/
lemma moved_trace (hS : IsWalk S) (hn : Num Λ M B δ R e Cf β₀ c' C ε₀ m) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hg : Good S s B Cf R e H z g) (hg' : Good S s B Cf R e H' z g') (hE : ‖H' - H‖ ≤ δ)
    (hEn : Near (opos Λ M) Q 1 0 (H' - H)) (hclose : ∀ x, ‖g' x - g x‖ ≤ 4 * B ^ 4 * δ) :
    VNear Q (1 + 2 * R + invRange R m) (B ^ 17 * (e + δ ^ 2)) (g' - g) := by
  have hB := hn.one_le
  have hB100 := hn.sizes.big
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have he := hn.err
  have hδ := hn.sizes.pos
  have hδ1 := hn.delta_le
  have hR : (0 : ℝ) ≤ R := by linarith [hn.range]
  set G := shiftedResolvent H S s z g with hG
  set G' := shiftedResolvent H' S s z g' with hG'
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1
  have hGn : ‖G‖ ≤ B := hg.res
  have hG'n : ‖G'‖ ≤ B := hg'.res
  set P := G * (H' - H) * G' with hP
  have hPn : ‖P‖ ≤ B ^ 2 * δ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hGn hE (norm_nonneg _) hB0))
      hG'n (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hGE := Near.band_mul (Q := Q) hEn hg.band (Bd.of_norm hE) (Bd.of_norm hGn) le_rfl he hδ hB0 hR hn.sizes.orb
  have hGEbd := Bd.mul (Bd.of_norm hGn) (Bd.of_norm hE) hB0 hδ hn.sizes.orb
  have hPnear := Near.mul_band (Q := Q) hGE hg'.band hGEbd (Bd.of_norm hG'n) (by positivity) he (by positivity) hB0 hR
    hn.sizes.orb
  set f : Λ → ℂ := fun x => siteTrace P x with hf
  have hfsup : ∀ x, ‖f x‖ ≤ B ^ 2 * δ := fun x =>
    norm_siteTrace_le (by positivity) fun a => Bd.of_norm hPn _ _
  have hfnear : VNear Q (1 + R + R) (B ^ 4 * e) f := by
    intro x hx
    refine norm_siteTrace_le (by positivity) fun a => ?_
    refine (hPnear (x, a) (x, a) (Or.inl hx)).trans ?_
    have h1 : B ^ 3 * δ * e ≤ B ^ 3 * e := by
      rw [mul_right_comm]
      exact mul_le_of_le_one_right (by positivity) hδ1
    have h2 : 2 * (B ^ 3 * e) ≤ B ^ 4 * e := by
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) (show 0 ≤ B ^ 3 * e by positivity)
      linear_combination this
    have e1 : B * (B * (0 * B + δ * e) * B + B * (B * δ) * e) = 2 * (B ^ 3 * δ * e) := by ring
    rw [e1]
    linarith
  set Δ := g' - g with hΔ
  have hΔsup : ∀ x, ‖Δ x‖ ≤ 4 * B ^ 4 * δ := hclose
  set v := cplx S *ᵥ Δ with hv
  have hvsup : ∀ x, ‖v x‖ ≤ 4 * B ^ 4 * δ := hS.norm_mulVec hΔsup
  have hGG : ‖G' - G‖ ≤ 10 * B ^ 6 * δ := by
    have harg : ‖shiftedArg H' S s z g' - shiftedArg H S s z g‖ ≤ 5 * B ^ 4 * δ := by
      rw [shiftedArg_sub, ← hτ]
      refine (norm_sub_le _ _).trans ?_
      have h1 : δ ≤ B ^ 4 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hB)
      have h2 : ‖τ • (orbDiag v : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 4 * B ^ 4 * δ := by
        rw [norm_smul]
        exact (mul_le_mul hτn (norm_orbDiag_le hvsup (by positivity)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      linarith
    have hsmall : B * (5 * B ^ 4 * δ) ≤ 1 / 2 := by
      have h5 := hn.sizes.pow_mul (k := 5) (by norm_num)
      have e1 : B * (5 * B ^ 4 * δ) = 5 * (B ^ 5 * δ) := by ring
      rw [e1]
      linarith [hn.sizes.inv_le]
    exact (perturb_inv hg.unit hGn harg hB0 hsmall).2.2.trans_eq (by ring)
  set r : Λ → ℂ := τ • ((twoRes G G' - twoRes G G) *ᵥ v) - f with hr
  have hX : Bd (B * (10 * B ^ 7 * δ)) (twoRes G G' - twoRes G G) := by
    have h0 : ‖G - G‖ ≤ 0 := by rw [sub_self, norm_zero]
    exact (bd_twoRes_sub (B := B) (a := B) (a' := 0) (c := 10 * B ^ 6 * δ) (c' := B) hGn hG'n h0 hGG
      hn.sizes.orbitals).mono (le_of_eq (by ring))
  have hrem : ∀ x, ‖(τ • ((twoRes G G' - twoRes G G) *ᵥ v)) x‖ ≤ 40 * B ^ 13 * δ ^ 2 := by
    intro x
    rw [Pi.smul_apply, norm_smul]
    refine (mul_le_mul hτn (norm_mulVec_le_card hX hvsup (by positivity) (by positivity) hn.sizes.site x)
      (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have h40 : 40 * B ^ 13 * δ ^ 2 ≤ B ^ 2 * δ := by
    have h11 := hn.sizes.pow_mul (k := 11) (by norm_num)
    have h1 : 40 * (B ^ 11 * δ) ≤ 1 := by linarith [hn.sizes.inv_le]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B ^ 2 * δ by positivity)
    linear_combination h2
  have hrsup : ∀ x, ‖r x‖ ≤ 2 * B ^ 2 * δ := by
    intro x
    rw [hr, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [hrem x, hfsup x]
  have hrnear : VNear Q (1 + 2 * R) (B ^ 14 * (e + δ ^ 2)) r := by
    intro x hx
    rw [hr, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (hrem x) (hfnear x (hx.mono (le_of_eq (by ring))))).trans ?_)
    have h1 : 40 * B ^ 13 * δ ^ 2 ≤ B ^ 14 * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ B by linarith) (show 0 ≤ B ^ 13 * δ ^ 2 by positivity)
      linear_combination this
    have h2 : B ^ 4 * e ≤ B ^ 14 * e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) he
    linear_combination h1 + h2
  set Y := 1 - τ • (twoRes G G * cplx S) with hY
  have hYr : Y *ᵥ Δ = r := by
    have h1 := siteTrace_resolvent_sub (S := S) (s := s) hg.unit hg'.unit
    rw [← hG, ← hG', ← hτ, ← hP] at h1
    have h2 : Δ = τ • (twoRes G G' *ᵥ v) - f := by
      refine Eq.trans ?_ h1
      funext x
      rw [hΔ, Pi.sub_apply, Pi.sub_apply, hg.trace x, hg'.trace x]
    rw [hY, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hv, hr,
      Matrix.sub_mulVec, smul_sub]
    nth_rewrite 1 [h2]
    abel
  have hΔr : Δ = Y⁻¹ *ᵥ r := by
    rw [← hYr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hg.runit),
      Matrix.one_mulVec]
  have hW : (0 : ℝ) ≤ invRange R m := by
    unfold invRange; positivity
  have h := VNear.mulVec (Z := Y⁻¹) (F := 2 * B ^ 2 * δ) hrnear hrsup (band_repeated hS hn hs0 hs1 hg)
    (Bd.of_norm hg.rinv) (by positivity) (by positivity) hB0 (by positivity) hn.sizes.site
  rw [← hΔr] at h
  intro x hx
  refine (h x hx).trans ?_
  have h1 : 2 * B ^ 8 * e * δ ≤ B ^ 9 * e := by
    have h2 : 2 * (B ^ 8 * e * δ) ≤ B * (B ^ 8 * e * 1) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hδ1 (by positivity)) (by positivity) hB0
    linear_combination h2
  have h3 : B ^ 9 * e ≤ B ^ 16 * e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) he
  have h4 : 2 * (B ^ 16 * (e + δ ^ 2)) ≤ B ^ 17 * (e + δ ^ 2) := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith)
      (show 0 ≤ B ^ 16 * (e + δ ^ 2) by positivity)
    linear_combination this
  have h5 : 0 ≤ B ^ 16 * δ ^ 2 := by positivity
  linear_combination h1 + h3 + h4 + h5

/-- The localized change of the resolvent. -/
lemma moved_res (hS : IsWalk S) (hn : Num Λ M B δ R e Cf β₀ c' C ε₀ m) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hg : Good S s B Cf R e H z g) (hg' : Good S s B Cf R e H' z g') (hE : ‖H' - H‖ ≤ δ)
    (hEn : Near (opos Λ M) Q 1 0 (H' - H)) (hclose : ∀ x, ‖g' x - g x‖ ≤ 4 * B ^ 4 * δ)
    (htr : VNear Q (1 + 2 * R + invRange R m) (B ^ 17 * (e + δ ^ 2)) (g' - g)) :
    Near (opos Λ M) Q (2 + 4 * R + invRange R m) (B ^ 22 * (e + δ ^ 2))
      (shiftedResolvent H' S s z g' - shiftedResolvent H S s z g) := by
  have hB := hn.one_le
  have hB100 := hn.sizes.big
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have he := hn.err
  have hδ := hn.sizes.pos
  have hR : (0 : ℝ) ≤ R := by linarith [hn.range]
  set G := shiftedResolvent H S s z g with hG
  set G' := shiftedResolvent H' S s z g' with hG'
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  have hτn : ‖τ‖ ≤ 1 := by rw [hτ, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs1
  have hGn : ‖G‖ ≤ B := hg.res
  have hG'n : ‖G'‖ ≤ B := hg'.res
  set ρ := 1 + 2 * R + invRange R m with hρ
  have hW : (0 : ℝ) ≤ invRange R m := by
    unfold invRange; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  set η := B ^ 17 * (e + δ ^ 2) with hη
  have hη0 : 0 ≤ η := by positivity
  set v := cplx S *ᵥ (g' - g) with hv
  have hvsup : ∀ x, ‖v x‖ ≤ 4 * B ^ 4 * δ := hS.norm_mulVec hclose
  set E := shiftedArg H' S s z g' - shiftedArg H S s z g with hEd
  have hE2 : E = (H' - H) - τ • orbDiag v := by rw [hEd, shiftedArg_sub, ← hτ]
  have hEsup : ‖E‖ ≤ 1 := by
    rw [hE2]
    refine (norm_sub_le _ _).trans ?_
    have h1 : δ ≤ B ^ 4 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hB)
    have h2 : ‖τ • (orbDiag v : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 4 * B ^ 4 * δ := by
      rw [norm_smul]
      exact (mul_le_mul hτn (norm_orbDiag_le hvsup (by positivity)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h5 := hn.sizes.pow_mul (k := 4) (by norm_num)
    linarith [hn.sizes.inv_le]
  have hEnear : Near (opos Λ M) Q (ρ + 1) η E := by
    have h1 : Near (opos Λ M) Q (ρ + 1) 0 (H' - H) := hEn.mono (by linarith) le_rfl
    have h2 := Near.smul (near_orbDiag (M := M) (hS.vnear_mulVec htr) hη0) hτn zero_le_one
    have h3 := h1.add h2.neg
    rw [hE2, sub_eq_add_neg]
    exact h3.mono le_rfl (le_of_eq (by ring))
  have hGE := Near.band_mul (Q := Q) hEnear hg.band (Bd.of_norm hEsup) (Bd.of_norm hGn) hη0 he zero_le_one hB0 hR
    hn.sizes.orb
  have hGEbd := Bd.mul (Bd.of_norm hGn) (Bd.of_norm hEsup) hB0 zero_le_one hn.sizes.orb
  have hPnear := Near.mul_band (Q := Q) hGE hg'.band hGEbd (Bd.of_norm hG'n) (by positivity) he (by positivity) hB0 hR
    hn.sizes.orb
  have e1 : G' - G = -(G * E * G') := by
    rw [hEd]
    exact inv_sub_inv_eq hg.unit hg'.unit
  rw [e1]
  refine hPnear.neg.mono (le_of_eq (by rw [hρ]; ring)) ?_
  have e2 : B * (B * (η * B + 1 * e) * B + B * (B * 1) * e) = B ^ 4 * η + 2 * (B ^ 3 * e) := by ring
  rw [e2, hη]
  have h1 : 2 * (B ^ 3 * e) ≤ B ^ 21 * e := by
    have h2 : 2 * (B ^ 3 * e) ≤ B * (B ^ 3 * e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : B ^ 4 * e ≤ B ^ 21 * e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) he
    linear_combination h2 + h3
  have h4 : 2 * (B ^ 21 * (e + δ ^ 2)) ≤ B ^ 22 * (e + δ ^ 2) := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith)
      (show 0 ≤ B ^ 21 * (e + δ ^ 2) by positivity)
    linear_combination this
  have h5 : 0 ≤ B ^ 21 * δ ^ 2 := by positivity
  linear_combination h1 + h4 + h5

/-- One step at one parameter. -/
lemma moved (hS : IsWalk S) (hn : Num Λ M B δ R e Cf β₀ c' C ε₀ m) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hg : Good S s B Cf R e H z g) (hg' : Good S s B Cf R e H' z g') (hE : ‖H' - H‖ ≤ δ)
    (hEn : Near (opos Λ M) Q 1 0 (H' - H)) (hu : Uniq S s H' z) :
    Moved Q B δ R e m (shiftedResolvent H S s z g) (shiftedResolvent H' S s z g') g g' := by
  have hclose := branch_close hS hs0 hs1 hn.sizes hg.toCore hg'.toCore hE hu
  have htr := moved_trace hS hn hs0 hs1 hg hg' hE hEn hclose
  exact ⟨htr, moved_res hS hn hs0 hs1 hg hg' hE hEn hclose htr⟩

end QD.M9Locality
