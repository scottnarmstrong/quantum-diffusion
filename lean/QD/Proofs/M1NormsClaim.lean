module

public import QD.Statements.M1.M1NormsClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.EnergyForm
public import QD.Lib.DirichletForms
public import QD.Lib.Eigenbasis
public import QD.Lib.Walk

/-!
# Text claim `M1NormsClaim` ((5.31) and the inverse energy)

§5.5. The spectral gap on `𝟙^⊥` of an arbitrary box comes from (5.13) applied on the cube
of side `n` containing it; the rest is the functional calculus of `1 - S`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.M1NormsClaim

open QD.Lib QD.Lib.RelNormForms

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `Re ⟨v, v⟩` is the sum of the squared moduli. -/
lemma re_star_dot_self_eq (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The Poincaré inequality on an arbitrary box, from (5.13) on the cube of side `n` containing it. -/
lemma poincare_box (h₁ : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ lo hi : Fin 3 → ℤ, ∀ m : ℕ, lo ≤ hi → (∀ i, boxSide lo hi i ≤ m) →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ f : box lo hi → ℂ, ∑ x, f x = 0 →
        ∑ x, ‖f x‖ ^ 2 ≤ C₁ * (m : ℝ) ^ 2 * ∑ x, ∑ y, walkMatrix c (box lo hi) x y * ‖f x - f y‖ ^ 2 := by
  obtain ⟨C, c', hC, -, Cm, h⟩ := h₁ cstar hc0 hc12 0 0 (by norm_num) le_rfl (by norm_num) 1 le_rfl 1 one_pos
  refine ⟨C, hC, fun lo hi m hle hm c hc hdeg f hf => ?_⟩
  set hi' : Fin 3 → ℤ := fun i => lo i + m - 1 with hhi'
  have hside : ∀ i, boxSide lo hi' i = m := fun i => by simp only [boxSide, hhi']; ring
  have hhi : hi ≤ hi' := fun i => by
    have := hm i
    simp only [boxSide] at this
    simp only [hhi']
    omega
  have hsub : box lo hi ⊆ box lo hi' := Finset.Icc_subset_Icc_right hhi
  have hP := (h (box lo hi') lo hi' m (hle.trans hhi) rfl (fun i => (hside i).le)
    (fun i => by rw [hside i]; simp) c hc hdeg).2.2.1
  set f' : box lo hi' → ℂ := fun x => if hx : x.1 ∈ box lo hi then f ⟨x.1, hx⟩ else 0 with hf'
  set e : box lo hi ↪ box lo hi' :=
    ⟨fun x => ⟨x.1, hsub x.2⟩, fun x y hxy => Subtype.ext (congrArg (fun z : box lo hi' => z.1) hxy)⟩ with he
  have hfil : (Finset.univ.filter fun x : box lo hi' => x.1 ∈ box lo hi) = Finset.univ.map e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  have hfe : ∀ x : box lo hi, f' (e x) = f x := fun x => by
    change (if hx : x.1 ∈ box lo hi then f ⟨x.1, hx⟩ else 0) = f x
    rw [dite_eq_left x.2]
  have hQ := hP (box lo hi) lo hi hle rfl hsub m (fun i => by exact_mod_cast hm i) f'
  simp only [hfil, Finset.sum_map, hfe, hf, zero_div, sub_zero] at hQ
  refine hQ.trans_eq (congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_))
  by_cases hxy : x = y
  · simp [hxy]
  have hxy' : e x ≠ e y := fun h => hxy (e.injective h)
  have hw : walkMatrix c (box lo hi') (e x) (e y) = walkMatrix c (box lo hi) x y := by
    unfold walkMatrix
    rw [ite_eq_right hxy', ite_eq_right hxy]
    rfl
  rw [hw]

section Spectral

variable {L : Matrix n n ℂ} {γ : ℝ}

/-- Comparison of two functions of `L` on the spectrum, read on a vector. -/
lemma re_cfc_le (g₁ g₂ : ℝ → ℝ) {κ : ℝ} (h : ∀ u ∈ spectrum ℝ L, g₁ u ≤ κ * g₂ u) (f : n → ℂ) :
    (star f ⬝ᵥ (cfc g₁ L *ᵥ f)).re ≤ κ * (star f ⬝ᵥ (cfc g₂ L *ᵥ f)).re := by
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hle : cfc g₁ L ≤ κ • cfc g₂ L := by
    rw [← cfc_smul κ g₂ L (hc _)]
    exact cfc_mono h (hc _) (hc _)
  have := (Matrix.le_iff.1 hle).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, Matrix.smul_mulVec, dotProduct_smul] at this
  simpa using this

/-- A gap on `𝟙^⊥` puts every nonzero point of the spectrum above the gap. -/
lemma eq_zero_or_gap_le (hL : L.PosSemidef) (hL1 : L *ᵥ (fun _ => 1) = 0)
    (hgap : ∀ f : n → ℂ, ∑ x, f x = 0 → γ * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (L *ᵥ f)).re)
    (u : ℝ) (hu : u ∈ spectrum ℝ L) : u = 0 ∨ γ ≤ u := by
  rw [hL.isHermitian.spectrum_real_eq_range_eigenvalues] at hu
  obtain ⟨i, rfl⟩ := hu
  refine or_iff_not_imp_left.2 fun hne => ?_
  set v : n → ℂ := ⇑(hL.isHermitian.eigenvectorBasis i) with hv
  set l := hL.isHermitian.eigenvalues i with hl
  have hLv : L *ᵥ v = l • v := hL.isHermitian.mulVec_eigenvectorBasis i
  have hnorm : ∑ x, ‖v x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hL.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hcol : (fun _ => (1 : ℂ)) ᵥ* L = 0 := by
    have h := congrArg star hL1
    rw [Matrix.star_mulVec, hL.isHermitian.eq, star_zero] at h
    have h1 : star (fun _ : n => (1 : ℂ)) = fun _ => 1 := funext fun _ => by simp
    rwa [h1] at h
  have hsum : ∑ x, v x = 0 := by
    have h : (fun _ => (1 : ℂ)) ⬝ᵥ (L *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, hcol, zero_dotProduct]
    rw [hLv, dotProduct_smul] at h
    have h2 := (smul_eq_zero.1 h).resolve_left hne
    simpa [dotProduct] using h2
  have h := hgap v hsum
  rw [hLv, dotProduct_smul, Complex.smul_re, re_star_dot_self_eq, hnorm] at h
  simpa using h

/-- The indicator of the nonzero spectrum fixes `𝟙^⊥` when the kernel of `L` consists of the constants. -/
lemma cfc_ind_mulVec (hL : L.PosSemidef) (hker : ∀ v : n → ℂ, L *ᵥ v = 0 → ∃ z : ℂ, v = z • fun _ => 1)
    (f : n → ℂ) (hf : ∑ x, f x = 0) : cfc (fun u : ℝ => if u = 0 then 0 else 1) L *ᵥ f = f := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  set Q := cfc (fun u : ℝ => if u = 0 then (1 : ℝ) else 0) L with hQ
  have hPQ : cfc (fun u : ℝ => if u = 0 then 0 else 1) L = 1 - Q := by
    rw [hQ, ← cfc_const_one ℝ L hsa, ← cfc_sub _ _ L (hc _) (hc _)]
    refine cfc_congr fun u _ => ?_
    split_ifs <;> simp
  have hQQ : Q * Q = Q := by
    rw [hQ, ← cfc_mul _ _ L (hc _) (hc _)]
    refine cfc_congr fun u _ => ?_
    split_ifs <;> simp
  have hQh : Qᴴ = Q := cfc_predicate (fun u : ℝ => if u = 0 then (1 : ℝ) else 0) L
  have hLQ : L * Q = 0 := by
    have h : cfc (fun u : ℝ => u) L * Q = cfc (fun _ : ℝ => (0 : ℝ)) L := by
      rw [hQ, ← cfc_mul _ _ L (hc _) (hc _)]
      refine cfc_congr fun u _ => ?_
      split_ifs with h0 <;> simp [h0]
    rwa [cfc_id' ℝ L hsa, cfc_const_zero] at h
  obtain ⟨z, hz⟩ := hker (Q *ᵥ f) (by rw [Matrix.mulVec_mulVec, hLQ, Matrix.zero_mulVec])
  have h0 : star (Q *ᵥ f) ⬝ᵥ (Q *ᵥ f) = 0 := by
    have h : star (Q *ᵥ f) ⬝ᵥ (Q *ᵥ f) = star f ⬝ᵥ (Q *ᵥ f) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hQh, Matrix.mulVec_mulVec, hQQ]
    have h2 : ∑ x, star (f x) = 0 := by rw [← star_sum, hf, star_zero]
    rw [h, hz]
    simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, mul_one, ← Finset.sum_mul, h2, zero_mul]
  rw [hPQ, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_star_self_eq_zero.1 h0, sub_zero]

end Spectral

omit [DecidableEq n] in
/-- Every vector has a constant whose subtraction makes its sum vanish. -/
lemma exists_centred [Nonempty n] (f : n → ℂ) :
    ∃ m : ℂ, ∑ x, (f - m • fun _ => 1 : n → ℂ) x = 0 := by
  refine ⟨(∑ x, f x) / Fintype.card n, ?_⟩
  have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, sub_self]

omit [DecidableEq n] in
/-- The form of a centred vector is at most the form of the vector. -/
lemma re_form_centred_le {E : Matrix n n ℂ} (hE : E.PosSemidef) {r : ℂ} (hE1 : E *ᵥ (fun _ => 1) = r • fun _ => 1)
    (f₀ : n → ℂ) (hf₀ : ∑ x, f₀ x = 0) (m : ℂ) :
    (star f₀ ⬝ᵥ (E *ᵥ f₀)).re ≤
      (star (f₀ + m • fun _ => 1) ⬝ᵥ (E *ᵥ (f₀ + m • fun _ => 1))).re := by
  set o : n → ℂ := fun _ => 1 with ho
  have ho1 : star o = o := funext fun _ => by simp [ho]
  have h1 : star f₀ ⬝ᵥ o = 0 := by
    simp only [dotProduct, ho, mul_one, Pi.star_apply, ← star_sum, hf₀, star_zero]
  have h2 : star o ⬝ᵥ (E *ᵥ f₀) = 0 := by
    have h : star (E *ᵥ o) = star o ᵥ* E := by rw [Matrix.star_mulVec, hE.isHermitian.eq]
    rw [Matrix.dotProduct_mulVec, ← h, hE1, star_smul, smul_dotProduct, ho1]
    have h3 : o ⬝ᵥ f₀ = 0 := by simp only [dotProduct, ho, one_mul, hf₀]
    rw [h3, smul_zero]
  have h4 : star f₀ ⬝ᵥ (E *ᵥ (m • o)) = 0 := by
    rw [Matrix.mulVec_smul, hE1, dotProduct_smul, dotProduct_smul, h1, smul_zero, smul_zero]
  have h5 : star (m • o) ⬝ᵥ (E *ᵥ f₀) = 0 := by
    rw [star_smul, smul_dotProduct, h2, smul_zero]
  have h6 := hE.re_dotProduct_nonneg (m • o)
  rw [star_add, add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add, h4, h5, add_zero, zero_add,
    Complex.add_re]
  exact le_add_of_nonneg_right h6

omit [DecidableEq n] in
/-- A matrix with vanishing sums pairs only the centred parts. -/
lemma form_centred_eq {Y : Matrix n n ℂ} (hY : HasZeroSums Y) (f₀ w₀ : n → ℂ) (m m' : ℂ) :
    star (f₀ + m • fun _ => 1) ⬝ᵥ (Y *ᵥ (w₀ + m' • fun _ => 1)) = star f₀ ⬝ᵥ (Y *ᵥ w₀) := by
  set o : n → ℂ := fun _ => 1 with ho
  have ho1 : star o = o := funext fun _ => by simp [ho]
  have h1 : Y *ᵥ (w₀ + m' • o) = Y *ᵥ w₀ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hY.1, smul_zero, add_zero]
  have h2 : star o ⬝ᵥ (Y *ᵥ w₀) = 0 := by
    rw [ho1, Matrix.dotProduct_mulVec, hY.2, zero_dotProduct]
  rw [h1, star_add, add_dotProduct, star_smul, smul_dotProduct, h2, smul_zero, add_zero]

omit [DecidableEq n] in
/-- A bound `‖f‖² ≤ κ ⟨f, E f⟩` turns into a bound of the Euclidean length by the form length. -/
lemma nv_le_of_sum_le {E : Matrix n n ℂ} {κ : ℝ} (hκ : 0 ≤ κ) {f₀ f : n → ℂ}
    (h : ∑ x, ‖f₀ x‖ ^ 2 ≤ κ * (star f ⬝ᵥ (E *ᵥ f)).re) : nv f₀ ≤ √κ * formLen E f := by
  unfold nv formLen
  rw [← Real.sqrt_mul hκ]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact h

/-- **Text claim `M1NormsClaim`**, §5.5. -/
theorem proof : QD.M1Walk.Stmt → QD.WalkScalarClaim.Stmt → QD.M1NormsClaim.Stmt := by
  intro h₁ _ cstar hc0 hc12
  obtain ⟨C₁, hC₁, hpoin⟩ := poincare_box h₁ hc0 hc12
  refine ⟨1 + 2 * C₁, by linarith, ?_⟩
  intro Λ lo hi N hle hΛ hN c hc hdeg a τ τ' ha hτ' hττ' haτ' S ℰ ℰ'
  have hτ : 0 ≤ τ := hτ'.trans hττ'
  have haτ : 0 < a + τ := by linarith
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hN1 : 1 ≤ N := by
    have h1 := hN 0
    have h2 : lo 0 ≤ hi 0 := hle 0
    simp only [boxSide] at h1
    omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hΛne : Nonempty Λ := ⟨⟨lo, hΛ ▸ Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩⟩
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hnn hdeg
  set L : Matrix Λ Λ ℂ := 1 - cplx S with hLdef
  have hker : ∀ v : Λ → ℂ, L *ᵥ v = 0 → ∃ z : ℂ, v = z • fun _ => 1 := fun v hv =>
    (QD.Lib.EnergyForm.walk_ker_iff hc0 ⟨lo, hi, hle, hΛ⟩ hc hdeg v).1 hv
  have hL1 : L *ᵥ (fun _ => 1) = 0 :=
    (QD.Lib.EnergyForm.walk_ker_iff hc0 ⟨lo, hi, hle, hΛ⟩ hc hdeg _).2 ⟨1, (one_smul ℂ _).symm⟩
  set γ : ℝ := (2 * C₁ * (N : ℝ) ^ 2)⁻¹ with hγdef
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 → γ * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (L *ᵥ f)).re := by
    subst hΛ
    intro f hf
    have h := hpoin lo hi N hle hN c hc hdeg f hf
    rw [QD.Lib.DirichletForms.dirichlet_eq _ QD.Lib.Walk.walkMatrix_symm QD.Lib.Walk.walkMatrix_row_sum] at h
    rw [hγdef, inv_mul_le_iff₀ (by positivity)]
    exact h.trans_eq (by rw [hLdef]; ring)
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hspec : ∀ u ∈ spectrum ℝ L, 0 ≤ u := fun u hu =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hu
  have hsplit := eq_zero_or_gap_le hL hL1 hgap
  set g : ℝ → ℝ → ℝ := fun t u => (u + a) / (u + (a + t)) with hg
  have hEg : ∀ t : ℝ, 0 < a + t → energyForm S t a = cfc (g t) L := fun t ht =>
    (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a ht).2
  have hℰ : ℰ = cfc (g τ) L := hEg τ haτ
  have hℰ' : ℰ' = cfc (g τ') L := hEg τ' haτ'
  have hg0 : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ spectrum ℝ L, 0 ≤ g t u := fun t ht u hu =>
    div_nonneg (add_nonneg (hspec u hu) ha) (add_nonneg (hspec u hu) (add_nonneg ha ht))
  have hpsd : ∀ t : ℝ, 0 ≤ t → (cfc (g t) L).PosSemidef := fun t ht => by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg (hg0 t ht)
  have hone : ∀ t : ℝ, 0 < a + t → cfc (g t) L *ᵥ (fun _ => 1) = ((a : ℂ) / ((a + t : ℝ) : ℂ)) • fun _ => 1 := by
    intro t ht
    rw [← hEg t ht]
    have hunit := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a ht).1
    set B := L + ((a + t : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) with hB
    have hBo : B *ᵥ (fun _ => 1) = ((a + t : ℝ) : ℂ) • fun _ => 1 := by
      rw [hB, Matrix.add_mulVec, hL1, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hb : ((a + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hinv : B⁻¹ *ᵥ (fun _ => 1) = ((a + t : ℝ) : ℂ)⁻¹ • fun _ => 1 := by
      have h := congrArg (fun v => ((a + t : ℝ) : ℂ)⁻¹ • (B⁻¹ *ᵥ v)) hBo
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
        Matrix.one_mulVec, Matrix.mulVec_smul, inv_smul_smul₀ hb] at h
      exact h.symm
    change ((L + (a : ℂ) • 1) * B⁻¹) *ᵥ (fun _ => 1) = _
    rw [← Matrix.mulVec_mulVec, hinv, Matrix.mulVec_smul, Matrix.add_mulVec, hL1, zero_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, div_eq_inv_mul]
  set χ : ℝ → ℝ := fun u => if u = 0 then 0 else 1 with hχ
  have hP : ∀ f : Λ → ℂ, ∑ x, f x = 0 → cfc χ L *ᵥ f = f := cfc_ind_mulVec hL hker
  set κ : ℝ := 1 + (1 + 2 * C₁) * τ * (N : ℝ) ^ 2 with hκdef
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  have hτγ : τ / γ = 2 * C₁ * τ * (N : ℝ) ^ 2 := by rw [hγdef, div_inv_eq_mul]; ring
  -- the inverse on `𝟙^⊥`
  have hperp : ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ κ * (star f ⬝ᵥ (cfc (g τ) L *ᵥ f)).re := by
    intro f hf
    have h := re_cfc_le χ (g τ) (L := L) (κ := κ) (fun u hu => ?_) f
    · rwa [hP f hf, re_star_dot_self_eq] at h
    rcases eq_or_ne u 0 with h0 | h0
    · rw [hχ]
      simp only [h0, ite_true]
      exact mul_nonneg hκ0 (h0 ▸ hg0 τ hτ u hu)
    have hγu := (hsplit u hu).resolve_left h0
    have hu0 : 0 < u := hγ.trans_le hγu
    rw [hχ]
    simp only [h0, ite_false, hg]
    rw [← mul_div_assoc, one_le_div (by linarith)]
    have h1 : τ ≤ τ / γ * (u + a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      exact mul_le_mul_of_nonneg_left (by linarith) hτ
    have h2 : τ / γ ≤ (1 + 2 * C₁) * τ * (N : ℝ) ^ 2 := by
      rw [hτγ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hτ) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hu0.le ha)
    rw [hκdef]
    linear_combination h1 + h3
  -- decomposition into the mean and the centred part
  have hcentre : ∀ f : Λ → ℂ, ∃ f₀ : Λ → ℂ, ∃ m : ℂ, ∑ x, f₀ x = 0 ∧ f = f₀ + m • fun _ => 1 := by
    intro f
    obtain ⟨m, hm⟩ := exists_centred f
    exact ⟨_, m, hm, (sub_add_cancel _ _).symm⟩
  -- the lower bound of `ℰ` on every vector when `a ≥ n⁻²`
  have hfloor : (N : ℝ) ^ (-(2 : ℤ)) ≤ a → 0 < a ∧ τ ≤ τ * (N : ℝ) ^ 2 * a := by
    intro h
    have hpos : (0 : ℝ) < (N : ℝ) ^ (-(2 : ℤ)) := zpow_pos hN0 _
    have h1 : 1 ≤ (N : ℝ) ^ 2 * a := by
      rw [zpow_neg, zpow_ofNat, inv_le_iff_one_le_mul₀' (by positivity)] at h
      exact h
    refine ⟨hpos.trans_le h, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    linear_combination h2
  have hCτ : τ * (N : ℝ) ^ 2 ≤ (1 + 2 * C₁) * τ * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hτ (by linarith)) (sq_nonneg _)
  refine ⟨fun han => ?_, fun f hf => ?_, fun Y hY => ⟨?_, ?_⟩, fun han Y => ?_⟩
  · obtain ⟨ha0, haN⟩ := hfloor han
    have hgne : ∀ u ∈ spectrum ℝ L, g τ u ≠ 0 := fun u hu => by
      have hu0 := hspec u hu
      exact (div_pos (by linarith) (by linarith)).ne'
    have hunit : IsUnit ℰ := by
      rw [hℰ]
      exact (isUnit_cfc_iff _ L (hcont _) hsa).2 hgne
    refine ⟨hunit, ?_⟩
    have hinv : ℰ⁻¹ = cfc (fun u => (g τ u)⁻¹) L := by
      rw [Matrix.nonsing_inv_eq_ringInverse, hℰ, cfc_inv (g τ) L hgne (hcont _) hsa]
    change ‖ℰ⁻¹‖ ≤ _
    rw [hinv]
    refine norm_cfc_le (by positivity) fun u hu => ?_
    have hu0 := hspec u hu
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hg0 τ hτ u hu))]
    change ((u + a) / (u + (a + τ)))⁻¹ ≤ _
    rw [inv_div, div_le_iff₀ (by linarith)]
    have h1 : τ * (N : ℝ) ^ 2 * a ≤ τ * (N : ℝ) ^ 2 * (u + a) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hτ (sq_nonneg _))
    linear_combination haN + h1
  · rw [hℰ]
    exact hperp f hf
  · rw [mul_comm]
    refine relNorm_le_of_norm_form_le (mul_nonneg (norm_nonneg _) hκ0) fun f w => ?_
    obtain ⟨f₀, m, hf₀, rfl⟩ := hcentre f
    obtain ⟨w₀, m', hw₀, rfl⟩ := hcentre w
    have hlen : ∀ v : Λ → ℂ, ∑ x, v x = 0 → ∀ k : ℂ, nv v ≤ √κ * formLen ℰ (v + k • fun _ => 1) := by
      intro v hv k
      rw [hℰ]
      refine nv_le_of_sum_le hκ0 ((hperp v hv).trans (mul_le_mul_of_nonneg_left ?_ hκ0))
      exact re_form_centred_le (hpsd τ hτ) (hone τ haτ) v hv k
    rw [form_centred_eq hY]
    refine (QD.Lib.dot_le Y f₀ w₀).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hlen f₀ hf₀ m) (norm_nonneg _)) (hlen w₀ hw₀ m')
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _)))).trans_eq ?_
    change _ = ‖Y‖ * κ * formLen ℰ _ * formLen ℰ _
    linear_combination (‖Y‖ * formLen ℰ (f₀ + m • fun _ => 1) * formLen ℰ (w₀ + m' • fun _ => 1)) *
      Real.mul_self_sqrt hκ0
  · set κ' : ℝ := 1 + (1 + 2 * C₁) * (N : ℝ) ^ 2 * (τ - τ') with hκ'def
    have hd : 0 ≤ τ - τ' := sub_nonneg.2 hττ'
    have hκ'0 : 0 < κ' := by
      have : 0 ≤ (1 + 2 * C₁) * (N : ℝ) ^ 2 * (τ - τ') := mul_nonneg (by positivity) hd
      rw [hκ'def]
      linarith
    rcases eq_or_ne (relNorm ℰ' Y) ⊤ with htop | htop
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ'0).ne']
      exact le_top
    set r := (relNorm ℰ' Y).toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hrY : relNorm ℰ' Y = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hrY, ← ENNReal.ofReal_mul hκ'0.le]
    refine relNorm_le_of_norm_form_le (mul_nonneg hκ'0.le hr0) fun f w => ?_
    obtain ⟨f₀, m, hf₀, rfl⟩ := hcentre f
    obtain ⟨w₀, m', hw₀, rfl⟩ := hcentre w
    have hlen : ∀ v : Λ → ℂ, ∑ x, v x = 0 → ∀ k : ℂ, formLen ℰ' v ≤ √κ' * formLen ℰ (v + k • fun _ => 1) := by
      intro v hv k
      unfold formLen
      rw [← Real.sqrt_mul hκ'0.le, hℰ, hℰ']
      refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_left
        (re_form_centred_le (hpsd τ hτ) (hone τ haτ) v hv k) hκ'0.le))
      have h := re_cfc_le (fun u => g τ' u * χ u) (g τ) (L := L) (κ := κ') (fun u hu => ?_) v
      · rwa [cfc_mul _ _ L (hcont _) (hcont _), ← Matrix.mulVec_mulVec, hP v hv] at h
      rcases eq_or_ne u 0 with h0 | h0
      · rw [hχ]
        simp only [h0, ite_true, mul_zero]
        exact mul_nonneg hκ'0.le (h0 ▸ hg0 τ hτ u hu)
      have hγu := (hsplit u hu).resolve_left h0
      have hu0 : 0 < u := hγ.trans_le hγu
      rw [hχ]
      simp only [h0, ite_false, mul_one, hg]
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      have h1 : τ - τ' ≤ (τ - τ') / γ * (u + (a + τ')) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
        exact mul_le_mul_of_nonneg_left (by linarith) hd
      have h2 : (τ - τ') / γ ≤ (1 + 2 * C₁) * (N : ℝ) ^ 2 * (τ - τ') := by
        rw [hγdef, div_inv_eq_mul, mul_comm (τ - τ')]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hd
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hu0.le (add_nonneg ha hτ'))
      have h4 : u + (a + τ) ≤ κ' * (u + (a + τ')) := by
        rw [hκ'def]
        linear_combination h1 + h3
      exact (mul_le_mul_of_nonneg_left h4 (add_nonneg hu0.le ha)).trans_eq (by ring)
    rw [form_centred_eq hY]
    refine (norm_form_le_of_relNorm_le hr0 hrY.le f₀ w₀).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hlen f₀ hf₀ m) hr0) (hlen w₀ hw₀ m') (formLen_nonneg _ _)
      (mul_nonneg hr0 (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _)))).trans_eq ?_
    linear_combination (r * formLen ℰ (f₀ + m • fun _ => 1) * formLen ℰ (w₀ + m' • fun _ => 1)) *
      Real.mul_self_sqrt hκ'0.le
  · obtain ⟨ha0, haN⟩ := hfloor han
    have hall : ∀ v : Λ → ℂ, ∑ x, ‖v x‖ ^ 2 ≤ κ * (star v ⬝ᵥ (cfc (g τ) L *ᵥ v)).re := by
      intro v
      have h := re_cfc_le (fun _ => (1 : ℝ)) (g τ) (L := L) (κ := κ) (fun u hu => ?_) v
      · rwa [cfc_const_one ℝ L hsa, Matrix.one_mulVec, re_star_dot_self_eq] at h
      have hu0 := hspec u hu
      change 1 ≤ κ * ((u + a) / (u + (a + τ)))
      rw [← mul_div_assoc, one_le_div (by linarith)]
      have h1 : τ * (N : ℝ) ^ 2 * a ≤ (1 + 2 * C₁) * τ * (N : ℝ) ^ 2 * (u + a) :=
        mul_le_mul hCτ (by linarith) ha (mul_nonneg (mul_nonneg (by positivity) hτ) (sq_nonneg _))
      rw [hκdef]
      linear_combination haN + h1
    rw [mul_comm]
    refine relNorm_le_of_norm_form_le (mul_nonneg (norm_nonneg _) hκ0) fun f w => ?_
    have hlen : ∀ v : Λ → ℂ, nv v ≤ √κ * formLen ℰ v := fun v => by
      rw [hℰ]
      exact nv_le_of_sum_le hκ0 (hall v)
    refine (QD.Lib.dot_le Y f w).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hlen f) (norm_nonneg _)) (hlen w) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _)))).trans_eq ?_
    change _ = ‖Y‖ * κ * formLen ℰ _ * formLen ℰ _
    linear_combination (‖Y‖ * formLen ℰ f * formLen ℰ w) * Real.mul_self_sqrt hκ0

end QD.M1NormsClaim
