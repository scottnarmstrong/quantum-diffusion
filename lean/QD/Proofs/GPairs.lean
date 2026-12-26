module

public import QD.Statements.M5.GPairs
public import QD.Statements.M1.M1Walk
public import QD.Lib.Semicircle
public import QD.Lib.PropagationShared
public import QD.Lib.Resolvent
public import QD.Proofs.GPairs.Analytic
public import QD.Proofs.GPairs.Matrix

/-!
# Lemma 9.13 (Local pairs) 

The potential `w = k⁻²K⁺𝟙_{A'}` is bounded below on dense subsets of the neighbouring cell by the test function
`f²/(w + ε)` and the Poincaré inequality of Lemma 5.5 (`QD.GPairs.sum_potential_ge`); the hypothesis on `X⁺ - K⁺`
transfers the bound to `G_a`, and the resolvent identity on the rows of `Q ∪ Q'` transfers it to `G_Ω`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.GPairs

/-- Two cubes of side `k` sharing a face form a box with sides at most `2k`. -/
lemma exists_box_union (a₀ : Fin 3 → ℤ) (i : Fin 3) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ (∀ j, boxSide lo hi j ≤ 2 * (k : ℤ)) ∧
      cube a₀ k ∪ cube (a₀ + (sg * k) • coordVec i) k = box lo hi := by
  set p : Fin 3 → ℤ := fun j => if j = i ∧ sg = -1 then -(k : ℤ) else 0 with hp
  set q : Fin 3 → ℤ := fun j => if j = i ∧ sg = 1 then (k : ℤ) else 0 with hq
  have hv : ∀ j, (a₀ + (sg * k) • coordVec i : Fin 3 → ℤ) j = a₀ j + p j + q j := by
    intro j
    rw [Pi.add_apply, Pi.smul_apply, coordVec, Pi.single_apply, add_assoc]
    congr 1
    rcases hsg with h | h <;> by_cases hj : j = i <;> simp [hp, hq, h, hj]
  have hpq : ∀ j, (p j = 0 ∧ q j = 0 ∧ j ≠ i) ∨ (j = i ∧ p j = 0 ∧ q j = k) ∨ (j = i ∧ p j = -(k : ℤ) ∧ q j = 0) := by
    intro j
    rcases hsg with h | h <;> by_cases hj : j = i <;> simp [hp, hq, h, hj]
  refine ⟨fun j => a₀ j + 1 + p j, fun j => a₀ j + k + q j, fun j => ?_, fun j => ?_, ?_⟩
  · have := hpq j
    dsimp only
    omega
  · have := hpq j
    unfold boxSide
    dsimp only
    omega
  ext x
  simp only [cube, Finset.mem_union, QD.Lib.Box.mem_box_iff, hv]
  constructor
  · rintro (h | h) j <;> have h1 := h j <;> have h2 := hpq j <;> omega
  · intro h
    have hother : ∀ j, j ≠ i → a₀ j + 1 ≤ x j ∧ x j ≤ a₀ j + k ∧ p j = 0 ∧ q j = 0 := by
      intro j hj
      have h1 := h j
      have h2 := hpq j
      have h3 : p j = 0 ∧ q j = 0 := by
        rcases h2 with h2 | h2 | h2
        exacts [⟨h2.1, h2.2.1⟩, absurd h2.1 hj, absurd h2.1 hj]
      omega
    by_cases hx : a₀ i + 1 ≤ x i ∧ x i ≤ a₀ i + k
    · refine Or.inl fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact hx
      · exact ⟨(hother j hj).1, (hother j hj).2.1⟩
    · refine Or.inr fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · have h1 := h j
        have h2 := hpq j
        have h3 : j ≠ j → False := fun h => h rfl
        omega
      · have := hother j hj
        omega

/-- A sum over the orbitals of `A`, as a set of coordinates of the compression to the orbitals of `B ⊇ A`. -/
lemma sum_orbitals_sub {σ β : Type*} [DecidableEq σ] [AddCommMonoid β] {M : ℕ} {A B : Finset σ} (h : A ⊆ B)
    (f : σ × Fin M → β) :
    ∑ i : ((orbitalsOf M A).subtype (· ∈ orbitalsOf M B)), f i.1.1 = ∑ x ∈ A, ∑ a, f (x, a) := by
  rw [Finset.sum_coe_sort ((orbitalsOf M A).subtype (· ∈ orbitalsOf M B)) fun i => f i.1,
    Finset.sum_subtype_of_mem f fun p hp => ?_]
  · exact Finset.sum_product _ _ _
  · exact Finset.mem_product.2 ⟨h (Finset.mem_product.1 hp).1, Finset.mem_univ _⟩

/-- The semicircle value at `z = E + ik⁻²` (proof of Lemma 9.13): `|msc|⁻² - 1 = k⁻²/Im msc`, with `Im msc` bounded
below. -/
lemma msc_data {A E η : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hη : 0 < η) (hη1 : η ≤ 1) {z : ℂ} (hre : z.re = E)
    (him : z.im = η) :
    √((4 - A ^ 2) / 64) ≤ (scStieltjes z).im ∧ 0 < (scStieltjes z).im ∧
      walkLambda (scStieltjes z) (conj (scStieltjes z)) = ((1 + η / (scStieltjes z).im : ℝ) : ℂ) := by
  have hz : 0 < z.im := him ▸ hη
  have hpos := QD.Lib.PropagationShared.im_scStieltjes_pos' hz
  have hroot : scStieltjes z * scStieltjes z + z * scStieltjes z + 1 = 0 := by
    have h := (QD.Lib.Semicircle.scStieltjes_equation hz).1
    have h0 : scStieltjes z ≠ 0 := fun h0 => by
      rw [h0] at hpos
      simp at hpos
    field_simp at h
    linear_combination h
  obtain ⟨-, h2, h3⟩ := QD.Lib.Semicircle.root_bounds (A := A) hroot (hre ▸ hE) hA (by rwa [abs_of_pos hz, him])
    (mul_nonneg hz.le hpos.le) hpos.ne'
  refine ⟨(Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq hpos.le), hpos, ?_⟩
  rw [walkLambda, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_inv, h2, abs_of_pos hz, abs_of_pos hpos,
    him]

variable {Λ : Finset (Fin 3 → ℤ)} {cd : Cond} {M : ℕ}

/-- At `λ = 1 + η/I > 1` the walk resolvent is a genuine real inverse, and `K⁺𝟙_{S'} = k²w` for the potential `w ≥ 0` of
the proof of Lemma 9.13. -/
lemma exists_potential (hcd : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {η I k : ℝ} (hη : 0 < η) (hI : 0 < I)
    (hk : k ^ 2 * η = 1) {m : ℂ} (hlam : walkLambda m (conj m) = ((1 + η / I : ℝ) : ℂ)) :
    IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - ((1 : ℝ) : ℂ) • cplx (walkMatrix cd Λ)) ∧
      ∀ S' : Finset Λ, ∃ w : Λ → ℝ, (∀ x, 0 ≤ w x) ∧
        (∀ x, w x / I + k ^ 2 * ∑ y, walkMatrix cd Λ x y * (w x - w y) = if x ∈ S' then 1 else 0) ∧
        ∀ x, ∑ y ∈ S', walkKernel (walkMatrix cd Λ) 1 m (conj m) x y = ((k ^ 2 * w x : ℝ) : ℂ) := by
  set S := walkMatrix cd Λ with hSdef
  set μ : ℝ := 1 + η / I with hμdef
  have hμ : 1 < μ := lt_add_of_pos_right _ (div_pos hη hI)
  set N : Matrix Λ Λ ℝ := μ • 1 - S with hNdef
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcd hdeg
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hNv : ∀ (v : Λ → ℝ) x, (N *ᵥ v) x = μ * v x - ∑ y, S x y * v y := fun v x => by
    rw [hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hmax : ∀ v : Λ → ℝ, (∀ x, 0 ≤ (N *ᵥ v) x) → ∀ x, 0 ≤ v x := fun v hv x =>
    nonneg_of_walk_nonneg S hSnn hSrow hμ v (fun y => hNv v y ▸ hv y) x
  have hNu : IsUnit N := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun v v' h => ?_
    have h1 : N *ᵥ (v - v') = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have h2 : N *ᵥ (v' - v) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    funext x
    have h3 := hmax (v - v') (fun y => by rw [h1]; exact le_rfl) x
    have h4 := hmax (v' - v) (fun y => by rw [h2]; exact le_rfl) x
    rw [Pi.sub_apply] at h3 h4
    linarith
  have hNN : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hNu)
  have hcN : walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - ((1 : ℝ) : ℂ) • cplx S = cplx N := by
    rw [hlam]
    ext x y
    rcases eq_or_ne x y with rfl | h
    · simp [cplx, hNdef]
    · simp [cplx, hNdef, h]
  have hcNN : cplx N * cplx N⁻¹ = 1 := by
    have h := congrArg (fun Z : Matrix Λ Λ ℝ => Z.map Complex.ofRealHom) hNN
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have hK : walkKernel S 1 m (conj m) = cplx N⁻¹ := by
    rw [walkKernel, hcN]
    exact Matrix.inv_eq_right_inv hcNN
  refine ⟨hcN ▸ (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hcNN), fun S' => ?_⟩
  set χ : Λ → ℝ := fun x => if x ∈ S' then 1 else 0 with hχ
  set w : Λ → ℝ := η • (N⁻¹ *ᵥ χ) with hw
  have hNw : ∀ x, μ * w x - ∑ y, S x y * w y = η * χ x := fun x => by
    rw [← hNv, hw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNN, Matrix.one_mulVec]
    rfl
  refine ⟨w, hmax w fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hNv, hNw]
    refine mul_nonneg hη.le ?_
    simp only [hχ]
    split_ifs <;> norm_num
  · have h1 : ∑ y, S x y * (w x - w y) = w x - ∑ y, S x y * w y := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSrow, one_mul]
    have h3 : w x / I = k ^ 2 * ((μ - 1) * w x) := by
      rw [hμdef, add_sub_cancel_left]
      linear_combination (-(w x / I)) * hk
    change _ = χ x
    rw [h1, h3]
    linear_combination (k ^ 2) * hNw x + χ x * hk
  · have h2 : (N⁻¹ *ᵥ χ) x = ∑ y ∈ S', N⁻¹ x y := by
      simp only [hχ, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h3 : k ^ 2 * w x = ∑ y ∈ S', N⁻¹ x y := by
      rw [hw, Pi.smul_apply, smul_eq_mul, h2, ← mul_assoc, hk, one_mul]
    rw [h3, Complex.ofReal_sum, hK]
    rfl

/-- proof of Lemma 9.13: the hypothesis on `X⁺ - K⁺`, applied to the two indicators, transfers the lower bound to
`G_a`. -/
lemma blockSum_lower (hM : 1 ≤ M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (K : Matrix Λ Λ ℂ) (S'' S' : Finset Λ)
    {c k : ℝ} (hk : 0 < k) (hc : 0 < c) (w : Λ → ℝ) (hX : matOpNorm (twoRes G Gᴴ - K) ≤ c * k ^ 2)
    (hK : ∀ x, ∑ y ∈ S', K x y = ((k ^ 2 * w x : ℝ) : ℂ)) (hlow : 3 * c * k ^ 3 ≤ ∑ x ∈ S'', w x)
    (h'' : (S''.card : ℝ) ≤ k ^ 3) (h' : (S'.card : ℝ) ≤ k ^ 3) :
    2 * (c * M * k ^ 5) ≤ ∑ x ∈ S'', ∑ y ∈ S', ∑ α, ∑ β, ‖G (x, α) (y, β)‖ ^ 2 := by
  set T₂ : ℝ := ∑ x ∈ S'', ∑ y ∈ S', ∑ α, ∑ β, ‖G (x, α) (y, β)‖ ^ 2 with hT₂
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hXsum : ∑ x ∈ S'', ∑ y ∈ S', twoRes G Gᴴ x y = (((M : ℝ)⁻¹ * T₂ : ℝ) : ℂ) := by
    simp only [hT₂, Finset.mul_sum (a := (M : ℝ)⁻¹), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [QD.Lib.Resolvent.twoRes_conjTranspose]
    simp only [Finset.mul_sum, Complex.ofReal_sum]
  have hKsum : ∑ x ∈ S'', ∑ y ∈ S', K x y = ((k ^ 2 * ∑ x ∈ S'', w x : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => hK x
  have hcards : √S''.card * √S'.card ≤ k ^ 3 := by
    refine (mul_le_mul (Real.sqrt_le_sqrt h'') (Real.sqrt_le_sqrt h') (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  have h2 : ‖twoRes G Gᴴ - K‖ ≤ c * k ^ 2 := by
    unfold matOpNorm at hX
    rw [Matrix.cstar_norm_def]
    exact hX
  have h3 := (norm_sum_entries_le (twoRes G Gᴴ - K) S'' S').trans (mul_le_mul h2 hcards (by positivity) (by positivity))
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib] at h3
  rw [hXsum, hKsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := (le_abs_self _).trans ((abs_sub_comm _ _).trans_le h3)
  have h5 : c * k ^ 2 * k ^ 3 = c * k ^ 5 := by ring
  have h6 := mul_le_mul_of_nonneg_left hlow (sq_nonneg k)
  have h7 : k ^ 2 * (3 * c * k ^ 3) = 3 * (c * k ^ 5) := by ring
  have h8 : 2 * c * k ^ 5 ≤ (M : ℝ)⁻¹ * T₂ := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hM0] at h8
  linear_combination h8

/-- proof of Lemma 9.13: the resolvent identity and the block decay bound `G_Ω - (G_a)_{ΩΩ}` on rows over
`R`. -/
lemma norm_error_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} {k : ℝ} (hk : 4 ≤ k)
    (hz : z.im = (k ^ 2)⁻¹) (Ωa Ωp R : Finset Λ)
    (h0 : ∀ x y : Λ, x ∈ Ωa → y ∉ Ωp → block H x y = 0) (hΩp : (Ωp.card : ℝ) ≤ k ^ 4)
    (hR : (R.card : ℝ) ≤ 2 * k ^ 3)
    (hHoff : ‖rectBlock H (orbitalsOf M Ωa) (orbitalsOf M (Ωp \ Ωa))‖ ≤ k)
    (hG : ∀ x ∈ R, ∀ y ∈ Ωp \ Ωa, ‖block (matResolvent H z) x y‖ ≤ (k ^ 100)⁻¹) :
    ∀ I J : Finset (orbitalsOf M Ωa), (∀ p ∈ I, p.1.1 ∈ R) →
      ‖rectBlock (matResolvent (compress H (orbitalsOf M Ωa)) z) I J -
        rectBlock (compress (matResolvent H z) (orbitalsOf M Ωa)) I J‖ ≤ (k ^ 80)⁻¹ := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hz0 : 0 < z.im := by
    rw [hz]
    positivity
  set P := orbitalsOf M Ωa with hPdef
  set O := orbitalsOf M (Ωp \ Ωa) with hOdef
  set G := matResolvent H z with hGdef
  set Y := matResolvent (compress H P) z with hYdef
  intro I J hI
  have hres : Y = compress G P + rectBlock G P O * rectBlock H O P * Y := by
    refine matResolvent_compress_eq hH hz0 P O (fun v hv => ?_) fun v hv hv' u hu => ?_
    · have h1 := (Finset.mem_sdiff.1 (Finset.mem_product.1 hv).1).2
      exact fun h => h1 (Finset.mem_product.1 h).1
    · have h1 : v.1 ∉ Ωa := fun h => hv (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
      have h2 : v.1 ∉ Ωp := fun h => hv' (Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨h, h1⟩, Finset.mem_univ _⟩)
      have h3 : H u v = 0 := congrFun (congrFun (h0 u.1 v.1 (Finset.mem_product.1 hu).1 h2) u.2) v.2
      rw [← hH.apply, h3, star_zero]
  have e : rectBlock Y I J - rectBlock (compress G P) I J =
      (G.submatrix (fun p : I => p.1.1) (fun o : O => o.1)) * rectBlock H O P *
        Y.submatrix id (Subtype.val : J → P) := by
    have h1 : rectBlock Y I J = rectBlock (compress G P) I J + rectBlock (rectBlock G P O * rectBlock H O P * Y) I J :=
      congrArg (fun Z => rectBlock Z I J) hres
    rw [h1, add_sub_cancel_left]
    rfl
  have h1 : ‖G.submatrix (fun p : I => p.1.1) (fun o : O => o.1)‖ ≤ 3 * (k ^ 96)⁻¹ := by
    refine (norm_submatrix_le_of_blocks G R (Ωp \ Ωa) (by positivity) hG (f := fun p : I => p.1.1)
      (g := fun o : O => o.1) (Subtype.val_injective.comp Subtype.val_injective) Subtype.val_injective
      (fun p => hI p.1 p.2) fun o => (Finset.mem_product.1 o.2).1).trans ?_
    have h2 : ((Ωp \ Ωa).card : ℝ) ≤ k ^ 4 :=
      (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans hΩp
    have h3 : k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h4 : (R.card : ℝ) + (Ωp \ Ωa).card ≤ 3 * k ^ 4 := by linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    field_simp
  have hHO : ‖rectBlock H O P‖ ≤ k := by
    have e : rectBlock H O P = (rectBlock H P O)ᴴ := by
      ext p q
      exact (hH.apply _ _).symm
    rw [e, Matrix.l2_opNorm_conjTranspose]
    exact hHoff
  have hY : ‖Y‖ ≤ k ^ 2 := by
    refine (norm_matResolvent_le (hH.submatrix _) hz0).trans_eq ?_
    rw [hz, inv_inv]
  have h2 : ‖Y.submatrix id (Subtype.val : J → P)‖ ≤ k ^ 2 :=
    (norm_submatrix_le_of_injective Y Function.injective_id Subtype.val_injective).trans hY
  rw [e]
  have h3 : ‖G.submatrix (fun p : I => p.1.1) (fun o : O => o.1) * rectBlock H O P‖ ≤ 3 * (k ^ 96)⁻¹ * k :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 hHO (norm_nonneg _) (by positivity))
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))).trans ?_
  have h4 : (3 : ℝ) ≤ k ^ 13 := (by linarith : (3 : ℝ) ≤ k).trans (le_self_pow₀ hk1 (by norm_num))
  have h5 : 3 * (k ^ 96)⁻¹ * k * k ^ 2 = 3 * (k ^ 93)⁻¹ := by
    field_simp
  have h6 : (k ^ 80)⁻¹ = k ^ 13 * (k ^ 93)⁻¹ := by
    field_simp
  rw [h5, h6]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- proof of Lemma 9.13, first estimate: take square roots before subtracting the Hilbert–Schmidt
error. -/
lemma hsNorm_sq_lower (hM : 1 ≤ M) {Ωa S'' S' : Finset Λ} (hS'' : S'' ⊆ Ωa) (hS' : S' ⊆ Ωa)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Y : Matrix (orbitalsOf M Ωa) (orbitalsOf M Ωa) ℂ) {c k : ℝ}
    (hk1 : 1 ≤ k) (hc : 0 < c) (hck : 36 ≤ c * k) (h' : (S'.card : ℝ) ≤ k ^ 3)
    (I J : Finset (orbitalsOf M Ωa)) (hI : I = (orbitalsOf M S'').subtype (· ∈ orbitalsOf M Ωa))
    (hJ : J = (orbitalsOf M S').subtype (· ∈ orbitalsOf M Ωa))
    (hlow : 2 * (c * M * k ^ 5) ≤ ∑ x ∈ S'', ∑ y ∈ S', ∑ α, ∑ β, ‖G (x, α) (y, β)‖ ^ 2)
    (herr : ‖rectBlock Y I J - rectBlock (compress G (orbitalsOf M Ωa)) I J‖ ≤ (k ^ 80)⁻¹) :
    c * M * k ^ 5 ≤ hsNorm (rectBlock Y I J) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set A := rectBlock (compress G (orbitalsOf M Ωa)) I J with hAdef
  set D := rectBlock Y I J - A with hDdef
  have hA2 : hsNorm A ^ 2 = ∑ x ∈ S'', ∑ y ∈ S', ∑ α, ∑ β, ‖G (x, α) (y, β)‖ ^ 2 := by
    subst hI hJ
    rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => sum_orbitals_sub hS' fun q => ‖G p.1.1 q‖ ^ 2) ?_
    refine (sum_orbitals_sub hS'' fun p => ∑ y ∈ S', ∑ β, ‖G p (y, β)‖ ^ 2).trans ?_
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hD : hsNorm D ≤ √(M : ℝ) := by
    have hJcard : (Fintype.card J : ℝ) ≤ k ^ 3 * M := by
      have h1 := sum_orbitals_sub (M := M) hS' (fun _ => (1 : ℕ))
      rw [← hJ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
      have h2 : Fintype.card J = S'.card * M := h1.trans (by simp)
      rw [h2, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right h' hM0.le
    have h1 := hsNorm_sq_le_card_mul D
    have h3 : (Fintype.card J : ℝ) * ‖D‖ ^ 2 ≤ (k ^ 3 * M) * ((k ^ 80)⁻¹) ^ 2 :=
      mul_le_mul hJcard (pow_le_pow_left₀ (norm_nonneg _) herr 2) (sq_nonneg _) (by positivity)
    have h4 : (k ^ 3 * M) * ((k ^ 80)⁻¹) ^ 2 = M * (k ^ 157)⁻¹ := by
      field_simp
    have h5 : (M : ℝ) * (k ^ 157)⁻¹ ≤ M :=
      mul_le_of_le_one_right hM0.le (inv_le_one_of_one_le₀ (one_le_pow₀ hk1))
    exact Real.le_sqrt_of_sq_le (h1.trans (h3.trans (h4.trans_le h5)))
  set s := √(c * M * k ^ 5) with hsdef
  set t := √(M : ℝ) with htdef
  have hs2 : s ^ 2 = c * M * k ^ 5 := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = M := Real.sq_sqrt hM0.le
  have h6t : 6 * t ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (36 : ℝ) ≤ c * k ^ 5 := hck.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hk1 (by norm_num)) hc.le)
    have h2 := mul_le_mul_of_nonneg_right h1 hM0.le
    rw [mul_pow, ht2]
    linear_combination h2
  have hAlow : s + t ≤ hsNorm A := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hA2]
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have h1 : (s + t) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    linarith
  have hfinal : s ≤ hsNorm (rectBlock Y I J) := by
    have e : rectBlock Y I J = A + D := by
      rw [hDdef, add_sub_cancel]
    rw [e]
    have := hsNorm_add_ge A D
    linarith
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfinal 2
  rwa [hs2] at this

/-- proof of Lemma 9.13, the boundary estimate. -/
lemma boundary_bound {Ωa Ωp R bd : Finset Λ} (hbd : bd ⊆ Ωa) (hΩ : Ωa ⊆ Ωp)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Y : Matrix (orbitalsOf M Ωa) (orbitalsOf M Ωa) ℂ) {k h : ℝ} (hk : 4 ≤ k)
    (hΩp : (Ωp.card : ℝ) ≤ k ^ 4) (hR : (R.card : ℝ) ≤ 2 * k ^ 3) (hh0 : 0 ≤ h) (hh : h ≤ k)
    (hG : ∀ x ∈ R, ∀ y ∈ bd, ‖block G x y‖ ≤ (k ^ 100)⁻¹) (I J : Finset (orbitalsOf M Ωa))
    (hI : ∀ p ∈ I, p.1.1 ∈ R) (hJ : ∀ p ∈ J, p.1.1 ∈ bd)
    (herr : ‖rectBlock Y I J - rectBlock (compress G (orbitalsOf M Ωa)) I J‖ ≤ (k ^ 80)⁻¹) :
    ‖rectBlock Y I J‖ * h ≤ (k ^ 40)⁻¹ := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hA : ‖rectBlock (compress G (orbitalsOf M Ωa)) I J‖ ≤ 3 * (k ^ 96)⁻¹ := by
    have h1 := norm_submatrix_le_of_blocks G R bd (by positivity) hG
      (f := fun p : I => p.1.1) (g := fun q : J => q.1.1) (Subtype.val_injective.comp Subtype.val_injective)
      (Subtype.val_injective.comp Subtype.val_injective) (fun p => hI p.1 p.2) fun q => hJ q.1 q.2
    refine h1.trans ?_
    have h2 : (bd.card : ℝ) ≤ k ^ 4 := (Nat.cast_le.2 (Finset.card_le_card (hbd.trans hΩ))).trans hΩp
    have h3 : k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h4 : (R.card : ℝ) + bd.card ≤ 3 * k ^ 4 := by linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    field_simp
  have htot : ‖rectBlock Y I J‖ ≤ 4 * (k ^ 80)⁻¹ := by
    have h1 := norm_le_norm_add_norm_sub' (rectBlock Y I J) (rectBlock (compress G (orbitalsOf M Ωa)) I J)
    have h2 : (k ^ 96)⁻¹ ≤ (k ^ 80)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hk1 (by norm_num))
    linarith
  refine (mul_le_mul htot hh hh0 (by positivity)).trans ?_
  have h2 : (4 : ℝ) ≤ k ^ 39 := hk.trans (le_self_pow₀ hk1 (by norm_num))
  have h3 : 4 * (k ^ 80)⁻¹ * k = 4 * (k ^ 79)⁻¹ := by
    field_simp
  have h4 : (k ^ 40)⁻¹ = k ^ 39 * (k ^ 79)⁻¹ := by
    field_simp
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `∂Ω ⊆ Ω`. -/
lemma inner_subset {σ : Type*} (G : SimpleGraph σ) (Ω : Finset σ) : innerBoundary G Ω ⊆ Ω := by
  intro x hx
  unfold innerBoundary at hx
  simp only [Finset.mem_filter] at hx
  exact hx.1

/-- **Lemma 9.13.** -/
theorem proof : QD.M1Walk.Stmt → QD.GPairs.Stmt := by
  intro hW a b ha hab hb cstar hc0 hc12 ρ hρ _
  set Aa := max |a| |b| with hAa
  have hAa2 : Aa < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hAa0 : 0 ≤ Aa := (abs_nonneg a).trans (le_max_left _ _)
  set κ := √((4 - Aa ^ 2) / 64) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (div_pos (by nlinarith) (by norm_num))
  obtain ⟨CP, cW, hCP, -, Cm, hK⟩ := hW cstar hc0 hc12 a b ha hab hb 1 le_rfl 1 one_pos
  obtain ⟨c₁, hc₁, hsum⟩ := sum_potential_ge hρ hκ hCP
  set c := c₁ / 3 with hcdef
  have hc : 0 < c := by positivity
  have hc3 : c₁ = 3 * c := by
    rw [hcdef]
    ring
  refine ⟨c, hc, ⌈36 / c⌉₊ + 4, ?_⟩
  intro k hk n Λa hcube cd hcd hdeg a₀ i sg hsg Ω hQΩ hΩΛ E haE hEb M hM H hH Sa Q Q' toΛ Ωa Ωp bd z m Ka Ga GΩ sub
    h0 hcard hX hHoff hG
  have hzdef : z = (E : ℂ) + Complex.I * ((k : ℂ) ^ 2)⁻¹ := rfl
  have hmdef : m = scStieltjes z := rfl
  have hKa : Ka = walkKernel Sa 1 m (conj m) := rfl
  have hGa : Ga = matResolvent H z := rfl
  have hGΩ : GΩ = matResolvent (compress H (orbitalsOf M Ωa)) z := rfl
  clear_value z m Ka Ga GΩ
  have hk4 : 4 ≤ k := le_trans (Nat.le_add_left _ _) hk
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hck : 36 ≤ c * k := by
    have h1 : 36 / c ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_add_right _ _) hk))
    rw [div_le_iff₀ hc] at h1
    linarith
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcd x j)
  -- the parameter
  set η : ℝ := ((k : ℝ) ^ 2)⁻¹ with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk1)
  have hkη : (k : ℝ) ^ 2 * η = 1 := mul_inv_cancel₀ (by positivity)
  have hzη : z = (E : ℂ) + Complex.I * (η : ℂ) := by
    rw [hzdef, hηdef, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hzre : z.re = E := by
    rw [hzη]
    simp
  have hzim : z.im = η := by
    rw [hzη]
    simp
  have hEA : |E| ≤ Aa := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 := neg_abs_le a
      have h2 : |a| ≤ Aa := le_max_left _ _
      linarith
    · exact hEb.trans ((le_abs_self b).trans (le_max_right _ _))
  obtain ⟨hIκ, hI0, hlam⟩ := msc_data hAa2 hEA hη hη1 hzre hzim
  rw [← hmdef] at hIκ hI0 hlam
  obtain ⟨hunit, hpot⟩ := exists_potential (Λ := Λa) hcd0 hdeg hη hI0 hkη hlam
  -- the box `Q ∪ Q'`
  obtain ⟨lo, hi, hlohi, hside, hQQ⟩ := exists_box_union a₀ i hsg (le_trans (by norm_num) hk4 : 1 ≤ k)
  change Q ∪ Q' = box lo hi at hQQ
  have hQΛ : Q ∪ Q' ⊆ Λa := hQΩ.trans hΩΛ
  have hQΩ' : Q ∪ Q' ⊆ Ω := hQΩ
  have hmem : ∀ (A : Finset (Fin 3 → ℤ)) (x : Λa), x ∈ toΛ A ↔ x.1 ∈ A := fun A x => Finset.mem_subtype
  have hcardΛ : ∀ A : Finset (Fin 3 → ℤ), A ⊆ Λa → (toΛ A).card = A.card := fun A hA => by
    change (A.subtype (· ∈ Λa)).card = A.card
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hA hx]
  have hRΩ : toΛ (Q ∪ Q') ⊆ Ωa := fun x hx => (hmem Ω x).2 (hQΩ' ((hmem _ x).1 hx))
  have hcube3 : ∀ a' : Fin 3 → ℤ, (cube a' k).card = k ^ 3 := fun a' => by
    rw [cube, box, Pi.card_Icc]
    have h : ∀ j : Fin 3, (Finset.Icc (a' j + 1) (a' j + k)).card = k := fun j => by
      rw [Int.card_Icc]
      omega
    simp [h]
  -- the Poincaré inequality of Lemma 5.5 on `Q ∪ Q'`
  have hP : ∀ g : Λa → ℝ, ∃ gbar : ℝ, ∑ x ∈ toΛ (Q ∪ Q'), (g x - gbar) ^ 2 ≤
      CP * (2 * (k : ℝ)) ^ 2 * ∑ x ∈ toΛ (Q ∪ Q'), ∑ y ∈ toΛ (Q ∪ Q'), walkMatrix cd Λa x y * (g x - g y) ^ 2 := by
    intro g
    obtain ⟨a1, ha1⟩ := hcube
    have hn : 1 ≤ n := by
      have h1 : lo ∈ Λa := hQΛ (hQQ ▸ Finset.mem_Icc.2 ⟨le_rfl, hlohi⟩)
      rw [ha1, cube, QD.Lib.Box.mem_box_iff] at h1
      have := h1 0
      omega
    have hns : ∀ j, boxSide (fun j => a1 j + 1) (fun j => a1 j + (n : ℤ)) j = n := fun j => by
      unfold boxSide
      ring
    have hK' := hK Λa (fun j => a1 j + 1) (fun j => a1 j + (n : ℤ)) n (fun j => by dsimp only; omega) ha1
      (fun j => (hns j).le) (fun j => by rw [hns]; simp) cd hcd hdeg
    have h := hK'.2.2.1 (box lo hi) lo hi hlohi rfl (hQQ ▸ hQΛ) (2 * (k : ℝ))
      (fun j => by exact_mod_cast hside j) fun x => (g x : ℂ)
    have hfil : (Finset.univ.filter fun x : Λa => x.1 ∈ box lo hi) = toΛ (Q ∪ Q') := by
      ext x
      rw [Finset.mem_filter, hmem, hQQ]
      exact and_iff_right (Finset.mem_univ _)
    simp only [hfil] at h
    refine ⟨(∑ y ∈ toΛ (Q ∪ Q'), g y) / (box lo hi).card, ?_⟩
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_natCast (box lo hi).card, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  -- the sizes
  have hΩp : (Ωp.card : ℝ) ≤ (k : ℝ) ^ 4 := by
    refine hcard.trans ((Real.rpow_le_rpow_of_exponent_le hk1 (show (3.1 : ℝ) ≤ (4 : ℕ) by norm_num)).trans_eq ?_)
    rw [Real.rpow_natCast]
  have hR : ((toΛ (Q ∪ Q')).card : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
    rw [hcardΛ _ hQΛ]
    have h := Finset.card_union_le Q Q'
    rw [show Q.card = k ^ 3 from hcube3 _, show Q'.card = k ^ 3 from hcube3 _] at h
    exact_mod_cast h.trans_eq (two_mul _).symm
  have hδ : (k : ℝ) ^ (-100 : ℝ) = ((k : ℝ) ^ 100)⁻¹ := by
    rw [Real.rpow_neg hk0.le]
    norm_num
  have hblocks : ∀ x ∈ toΛ (Q ∪ Q'), ∀ y ∈ bd ∪ (Ωp \ Ωa), ‖block Ga x y‖ ≤ ((k : ℝ) ^ 100)⁻¹ := by
    intro x hx y hy
    have h := hG x y ((hmem _ x).1 hx) hy
    unfold matOpNorm at h
    rw [Matrix.cstar_norm_def, ← hδ]
    exact h
  have herr : ∀ I J : Finset (orbitalsOf M Ωa), (∀ p ∈ I, p.1.1 ∈ toΛ (Q ∪ Q')) →
      ‖rectBlock GΩ I J - rectBlock (compress Ga (orbitalsOf M Ωa)) I J‖ ≤ ((k : ℝ) ^ 80)⁻¹ := by
    intro I J hI
    rw [hGa] at hblocks ⊢
    rw [hGΩ]
    exact norm_error_le hH hkR (hzim.trans hηdef) Ωa Ωp (toΛ (Q ∪ Q')) h0 hΩp hR hHoff
      (fun x hx y hy => hblocks x hx y (Finset.mem_union_right _ hy)) I J hI
  have hsubmem : ∀ (A : Finset Λa) (p : orbitalsOf M Ωa), p ∈ sub A → p.1.1 ∈ A := fun A p hp =>
    (Finset.mem_product.1 (Finset.mem_subtype.1 hp)).1
  refine ⟨hunit, ?_, ?_⟩
  -- the lower bound for dense subsets
  · intro A'' A' hA'' hA' hcard'' hcard'
    have hA''Q : A'' ⊆ Q ∪ Q' := hA''.trans Finset.subset_union_left
    have hA'Q : A' ⊆ Q ∪ Q' := hA'.trans Finset.subset_union_right
    have hc'' : (toΛ A'').card = A''.card := hcardΛ _ (hA''Q.trans hQΛ)
    have hc' : (toΛ A').card = A'.card := hcardΛ _ (hA'Q.trans hQΛ)
    have h3'' : ((toΛ A'').card : ℝ) ≤ (k : ℝ) ^ 3 := by
      rw [hc'']
      exact_mod_cast (Finset.card_le_card hA'').trans_eq (hcube3 _)
    have h3' : ((toΛ A').card : ℝ) ≤ (k : ℝ) ^ 3 := by
      rw [hc']
      exact_mod_cast (Finset.card_le_card hA').trans_eq (hcube3 _)
    have hS''R : toΛ A'' ⊆ toΛ (Q ∪ Q') := fun x hx => (hmem _ x).2 (hA''Q ((hmem _ x).1 hx))
    have hS'R : toΛ A' ⊆ toΛ (Q ∪ Q') := fun x hx => (hmem _ x).2 (hA'Q ((hmem _ x).1 hx))
    obtain ⟨w, hw0, heq, hKw⟩ := hpot (toΛ A')
    have hlow : c₁ * (k : ℝ) ^ 3 ≤ ∑ x ∈ toΛ A'', w x :=
      hsum Λa cd hcd0 hdeg lo hi k (le_trans (by norm_num) hk4) hside m.im hIκ (toΛ (Q ∪ Q')) (toΛ A') (toΛ A'')
        (fun x hx => hQQ ▸ (hmem _ x).1 hx) hS'R hS''R hP w hw0 heq (by rw [hc']; exact hcard')
        (by rw [hc'']; exact hcard'')
    rw [hc3] at hlow
    have hT := blockSum_lower hM Ga Ka (toΛ A'') (toΛ A') hk0 hc w hX (fun x => hKa ▸ hKw x) hlow h3'' h3'
    exact hsNorm_sq_lower hM (hS''R.trans hRΩ) (hS'R.trans hRΩ) Ga GΩ hk1 hc hck h3' _ _ rfl rfl hT
      (herr _ _ fun p hp => hS''R (hsubmem _ p hp))
  -- the boundary estimate
  · have h1 : (k : ℝ) ^ (-40 : ℝ) = ((k : ℝ) ^ 40)⁻¹ := by
      rw [Real.rpow_neg hk0.le]
      norm_num
    rw [h1]
    exact boundary_bound (Ωp := Ωp) (R := toΛ (Q ∪ Q')) (bd := bd)
      (inner_subset (nnGraph Λa) Ωa)
      Finset.subset_union_left Ga GΩ hkR hΩp hR (norm_nonneg _) hHoff
      (fun x hx y hy => hblocks x hx y (Finset.mem_union_left _ hy)) _ _ (fun p hp => hsubmem _ p hp)
      (fun p hp => hsubmem _ p hp) (herr _ _ fun p hp => hsubmem _ p hp)

end QD.GPairs
