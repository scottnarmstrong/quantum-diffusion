module

public import QD.Lib.Cplx

/-!
# Claim `WeakClaim`: the minimizing split of a quadratic form (§16.3)

Linear algebra only. `H` is a real symmetric form on the pairs `x`, `E x = u` is the split map, `N` parametrizes the splits of
`0` (with `1 = I E + N K`), `H` is positive on the nonzero splits of `0`, and the minimum of `x H x` over the splits of `u` is
`τ u C u`. Then the minimizing split is `L u` for a real matrix `L`, it is characterized by the vanishing of the form against all
splits of `0`, and the form of `L u` against any split of `u'` is `τ u'^* C u`.
-/

public section

open scoped Matrix

namespace QD.WeakClaim

open QD.Lib.Cplx

variable {V m : Type} [Fintype V] [Fintype m]

/-- A real matrix applied to a complex vector, against a complex vector, in real and imaginary parts. -/
lemma star_dot_cplx (H : Matrix V V ℝ) (z' z : V → ℂ) :
    star z' ⬝ᵥ (cplx H *ᵥ z) =
      (((Complex.re ∘ z') ⬝ᵥ (H *ᵥ (Complex.re ∘ z)) + (Complex.im ∘ z') ⬝ᵥ (H *ᵥ (Complex.im ∘ z)) : ℝ) : ℂ) +
        Complex.I *
          (((Complex.re ∘ z') ⬝ᵥ (H *ᵥ (Complex.im ∘ z)) - (Complex.im ∘ z') ⬝ᵥ (H *ᵥ (Complex.re ∘ z)) : ℝ) : ℂ) := by
  apply Complex.ext
  all_goals
    simp only [dotProduct, Matrix.mulVec, cplx, Matrix.map_apply, Function.comp_apply, Pi.star_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, Complex.im_sum, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, one_mul, mul_zero,
      sub_zero, add_zero, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

omit [Fintype m] in
/-- A real matrix commutes with taking the real part of the vector. -/
lemma re_comp_cplx_mulVec (A : Matrix m V ℝ) (z : V → ℂ) : Complex.re ∘ (cplx A *ᵥ z) = A *ᵥ (Complex.re ∘ z) := by
  funext i
  simp [Matrix.mulVec, dotProduct, cplx, Complex.re_sum]

omit [Fintype m] in
lemma im_comp_cplx_mulVec (A : Matrix m V ℝ) (z : V → ℂ) : Complex.im ∘ (cplx A *ᵥ z) = A *ᵥ (Complex.im ∘ z) := by
  funext i
  simp [Matrix.mulVec, dotProduct, cplx, Complex.im_sum]

/-- Moving a real matrix across the pairing. -/
lemma star_cplx_mulVec_dot (A : Matrix V m ℝ) (v : m → ℂ) (w : V → ℂ) :
    star (cplx A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ ((cplx A)ᵀ *ᵥ w) := by
  have h : (cplx A)ᴴ = (cplx A)ᵀ := by
    ext i j
    simp [cplx]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, h]

/-- A real symmetric matrix is determined by its quadratic form. -/
lemma eq_of_quad_eq [DecidableEq m] {A B : Matrix m m ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : ∀ u, u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (B *ᵥ u)) : A = B := by
  ext i j
  have key : ∀ D : Matrix m m ℝ, Dᵀ = D →
      (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (D *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        Pi.single i 1 ⬝ᵥ (D *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (D *ᵥ Pi.single j 1) = 2 * D i j := by
    intro D hD
    have hji : D j i = D i j := congrFun (congrFun hD i) j
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one, single_one_dotProduct,
      Matrix.col_apply, hji]
    ring
  have h1 := key A hA
  rw [h, h, h, key B hB] at h1
  linarith only [h1]

variable [DecidableEq V] [DecidableEq m]

/-- The minimizing split `u ↦ L u`. -/
theorem exists_minSplit (H : Matrix V V ℝ) (hH : Hᵀ = H) (E : Matrix m V ℝ) (I : Matrix V m ℝ) (N : Matrix V m ℝ)
    (K : Matrix m V ℝ) (hEI : E * I = 1) (hEN : E * N = 0) (hdec : I * E + N * K = 1)
    (hpos : ∀ w : m → ℝ, w ≠ 0 → 0 < (N *ᵥ w) ⬝ᵥ (H *ᵥ (N *ᵥ w)))
    (C : Matrix m m ℝ) (hC : Cᵀ = C) (τ : ℝ) (hlow : ∀ x, τ * ((E *ᵥ x) ⬝ᵥ (C *ᵥ (E *ᵥ x))) ≤ x ⬝ᵥ (H *ᵥ x))
    (hatt : ∀ u, ∃ x, E *ᵥ x = u ∧ x ⬝ᵥ (H *ᵥ x) = τ * (u ⬝ᵥ (C *ᵥ u))) :
    ∃ L : Matrix V m ℝ,
      (∀ u : m → ℂ, cplx E *ᵥ (cplx L *ᵥ u) = u) ∧
      (∀ x : V → ℂ, (∀ x', cplx E *ᵥ x' = 0 → star x' ⬝ᵥ (cplx H *ᵥ x) = 0) ↔ x = cplx L *ᵥ (cplx E *ᵥ x)) ∧
      (∀ x : V → ℂ, (∀ x', cplx E *ᵥ x' = cplx E *ᵥ x →
          (star x ⬝ᵥ (cplx H *ᵥ x)).re ≤ (star x' ⬝ᵥ (cplx H *ᵥ x')).re) ↔ x = cplx L *ᵥ (cplx E *ᵥ x)) ∧
      ∀ (u : m → ℂ) (x' : V → ℂ),
        star x' ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = (τ : ℂ) * (star (cplx E *ᵥ x') ⬝ᵥ (cplx C *ᵥ u)) := by
  -- splits of zero
  have hker : ∀ y : V → ℝ, E *ᵥ y = 0 → y = N *ᵥ (K *ᵥ y) := by
    intro y hy
    have h := congrArg (fun A => A *ᵥ y) hdec
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, zero_add, Matrix.one_mulVec] at h
    exact h.symm
  have hkpos : ∀ y : V → ℝ, E *ᵥ y = 0 → y ≠ 0 → 0 < y ⬝ᵥ (H *ᵥ y) := by
    intro y hy h0
    have h := hpos (K *ᵥ y) fun h => h0 (by rw [hker y hy, h, Matrix.mulVec_zero])
    rwa [← hker y hy] at h
  set G := Nᵀ * H * N with hG
  have hGunit : IsUnit G := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    by_contra hne
    have h := hpos (a - b) (sub_ne_zero.2 hne)
    have h0 : G *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have e : (N *ᵥ (a - b)) ⬝ᵥ (H *ᵥ (N *ᵥ (a - b))) = (a - b) ⬝ᵥ (G *ᵥ (a - b)) := by
      rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (a - b) Nᵀ,
        Matrix.vecMul_transpose]
    rw [e, h0, dotProduct_zero] at h
    exact lt_irrefl _ h
  set L := I - N * (G⁻¹ * (Nᵀ * H * I)) with hL
  have hEL : E * L = 1 := by
    rw [hL, Matrix.mul_sub, ← Matrix.mul_assoc E N, hEN, Matrix.zero_mul, sub_zero, hEI]
  have hNL : Nᵀ * H * L = 0 := by
    rw [hL, Matrix.mul_sub, ← Matrix.mul_assoc (Nᵀ * H) N, ← hG,
      Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hGunit), sub_self]
  -- the real quadratic form of the minimizing split
  have hquad : ∀ u, (L *ᵥ u) ⬝ᵥ (H *ᵥ (L *ᵥ u)) = τ * (u ⬝ᵥ (C *ᵥ u)) := by
    intro u
    have hELu : E *ᵥ (L *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hEL, Matrix.one_mulVec]
    refine le_antisymm ?_ (by simpa only [hELu] using hlow (L *ᵥ u))
    obtain ⟨x, hx, hval⟩ := hatt u
    set d := x - L *ᵥ u with hd
    have hEd : E *ᵥ d = 0 := by rw [hd, Matrix.mulVec_sub, hx, hELu, sub_self]
    have hcross : d ⬝ᵥ (H *ᵥ (L *ᵥ u)) = 0 := by
      have h0 : Nᵀ *ᵥ (H *ᵥ (L *ᵥ u)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNL, Matrix.zero_mulVec]
      rw [hker d hEd, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
    have hdd : 0 ≤ d ⬝ᵥ (H *ᵥ d) := by
      rcases eq_or_ne d 0 with h | h
      · rw [h, zero_dotProduct]
      · exact (hkpos d hEd h).le
    have hxd : x = L *ᵥ u + d := by rw [hd, add_sub_cancel]
    rw [← hval, hxd, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dot_symm hH (L *ᵥ u) d, hcross]
    linarith only [hdd]
  have hLHL : Lᵀ * H * L = τ • C := by
    refine eq_of_quad_eq ?_ (by rw [Matrix.transpose_smul, hC]) fun u => ?_
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Lᵀ, Matrix.vecMul_transpose, hquad,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  -- the complex statements
  have cmul : ∀ {a b d : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b d ℝ), cplx (A * B) = cplx A * cplx B :=
    fun _ _ => Matrix.map_mul (f := Complex.ofRealHom)
  have ctr : ∀ {a b : Type} (A : Matrix a b ℝ), (cplx A)ᵀ = cplx Aᵀ := fun _ => rfl
  have cEL : ∀ u : m → ℂ, cplx E *ᵥ (cplx L *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, ← cmul, hEL, cplx_one, Matrix.one_mulVec]
  have cdec : ∀ d : V → ℂ, cplx E *ᵥ d = 0 → d = cplx N *ᵥ (cplx K *ᵥ d) := by
    intro d hd
    have h := congrArg (fun A => cplx A *ᵥ d) hdec
    rw [cplx_add, cmul, cmul, cplx_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd,
      Matrix.mulVec_zero, zero_add, Matrix.one_mulVec] at h
    exact h.symm
  have cpair : ∀ (u : m → ℂ) (x' : V → ℂ),
      star x' ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = (τ : ℂ) * (star (cplx E *ᵥ x') ⬝ᵥ (cplx C *ᵥ u)) := by
    intro u x'
    set d := x' - cplx L *ᵥ (cplx E *ᵥ x') with hd
    have hEd : cplx E *ᵥ d = 0 := by rw [hd, Matrix.mulVec_sub, cEL, sub_self]
    have hx' : x' = cplx L *ᵥ (cplx E *ᵥ x') + d := by rw [hd, add_sub_cancel]
    have h0 : (cplx N)ᵀ *ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ctr, ← cmul, ← cmul, hNL]
      have : cplx (0 : Matrix m m ℝ) = 0 := Matrix.map_zero _ Complex.ofReal_zero
      rw [this, Matrix.zero_mulVec]
    have h1 : star d ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = 0 := by
      rw [cdec d hEd, star_cplx_mulVec_dot, h0, dotProduct_zero]
    have h2 : (cplx L)ᵀ *ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = (τ : ℂ) • (cplx C *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ctr, ← cmul, ← cmul, hLHL, cplx_smul, Matrix.smul_mulVec]
    conv_lhs => rw [hx']
    rw [star_add, add_dotProduct, h1, add_zero, star_cplx_mulVec_dot, h2, dotProduct_smul, smul_eq_mul]
  have cpos : ∀ d : V → ℂ, cplx E *ᵥ d = 0 →
      0 ≤ (star d ⬝ᵥ (cplx H *ᵥ d)).re ∧ ((star d ⬝ᵥ (cplx H *ᵥ d)).re ≤ 0 → d = 0) := by
    intro d hd
    have hre : E *ᵥ (Complex.re ∘ d) = 0 := by
      rw [← re_comp_cplx_mulVec, hd]
      rfl
    have him : E *ᵥ (Complex.im ∘ d) = 0 := by
      rw [← im_comp_cplx_mulVec, hd]
      rfl
    have hnn : ∀ y : V → ℝ, E *ᵥ y = 0 → 0 ≤ y ⬝ᵥ (H *ᵥ y) ∧ (y ⬝ᵥ (H *ᵥ y) ≤ 0 → y = 0) := by
      intro y hy
      rcases eq_or_ne y 0 with h | h
      · exact ⟨by rw [h, zero_dotProduct], fun _ => h⟩
      · exact ⟨(hkpos y hy h).le, fun h' => absurd h' (not_le.2 (hkpos y hy h))⟩
    have e : (star d ⬝ᵥ (cplx H *ᵥ d)).re = (Complex.re ∘ d) ⬝ᵥ (H *ᵥ (Complex.re ∘ d)) +
        (Complex.im ∘ d) ⬝ᵥ (H *ᵥ (Complex.im ∘ d)) := by
      rw [star_dot_cplx]
      simp
    obtain ⟨r1, r2⟩ := hnn _ hre
    obtain ⟨i1, i2⟩ := hnn _ him
    rw [e]
    refine ⟨add_nonneg r1 i1, fun h => ?_⟩
    have hr := r2 (by linarith only [h, i1])
    have hi := i2 (by linarith only [h, r1])
    funext v
    exact Complex.ext (congrFun hr v) (congrFun hi v)
  have chalf : ∀ x : V → ℂ, cplx E *ᵥ (x - cplx L *ᵥ (cplx E *ᵥ x)) = 0 := fun x => by
    rw [Matrix.mulVec_sub, cEL, sub_self]
  refine ⟨L, cEL, fun x => ⟨fun h => ?_, fun h x' hx' => ?_⟩, fun x => ?_, cpair⟩
  · set d := x - cplx L *ᵥ (cplx E *ᵥ x) with hd
    have hEd : cplx E *ᵥ d = 0 := chalf x
    have hdd : star d ⬝ᵥ (cplx H *ᵥ d) = 0 := by
      conv_lhs => arg 2; arg 2; rw [hd]
      rw [Matrix.mulVec_sub, dotProduct_sub, h d hEd, cpair, hEd, star_zero, zero_dotProduct, mul_zero, sub_self]
    exact sub_eq_zero.1 ((cpos d hEd).2 (by rw [hdd, Complex.zero_re]))
  · rw [h, cpair, hx', star_zero, zero_dotProduct, mul_zero]
  · -- the form at a split is the form at the minimizing split plus the form at the difference
    have hsplit : ∀ x' : V → ℂ, cplx E *ᵥ x' = cplx E *ᵥ x →
        (star x' ⬝ᵥ (cplx H *ᵥ x')).re =
          (star (cplx L *ᵥ (cplx E *ᵥ x)) ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ (cplx E *ᵥ x)))).re +
          (star (x' - cplx L *ᵥ (cplx E *ᵥ x)) ⬝ᵥ (cplx H *ᵥ (x' - cplx L *ᵥ (cplx E *ᵥ x)))).re := by
      intro x' hx'
      set y := cplx L *ᵥ (cplx E *ᵥ x) with hy
      set d := x' - y with hd
      have hEd : cplx E *ᵥ d = 0 := by rw [hd, Matrix.mulVec_sub, hy, cEL, hx', sub_self]
      have h1 : star d ⬝ᵥ (cplx H *ᵥ y) = 0 := by rw [hy, cpair, hEd, star_zero, zero_dotProduct, mul_zero]
      have h2 : (star y ⬝ᵥ (cplx H *ᵥ d)).re = (star d ⬝ᵥ (cplx H *ᵥ y)).re := by
        rw [star_dot_cplx, star_dot_cplx]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
          zero_mul, mul_zero, sub_self, add_zero]
        rw [dot_symm hH (Complex.re ∘ y), dot_symm hH (Complex.im ∘ y)]
      have hxd : x' = y + d := by rw [hd, add_sub_cancel]
      rw [hxd, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re]
      rw [h2, h1, Complex.zero_re]
      ring
    constructor
    · intro h
      have h1 := h (cplx L *ᵥ (cplx E *ᵥ x)) (cEL _)
      have h2 := hsplit x rfl
      exact sub_eq_zero.1 ((cpos _ (chalf x)).2 (by linarith only [h1, h2]))
    · intro h x' hx'
      have h1 := hsplit x' hx'
      rw [← h] at h1
      have h2 := (cpos (x' - x) (by rw [Matrix.mulVec_sub, hx', sub_self])).1
      linarith only [h1, h2]

end QD.WeakClaim
