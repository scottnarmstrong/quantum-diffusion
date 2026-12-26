module

public import QD.Defs.M5.Linear
public import QD.Statements.Background.CauchyBinet
public import QD.Lib.MinorTools
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Library: the deterministic steps of the minors on a prescribed set

* `exists_columns`: some choice of `k` columns of an isometry keeps a large minor on the `k` path ends.
* `exists_poly`: `p = det 𝒦 · det(Υ^* 𝒦⁻¹_{·,𝓘})` as a combination of minors of `𝒦` of order `|Ω| - k`, by Cauchy-Binet and
  Jacobi, with the collected coefficient of the minor on the complements.
-/

@[expose] public section

open scoped Matrix ComplexOrder

open QD.Lib.MinorTools

namespace QD.Lib.PrescribedAlgebra

variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- A square contraction keeps, on any `k` of its rows, a `k × k` minor of size at least its determinant divided by
`binom(q, k)^{1/2}`. -/
lemma exists_minor (hCB : QD.CauchyBinet.Stmt) {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (hA : (1 - Aᴴ * A).PosSemidef)
    (a : κ ↪ Fin q) :
    ∃ f : κ ↪ Fin q, ‖A.det‖ ^ 2 ≤ (q.choose (Fintype.card κ) : ℝ) * ‖(A.submatrix a f).det‖ ^ 2 := by
  by_cases h0 : A.det = 0
  · refine ⟨a, ?_⟩
    rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h0
  have huh : IsUnit (Aᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hu.star
  set N := A * Aᴴ with hN
  set P := (A⁻¹)ᴴ * A⁻¹ with hP
  have hNP : N * P = 1 := by
    rw [hN, hP, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ huh,
      Matrix.mul_nonsing_inv _ hu]
  have hP1 : (P - 1).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same A⁻¹
    have h1 : (A⁻¹)ᴴ * Aᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one]
    have e : (A⁻¹)ᴴ * (1 - Aᴴ * A) * A⁻¹ = P - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hP, ← Matrix.mul_assoc (A⁻¹)ᴴ, h1, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hu]
    rwa [e] at h
  set S : Finset (Fin q) := Finset.univ.map a with hS
  have hj := jacobi hNP S
  have hc : 1 ≤ (compress P Sᶜ).det.re := by
    have h : (compress P Sᶜ - 1).PosSemidef := by
      have e : compress P Sᶜ - 1 = (P - 1).submatrix Subtype.val Subtype.val := by
        rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one _ Subtype.val_injective]
        rfl
      rw [e]
      exact hP1.submatrix _
    have h1 := det_mono Matrix.PosSemidef.one h
    rwa [Matrix.det_one, Complex.one_re] at h1
  have hNdet : N.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [hN, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  set B : Matrix κ (Fin q) ℂ := A.submatrix a id with hB
  have hNS : (compress N S).det = (B * Bᴴ).det := by
    have hmem : ∀ i, a i ∈ S := fun i => Finset.mem_map_of_mem a (Finset.mem_univ i)
    have hbij : Function.Bijective fun i => (⟨a i, hmem i⟩ : S) := by
      refine ⟨fun i j h => a.injective (congrArg Subtype.val h), fun x => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.1 x.2
      exact ⟨i, Subtype.ext hi⟩
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hbij)]
    congr 1
  have hsum := hCB ℂ κ (Fin q) B Bᴴ
  have hterm : ∀ f : κ ↪ Fin q, (B.submatrix id f).det * (Bᴴ.submatrix f id).det =
      ((‖(A.submatrix a f).det‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    have e : Bᴴ.submatrix f id = (A.submatrix a f)ᴴ := rfl
    have e' : B.submatrix id f = A.submatrix a f := rfl
    rw [e, e', Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [hterm] at hsum
  have : Nonempty (κ ↪ Fin q) := ⟨a⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_max_image Finset.univ (fun f : κ ↪ Fin q => ‖(A.submatrix a f).det‖ ^ 2)
    Finset.univ_nonempty
  refine ⟨f, ?_⟩
  have hre : (compress N S).det.re = (B * Bᴴ).det.re := by rw [hNS]
  have h1 : ‖A.det‖ ^ 2 ≤ (B * Bᴴ).det.re := by
    rw [← hre, hj, hNdet, Complex.re_ofReal_mul]
    exact le_mul_of_one_le_right (sq_nonneg _) hc
  have h2 := congrArg Complex.re hsum
  rw [Complex.re_sum] at h2
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h2
  have h3 := Finset.sum_le_card_nsmul Finset.univ (fun f : κ ↪ Fin q => ‖(A.submatrix a f).det‖ ^ 2) _ hf
  rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul, h2, Nat.cast_mul, mul_assoc] at h3
  have hk : (0 : ℝ) < ((Fintype.card κ).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  exact h1.trans (le_of_mul_le_mul_left h3 hk)

/-- (9.25) restricted to the path ends: a choice of `k` columns of the isometry `U` whose minor on the rows `g` is at
least `binom(|α|, q)^{-1/2} binom(q, k)^{-1/2} ≥ e^{-|α|}`. -/
lemma exists_columns (hCB : QD.CauchyBinet.Stmt) {q : ℕ} (U : Matrix α (Fin q) ℂ) (hU : Uᴴ * U = 1)
    (hq : q ≤ Fintype.card α) (J₀ : Finset α) (e : Fin q ≃ J₀)
    (hdet : ((Fintype.card α).choose q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(U.submatrix (fun j => (e j : α)) id).det‖)
    (g : κ ↪ α) (hg : ∀ i, g i ∈ J₀) :
    ∃ f : κ ↪ Fin q, Real.exp (-(Fintype.card α : ℝ)) ≤ ‖(U.submatrix g f).det‖ := by
  set A := U.submatrix (fun j => (e j : α)) id with hAd
  have hA : (1 - Aᴴ * A).PosSemidef := by
    set R := U.submatrix (fun x : (J₀ᶜ : Finset α) => (x : α)) id with hR
    have h : Aᴴ * A + Rᴴ * R = 1 := by
      rw [← hU]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hAd, hR, Matrix.submatrix_apply, id]
      rw [Equiv.sum_comp e (fun x : J₀ => star (U x i) * U x j), Finset.sum_coe_sort J₀ (fun x => star (U x i) * U x j),
        Finset.sum_coe_sort J₀ᶜ (fun x => star (U x i) * U x j), Finset.sum_add_sum_compl]
    rw [← h, add_sub_cancel_left]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  set a : κ ↪ Fin q := ⟨fun i => e.symm ⟨g i, hg i⟩, fun i j h =>
    g.injective (congrArg Subtype.val (e.symm.injective h))⟩ with ha
  have hcard : Fintype.card κ ≤ q := by simpa using Fintype.card_le_of_embedding a
  obtain ⟨f, hf⟩ := exists_minor hCB A hA a
  refine ⟨f, ?_⟩
  have hsub : A.submatrix a f = U.submatrix g f := by
    ext i j
    change U (e (e.symm ⟨g i, hg i⟩) : α) (f j) = U (g i) (f j)
    rw [Equiv.apply_symm_apply]
  rw [hsub] at hf
  set n := Fintype.card α with hn
  have hc0 : (0 : ℝ) < (n.choose q : ℕ) := by exact_mod_cast Nat.choose_pos hq
  have h1 : ((n.choose q : ℕ) : ℝ)⁻¹ ≤ ‖A.det‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hc0.le _) hdet 2
    rwa [← Real.rpow_mul_natCast hc0.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at h2
  have h3 : ((n.choose q : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n q
  have h4 : ((q.choose (Fintype.card κ) : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.choose_le_two_pow q _).trans (Nat.pow_le_pow_right two_pos hq)
  have h5 : 1 ≤ (2 ^ n * ‖(U.submatrix g f).det‖) ^ 2 := by
    have h6 := h1.trans (hf.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
    rw [inv_le_iff_one_le_mul₀' hc0] at h6
    refine h6.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_)
    ring
  have h7 : 1 ≤ 2 ^ n * ‖(U.submatrix g f).det‖ := (one_le_sq_iff₀ (by positivity)).1 h5
  have h8 : (2 : ℝ) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (by have := Real.add_one_le_exp 1; linarith) _
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  exact h7.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))

/-- Jacobi's complementary minor identity for the minor of `K⁻¹` with the rows `π(I)` and the columns `I`. -/
lemma det_mul_minor_inv {K : Matrix α α ℂ} (hK : IsUnit K.det) (I : Finset α) (π : Equiv.Perm α) {m : ℕ}
    (s : Fin m ≃ (Iᶜ : Finset α)) :
    K.det * (K⁻¹.submatrix (fun i : I => π i) Subtype.val).det =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (K.submatrix (fun j => (s j : α)) fun j => π (s j)).det := by
  have h : (K⁻¹.submatrix π id) * (K.submatrix id π) = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.nonsing_inv_mul _ hK,
      Matrix.submatrix_one_equiv]
  have hj := jacobi h I
  have h1 : compress (K⁻¹.submatrix π id) I = K⁻¹.submatrix (fun i : I => π i) Subtype.val := rfl
  have h2 : (compress (K.submatrix id π) Iᶜ).det = (K.submatrix (fun j => (s j : α)) fun j => π (s j)).det := by
    rw [← Matrix.det_submatrix_equiv_self s]
    rfl
  have h3 : K.det * K⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hK, Matrix.det_one]
  rw [h1, h2, Matrix.det_permute] at hj
  rw [hj]
  linear_combination ((Equiv.Perm.sign π : ℤ) : ℂ) * (K.submatrix (fun j => (s j : α)) fun j => π (s j)).det * h3

/-- Cauchy-Binet with one term for each set of rows. -/
lemma det_conjTranspose_mul_sum (hCB : QD.CauchyBinet.Stmt) (U Z : Matrix α κ ℂ)
    (g : {A : Finset α // A.card = Fintype.card κ} → (κ ↪ α)) (hg : ∀ A, Finset.univ.map (g A) = A.1) :
    (Uᴴ * Z).det = ∑ A, star (U.submatrix (g A) id).det * (Z.submatrix (g A) id).det := by
  set F : (κ ↪ α) → ℂ := fun h => star (U.submatrix h id).det * (Z.submatrix h id).det with hF
  have hinv : ∀ (h : κ ↪ α) (ρ : Equiv.Perm κ), F (ρ.toEmbedding.trans h) = F h := by
    intro h ρ
    have e : ∀ W : Matrix α κ ℂ, (W.submatrix (ρ.toEmbedding.trans h) id).det =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) * (W.submatrix h id).det :=
      fun W => Matrix.det_permute ρ (W.submatrix h id)
    simp only [hF, e, star_mul', star_intCast]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1 <;> simp [h1]
  have hbij : Function.Bijective fun x : {A : Finset α // A.card = Fintype.card κ} × Equiv.Perm κ =>
      x.2.toEmbedding.trans (g x.1) := by
    have hr : ∀ (A : {A : Finset α // A.card = Fintype.card κ}) (ρ : Equiv.Perm κ),
        Finset.univ.map (ρ.toEmbedding.trans (g A)) = A.1 := by
      intro A ρ
      rw [← Finset.map_map, Finset.map_univ_equiv, hg]
    constructor
    · rintro ⟨A, ρ⟩ ⟨B, τ⟩ h
      have h1 : A = B := by
        refine Subtype.ext ?_
        rw [← hr A ρ, ← hr B τ]
        exact congrArg (fun f => Finset.univ.map f) h
      subst h1
      have h2 : ρ = τ := Equiv.ext fun i => (g A).injective (DFunLike.congr_fun h i)
      rw [h2]
    · intro h
      set A : {A : Finset α // A.card = Fintype.card κ} :=
        ⟨Finset.univ.map h, by rw [Finset.card_map, Finset.card_univ]⟩ with hA
      have hmem : ∀ i, ∃ j, g A j = h i := by
        intro i
        have h1 : h i ∈ Finset.univ.map (g A) := by
          rw [hg]
          exact Finset.mem_map_of_mem h (Finset.mem_univ i)
        obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h1
        exact ⟨j, hj⟩
      choose ρ hρ using hmem
      have hρi : Function.Injective ρ := fun i j hij => h.injective (by rw [← hρ i, ← hρ j, hij])
      refine ⟨(A, Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)), ?_⟩
      exact DFunLike.ext _ _ hρ
  have h1 : ∑ h : κ ↪ α, F h = ((Fintype.card κ).factorial : ℂ) * ∑ A, F (g A) := by
    rw [← Fintype.sum_bijective _ hbij (fun x => F (g x.1)) F (fun x => (hinv _ _).symm), Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    change ∑ _ρ : Equiv.Perm κ, F (g A) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  have h2 := hCB ℂ κ α Uᴴ Z
  have h3 : ∀ h : κ ↪ α, (Uᴴ.submatrix id h).det * (Z.submatrix h id).det = F h := by
    intro h
    have e : Uᴴ.submatrix id h = (U.submatrix h id)ᴴ := rfl
    rw [e, Matrix.det_conjTranspose]
  simp only [h3] at h2
  rw [h1] at h2
  have hk : ((Fintype.card κ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact (mul_left_cancel₀ hk h2).symm

omit [Fintype α] in
/-- A generic minor whose columns miss a column of the monomial does not contain it. -/
lemma coeff_minor_eq_zero {m : ℕ} (r c' : Fin m → α) (g0 c : Fin m → α) (i0 : Fin m) (h : ∀ i, c' i ≠ c i0) :
    (((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r c').det).coeff
        (∑ i, Finsupp.single (g0 i, c i) 1) = 0 := by
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  have h1 : (∏ i, ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r c') (π i) i) =
      MvPolynomial.monomial (∑ i, Finsupp.single (r (π i), c' i) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have h2 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (α × α) ℂ) = MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℂ) :=
    (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (α × α) ℂ) _).symm
  rw [h1, h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right, mul_zero]
  intro e
  have h3 := congrArg (fun d : α × α →₀ ℕ => d (g0 i0, c i0)) e
  simp only [Finsupp.finsetSum_apply] at h3
  have h4 : ∑ i, (Finsupp.single (r (π i), c' i) 1 : α × α →₀ ℕ) (g0 i0, c i0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e' => h i (congrArg Prod.snd e').symm
  have h5 : (Finsupp.single (g0 i0, c i0) 1 : α × α →₀ ℕ) (g0 i0, c i0) ≤
      ∑ i, (Finsupp.single (g0 i, c i) 1 : α × α →₀ ℕ) (g0 i0, c i0) :=
    Finset.single_le_sum (f := fun i => (Finsupp.single (g0 i, c i) 1 : α × α →₀ ℕ) (g0 i0, c i0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  rw [Finsupp.single_eq_same, ← h3, h4] at h5
  exact Nat.not_succ_le_zero 0 h5

/-- (9.26) as a combination of minors of `K` of order `|α| - |I|`, with the collected coefficient of the minor
with the rows `Iᶜ` and the columns `Jᶜ`, for every set `J` of the size of `I`. -/
lemma exists_poly (hCB : QD.CauchyBinet.Stmt) (I : Finset α) (U : Matrix α I ℂ) :
    ∃ (m N : ℕ) (r c : Fin N → (Fin m ↪ α)) (w : Fin N → ℂ),
      let P : MvPolynomial (α × α) ℂ := ∑ t, MvPolynomial.C (w t) *
        ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix (r t) (c t)).det
      (∀ K : Matrix α α ℂ, IsUnit K.det →
        MvPolynomial.eval (fun ab => K ab.1 ab.2) P = prescribedPoly K K⁻¹ I U) ∧
      ∀ (g : I ↪ α) (J : Finset α), Finset.univ.map g = J → ∀ β : (Jᶜ : Finset α) ≃ (Iᶜ : Finset α),
        ‖P.coeff (∑ j : (Jᶜ : Finset α), Finsupp.single ((β j : α), (j : α)) 1)‖ = ‖(U.submatrix g id).det‖ := by
  set ι := {A : Finset α // A.card = Fintype.card I} with hι
  have hcard : ∀ A : ι, Fintype.card I = Fintype.card A.1 := fun A => by rw [Fintype.card_coe A.1, A.2]
  set ea : (A : ι) → (I ≃ A.1) := fun A => Fintype.equivOfCardEq (hcard A) with hea
  set g : ι → (I ↪ α) := fun A => (ea A).toEmbedding.trans (Function.Embedding.subtype _) with hg
  have hgr : ∀ A, Finset.univ.map (g A) = A.1 := by
    intro A
    rw [hg]
    change Finset.univ.map ((ea A).toEmbedding.trans (Function.Embedding.subtype _)) = A.1
    rw [← Finset.map_map, Finset.map_univ_equiv, Finset.univ_eq_attach, Finset.attach_map_val]
  set π : ι → Equiv.Perm α := fun A => (ea A).extendSubtype with hπ
  have hπg : ∀ (A : ι) (i : I), π A i = g A i := fun A i => (ea A).extendSubtype_apply_of_mem _ i.2
  set s : Fin (Iᶜ : Finset α).card ≃ (Iᶜ : Finset α) := (Iᶜ : Finset α).equivFin.symm with hs
  set r : Fin (Iᶜ : Finset α).card ↪ α := s.toEmbedding.trans (Function.Embedding.subtype _) with hr
  set cA : ι → (Fin (Iᶜ : Finset α).card ↪ α) := fun A => r.trans (π A).toEmbedding with hcA
  set w : ι → ℂ := fun A => star (U.submatrix (g A) id).det * ((Equiv.Perm.sign (π A) : ℤ) : ℂ) with hw
  set e := Fintype.equivFin ι with he
  refine ⟨_, _, fun _ => r, fun t => cA (e.symm t), fun t => w (e.symm t), ?_⟩
  intro P
  have hP : P = ∑ A : ι, MvPolynomial.C (w A) *
      ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r (cA A)).det :=
    Equiv.sum_comp e.symm fun A => MvPolynomial.C (w A) *
      ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r (cA A)).det
  refine ⟨fun K hK => ?_, fun g1 J hg1 β => ?_⟩
  · rw [hP, map_sum, prescribedPoly, det_conjTranspose_mul_sum hCB U _ g hgr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h1 : (K⁻¹.submatrix id (Subtype.val : I → α)).submatrix (g A) id =
        K⁻¹.submatrix (fun i : I => π A i) Subtype.val := by
      ext i j
      simp [hπg]
    have h2 : MvPolynomial.eval (fun ab => K ab.1 ab.2)
        ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r (cA A)).det =
          (K.submatrix (fun j => (s j : α)) fun j => π A (s j)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [hr, hcA]
    rw [map_mul, MvPolynomial.eval_C, h1, h2, mul_left_comm, det_mul_minor_inv hK I (π A) s, hw, mul_assoc]
  · have hJ : J.card = Fintype.card I := by rw [← hg1, Finset.card_map, Finset.card_univ]
    set A0 : ι := ⟨J, hJ⟩ with hA0
    have hcr : ∀ (A : ι) (x : α), (∃ i, cA A i = x) ↔ x ∉ A.1 := by
      intro A x
      have h1 : ∀ y, π A y ∈ A.1 ↔ y ∈ I := by
        intro y
        constructor
        · intro hy
          by_contra hn
          exact (ea A).extendSubtype_not_mem y hn hy
        · intro hy
          exact (ea A).extendSubtype_mem y hy
      constructor
      · rintro ⟨i, rfl⟩ h
        exact Finset.mem_compl.1 (s i).2 ((h1 _).1 h)
      · intro hx
        have h2 : (π A).symm x ∈ (Iᶜ : Finset α) := by
          rw [Finset.mem_compl, ← h1, Equiv.apply_symm_apply]
          exact hx
        refine ⟨s.symm ⟨_, h2⟩, ?_⟩
        change π A (s (s.symm ⟨_, h2⟩) : α) = x
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hcJ : ∀ i, cA A0 i ∈ (Jᶜ : Finset α) := fun i => Finset.mem_compl.2 ((hcr A0 _).1 ⟨i, rfl⟩)
    have hbij : Function.Bijective fun i => (⟨cA A0 i, hcJ i⟩ : (Jᶜ : Finset α)) := by
      refine ⟨fun i j h => (cA A0).injective (congrArg Subtype.val h), fun x => ?_⟩
      obtain ⟨i, hi⟩ := (hcr A0 x).2 (Finset.mem_compl.1 x.2)
      exact ⟨i, Subtype.ext hi⟩
    set d := Equiv.ofBijective _ hbij with hd
    set g0 : Fin (Iᶜ : Finset α).card → α := fun i => (β (d i) : α) with hg0
    have hg0i : Function.Injective g0 := Subtype.val_injective.comp (β.injective.comp d.injective)
    have hmono : (∑ j : (Jᶜ : Finset α), Finsupp.single ((β j : α), (j : α)) 1) =
        ∑ i, Finsupp.single (g0 i, cA A0 i) (1 : ℕ) := by
      rw [← Equiv.sum_comp d]
      rfl
    have hrg : ∀ i, ∃ j, r j = g0 i := by
      intro i
      refine ⟨s.symm (β (d i)), ?_⟩
      change (s (s.symm (β (d i))) : α) = _
      rw [Equiv.apply_symm_apply]
    choose τ hτ using hrg
    have hτi : Function.Injective τ := fun i j h => hg0i (by rw [← hτ i, ← hτ j, h])
    set τ0 : Equiv.Perm (Fin (Iᶜ : Finset α).card) :=
      Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi) with hτ0
    have hiff : ∀ ρ : Equiv.Perm (Fin (Iᶜ : Finset α).card), (fun i => r (ρ i)) = g0 ↔ ρ = τ0 := by
      intro ρ
      constructor
      · intro h
        exact Equiv.ext fun i => r.injective ((congrFun h i).trans (hτ i).symm)
      · rintro rfl
        exact funext hτ
    have hother : ∀ A : ι, A ≠ A0 → (MvPolynomial.C (w A) *
          ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix r (cA A)).det).coeff
            (∑ i, Finsupp.single (g0 i, cA A0 i) 1) = 0 := by
      intro A hA
      have h1 : ¬ A.1 ⊆ J := fun h =>
        hA (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [A.2, hJ])))
      obtain ⟨x, hxA, hxJ⟩ := Finset.not_subset.1 h1
      obtain ⟨i0, hi0⟩ := (hcr A0 x).2 hxJ
      rw [MvPolynomial.coeff_C_mul, coeff_minor_eq_zero r (cA A) g0 (cA A0) i0, mul_zero]
      intro i h
      exact (hcr A x).1 ⟨i, h.trans hi0⟩ hxA
    have hdet : ‖(U.submatrix (g A0) id).det‖ = ‖(U.submatrix g1 id).det‖ := by
      have hmem : ∀ i, ∃ j, g A0 j = g1 i := by
        intro i
        have h1 : g1 i ∈ Finset.univ.map (g A0) := by
          rw [hgr]
          change g1 i ∈ J
          rw [← hg1]
          exact Finset.mem_map_of_mem g1 (Finset.mem_univ i)
        obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h1
        exact ⟨j, hj⟩
      choose ρ hρ using hmem
      have hρi : Function.Injective ρ := fun i j h => g1.injective (by rw [← hρ i, ← hρ j, h])
      set ρ0 : Equiv.Perm I := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi) with hρ0
      have h2 : U.submatrix g1 id = (U.submatrix (g A0) id).submatrix ρ0 id := by
        ext i j
        exact congrArg (fun a => U a j) (hρ i).symm
      rw [h2, Matrix.det_permute, norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ0) with h | h <;> simp [h]
    rw [hP, hmono, MvPolynomial.coeff_sum, Finset.sum_eq_single A0 (fun A _ h => hother A h)
      (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.coeff_C_mul, coeff_generic]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hdet, hw, norm_mul, norm_mul, norm_star]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π A0)) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ0) with h' | h' <;> simp [h, h']

end QD.Lib.PrescribedAlgebra
