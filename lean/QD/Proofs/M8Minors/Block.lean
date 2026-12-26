module

public import QD.Proofs.M8Minors.Assembly
public import QD.Lib.BlockNorm

/-!
# Lemma 13.11, step 2: assembling the blocks

Each isolated block `(G_Ω)_{Q₁Q'₁}` has an `m_rows × m_rows` submatrix with a large least
singular value; the assembled submatrix of `Ĝ` differs from the direct sum of these by at most `√m k⁻³⁸`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.Lib (nv)

namespace QD.M8Minors

open QD.Lib (sum_extend_mul)

/-! ### A block matrix close to a direct sum -/

section Direct

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

omit [DecidableEq κ] [DecidableEq α] in
lemma nv_sq_prod (a : κ × α → ℂ) : nv a ^ 2 = ∑ j, nv (fun t => a (j, t)) ^ 2 := by
  rw [nv_sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (nv_sq _).symm

lemma block_lower (D : κ → Matrix α α ℂ) (Z : κ → Matrix ι ι ℂ) (e e' : κ × α → ι) (he : Function.Injective e)
    (he' : Function.Injective e') (G : Matrix ι ι ℂ)
    (hG : ∀ j t j' t', G (e (j, t)) (e' (j', t')) = (if j = j' then D j t t' else 0) - Z j (e (j, t)) (e' (j', t')))
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hD : ∀ j a, c * nv a ≤ nv ((D j)ᴴ *ᵥ a)) (hZ : ∀ j, ‖Z j‖ ≤ ε)
    (a : κ × α → ℂ) : (c - √(Fintype.card κ) * ε) * nv a ≤ nv ((G.submatrix e e')ᴴ *ᵥ a) := by
  set Dg : Matrix (κ × α) (κ × α) ℂ := Matrix.of fun x y => if x.1 = y.1 then D x.1 x.2 y.2 else 0 with hDg
  set Er : Matrix (κ × α) (κ × α) ℂ := Matrix.of fun x y => Z x.1 (e x) (e' y) with hEr
  have hW : G.submatrix e e' = Dg - Er := by
    ext ⟨j, t⟩ ⟨j', t'⟩
    exact hG j t j' t'
  have h1 : c * nv a ≤ nv (Dgᴴ *ᵥ a) := by
    have h2 : ∀ j t, (Dgᴴ *ᵥ a) (j, t) = ((D j)ᴴ *ᵥ fun s => a (j, s)) t := by
      intro j t
      change ∑ y : κ × α, star (Dg y (j, t)) * a y = ∑ s, star (D j s t) * a (j, s)
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun s _ => by simp [hDg]
      · exact fun i _ hi => Finset.sum_eq_zero fun s _ => by simp [hDg, hi]
      · exact fun h => (h (Finset.mem_univ _)).elim
    refine (pow_le_pow_iff_left₀ (mul_nonneg hc (nv_nonneg _)) (nv_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, nv_sq_prod a, nv_sq_prod (Dgᴴ *ᵥ a), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    simp_rw [h2 j]
    exact pow_le_pow_left₀ (mul_nonneg hc (nv_nonneg _)) (hD j _) 2
  have h3 : ‖Er‖ ≤ √(Fintype.card κ) * ε := by
    refine QD.Lib.norm_le_of_nv (mul_nonneg (Real.sqrt_nonneg _) hε) fun b => ?_
    refine (pow_le_pow_iff_left₀ (nv_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (nv_nonneg _)) two_ne_zero).1 ?_
    set w := Function.extend e' b 0 with hw
    have h4 : ∀ j t, (Er *ᵥ b) (j, t) = (Z j *ᵥ w) (e (j, t)) := by
      intro j t
      change ∑ y, Z j (e (j, t)) (e' y) * b y = ∑ q, Z j (e (j, t)) q * w q
      simp_rw [mul_comm (Z j (e (j, t)) _)]
      exact (sum_extend_mul he' b _).symm
    have h5 : ∀ j, nv (fun t => (Er *ᵥ b) (j, t)) ^ 2 ≤ (ε * nv b) ^ 2 := by
      intro j
      refine pow_le_pow_left₀ (nv_nonneg _) ?_ 2
      simp_rw [h4 j]
      refine (nv_comp_le (f := fun t => e (j, t)) (he.comp fun _ _ h => (Prod.mk.inj h).2) (Z j *ᵥ w)).trans ?_
      refine (nv_mulVec_le _ _).trans ?_
      rw [hw, nv_extend he']
      exact mul_le_mul_of_nonneg_right (hZ j) (nv_nonneg _)
    rw [nv_sq_prod]
    refine (Finset.sum_le_sum fun j _ => h5 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h6 : nv (Erᴴ *ᵥ a) ≤ √(Fintype.card κ) * ε * nv a := by
    refine (nv_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (nv_nonneg _))
    rwa [Matrix.l2_opNorm_conjTranspose]
  rw [hW, Matrix.conjTranspose_sub, Matrix.sub_mulVec, sub_mul]
  exact (sub_le_sub h1 h6).trans (nv_sub_le _ _)

end Direct

/-! ### One isolated block -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orbitals at the sites of `Λ` in `Q`. -/
abbrev OrbIn (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Q : Finset (Fin 3 → ℤ)) : Type :=
  {p : Λ × Fin M // p.1.1 ∈ Q}

lemma card_orbIn_le (Q : Finset (Fin 3 → ℤ)) : Fintype.card (OrbIn Λ M Q) ≤ M * Q.card := by
  have h : Fintype.card (OrbIn Λ M Q) ≤ Fintype.card (Q × Fin M) := by
    refine Fintype.card_le_of_injective (fun p => (⟨p.1.1.1, p.2⟩, p.1.2)) fun a b h => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm] at h

lemma hsNorm_sq_sandwich (Q Q' : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    hsNorm (orbProjSet M Q * G * orbProjSet M Q') ^ 2 =
      ∑ p : OrbIn Λ M Q, ∑ q : OrbIn Λ M Q', ‖G p.1 q.1‖ ^ 2 := by
  have hsub : ∀ (S : Finset (Fin 3 → ℤ)) (f : Λ × Fin M → ℝ),
      ∑ p, (if p.1.1 ∈ S then f p else 0) = ∑ p : OrbIn Λ M S, f p.1 := by
    intro S f
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) f
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← hsub Q fun p => ∑ q : OrbIn Λ M Q', ‖G p q.1‖ ^ 2]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [← hsub Q' fun q => ‖G p q‖ ^ 2]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sandwich_apply, ite_eq_left hp]
    split_ifs <;> simp
  · exact Finset.sum_eq_zero fun q _ => by rw [sandwich_apply, ite_eq_right hp, norm_zero, zero_pow two_ne_zero]

/-- The block `(G_Ω)_{Q₁Q'₁}` of a good pair has an `r × r` submatrix bounded below by `k⁻⁴` (proof of Lemma
13.11). -/
lemma exists_block (hMM : QD.M8MaxminorClaim.Stmt) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (E : ℝ) {k : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (Ω : Finset Λ) (Q Q' : Finset (Fin 3 → ℤ)) (hQ : Q.card ≤ k ^ 3)
    (hQ' : Q'.card ≤ k ^ 3) {cloc : ℝ} (hcloc : 0 < cloc)
    (hHS : cloc * M * (k : ℝ) ^ 5 ≤ hsNorm (orbProjSet M Q * M8.localResolvent H Ω E k * orbProjSet M Q') ^ 2)
    (r : ℕ) (hr : (r : ℝ) ≤ cloc * M * k / 2) (hκ : (M : ℝ) * r ≤ √(cloc / 2) * (k : ℝ) ^ 2) :
    ∃ (s : Fin r → OrbIn Λ M Q) (s' : Fin r → OrbIn Λ M Q'), Function.Injective s ∧ Function.Injective s' ∧
      ∀ a, ((k : ℝ)⁻¹) ^ 4 * nv a ≤
        nv ((Matrix.of fun t t' => M8.localResolvent H Ω E k (s t).1 (s' t').1)ᴴ *ᵥ a) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set G := M8.localResolvent H Ω E k with hG
  set B : Matrix (OrbIn Λ M Q) (OrbIn Λ M Q') ℂ := G.submatrix Subtype.val Subtype.val with hB
  set t : ℝ := cloc * (k : ℝ) ^ 2 / 2 with ht
  have ht0 : 0 < t := by positivity
  have hcard : ∀ S : Finset (Fin 3 → ℤ), S.card ≤ k ^ 3 → (Fintype.card (OrbIn Λ M S) : ℝ) ≤ M * (k : ℝ) ^ 3 := by
    intro S hS
    exact_mod_cast (card_orbIn_le (Λ := Λ) (M := M) S).trans (Nat.mul_le_mul_left M hS)
  have hBn : ∀ x, nv (Bᴴ *ᵥ x) ≤ (k : ℝ) ^ 2 * nv x := by
    intro x
    have h1 : Bᴴ *ᵥ x = (Gᴴ *ᵥ Function.extend Subtype.val x 0) ∘ Subtype.val := by
      rw [hB]
      exact conjTranspose_submatrix_mulVec G Subtype.val_injective _ x
    rw [h1]
    refine (nv_comp_le Subtype.val_injective _).trans ((nv_mulVec_le _ _).trans ?_)
    rw [nv_extend Subtype.val_injective, Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (norm_localResolvent_le E k Ω hH hk) (nv_nonneg _)
  have hsum : (r : ℝ) * ((k : ℝ) ^ 2) ^ 2 + (Fintype.card (OrbIn Λ M Q) : ℝ) * t ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    have h1 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = hsNorm (orbProjSet M Q * G * orbProjSet M Q') ^ 2 :=
      (hsNorm_sq_sandwich Q Q' G).symm
    rw [h1]
    refine le_trans ?_ hHS
    have h2 := mul_le_mul_of_nonneg_right hr (pow_nonneg hk0.le 4)
    have h3 := mul_le_mul_of_nonneg_right (hcard Q hQ) ht0.le
    have h4 : cloc * M * k / 2 * (k : ℝ) ^ 4 + M * (k : ℝ) ^ 3 * t = cloc * M * (k : ℝ) ^ 5 := by
      rw [ht]
      ring
    rw [show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring]
    linarith
  obtain ⟨s, s', hs, hs', h⟩ := exists_minor hMM B r (pow_pos hk0 2) ht0 hBn hsum
  refine ⟨s, s', hs, hs', fun a => ?_⟩
  have hD : (Matrix.of fun i i' => G (s i).1 (s' i').1) = B.submatrix s s' := rfl
  rw [hD]
  have hroot : √t = √(cloc / 2) * k := by
    rw [ht, show cloc * (k : ℝ) ^ 2 / 2 = cloc / 2 * (k : ℝ) ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hk0.le]
  have hsz : ∀ S : Finset (Fin 3 → ℤ), S.card ≤ k ^ 3 →
      √((Fintype.card (OrbIn Λ M S) : ℝ) * r) ≤ √(M * (k : ℝ) ^ 3 * r) := fun S hS =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hcard S hS) (Nat.cast_nonneg _))
  have h1 : √((Fintype.card (OrbIn Λ M Q) : ℝ) * r) * √((Fintype.card (OrbIn Λ M Q') : ℝ) * r) ≤
      M * (k : ℝ) ^ 3 * r := by
    refine (mul_le_mul (hsz Q hQ) (hsz Q' hQ') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  have h2 : ((k : ℝ)⁻¹) ^ 4 * (M * (k : ℝ) ^ 3 * r) ≤ √t := by
    rw [hroot, inv_pow, inv_mul_le_iff₀ (pow_pos hk0 4)]
    calc (M : ℝ) * (k : ℝ) ^ 3 * r = M * r * (k : ℝ) ^ 3 := by ring
      _ ≤ √(cloc / 2) * (k : ℝ) ^ 2 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hκ (pow_nonneg hk0.le _)
      _ = (k : ℝ) ^ 4 * (√(cloc / 2) * k) := by ring
  have h3 := (h a).trans (mul_le_mul_of_nonneg_right h1 (nv_nonneg _))
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    have h0 : nv a = 0 := by
      have : a = 0 := Subsingleton.elim _ _
      rw [this, nv, WithLp.toLp_zero, norm_zero]
    rw [h0, mul_zero]
    exact nv_nonneg _
  have hP : (0 : ℝ) < M * (k : ℝ) ^ 3 * r := mul_pos (mul_pos hM0 (pow_pos hk0 _)) (by exact_mod_cast hr0)
  refine le_of_mul_le_mul_left ?_ hP
  calc M * (k : ℝ) ^ 3 * r * (((k : ℝ)⁻¹) ^ 4 * nv a) = ((k : ℝ)⁻¹) ^ 4 * (M * (k : ℝ) ^ 3 * r) * nv a := by ring
    _ ≤ √t * nv a := mul_le_mul_of_nonneg_right h2 (nv_nonneg _)
    _ ≤ _ := h3

/-! ### The large minor of `Ĝ` -/

/-- **Step 2 of Lemma 13.11**. -/
theorem exists_large_minor (hMM : QD.M8MaxminorClaim.Stmt) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hr1 : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → ¬ IsNNBond p.1.1 q.1.1 → H p q = 0) {E η cdens cloc : ℝ} (hη : 0 < η)
    (hcloc : 0 < cloc) {k : ℕ} (hk : 1 ≤ k) (hηk : η ≤ (k : ℝ) ^ (-2 : ℝ)) (hM : 1 ≤ M) {m r : ℕ}
    (Q Q' Q₁ Q₁' : Fin m → Finset (Fin 3 → ℤ))
    (hgood : ∀ j, M8.IsGoodPair cdens cloc E k Λ (Q j) (Q' j) H) (S₀ : Finset (Λ × Fin M))
    (hS : ∀ j (p : Λ × Fin M), p.1 ∈ M8.regionPlus (M8.pairRegion Λ (Q j) (Q' j) k) → p ∈ S₀)
    (hdisj : ∀ j j', j ≠ j' → ∀ x ∈ M8.regionPlus (M8.pairRegion Λ (Q j) (Q' j) k),
      x ∉ M8.regionPlus (M8.pairRegion Λ (Q j') (Q' j') k))
    (hsub : ∀ j, Q₁ j ⊆ Q j ∧ Q₁' j ⊆ Q' j)
    (hcard : ∀ j, cdens * (k : ℝ) ^ 3 ≤ (Q₁ j).card ∧ cdens * (k : ℝ) ^ 3 ≤ (Q₁' j).card)
    (hcell : ∀ j, (Q j).card ≤ k ^ 3 ∧ (Q' j).card ≤ k ^ 3)
    (hr : (r : ℝ) ≤ cloc * M * k / 2) (hκ : (M : ℝ) * r ≤ √(cloc / 2) * (k : ℝ) ^ 2)
    (hsmall : √m * ((k : ℝ)⁻¹) ^ 38 ≤ ((k : ℝ)⁻¹) ^ 4 / 2) :
    ∃ e e' : Fin m × Fin r → Λ × Fin M, Function.Injective e ∧ Function.Injective e' ∧
      (∀ j t, (e (j, t)).1.1 ∈ Q₁ j ∧ (e' (j, t)).1.1 ∈ Q₁' j) ∧
      (((k : ℝ)⁻¹) ^ 4 / 2) ^ (m * r) ≤ ‖((shiftMat H E η k S₀)⁻¹.submatrix e e').det‖ := by
  set Ω : Fin m → Finset Λ := fun j => M8.pairRegion Λ (Q j) (Q' j) k with hΩ
  have hblock := fun j => exists_block hMM hH E hk hM (Ω j) (Q₁ j) (Q₁' j)
    ((Finset.card_le_card (hsub j).1).trans (hcell j).1) ((Finset.card_le_card (hsub j).2).trans (hcell j).2) hcloc
    ((hgood j).1 _ (hsub j).1 _ (hsub j).2 (hcard j).1 (hcard j).2) r hr hκ
  choose s s' hs hs' hD using hblock
  have herr := fun j => exists_error hr1 hH hη hηk hk (hgood j) (hS j)
  choose Z hZ hZG using herr
  set e : Fin m × Fin r → Λ × Fin M := fun x => (s x.1 x.2).1 with he
  set e' : Fin m × Fin r → Λ × Fin M := fun x => (s' x.1 x.2).1 with he'
  have hmemΩ : ∀ j (p : Λ × Fin M), p.1.1 ∈ Q j ∨ p.1.1 ∈ Q' j → p.1 ∈ Ω j := by
    intro j p hp
    change p.1 ∈ M8.pairRegion Λ (Q j) (Q' j) k
    rw [M8.pairRegion, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, p.1.1, Finset.mem_union.2 hp, by rw [QD.Lib.Walk.supDist_self]; exact Nat.zero_le _⟩
  have hplus : ∀ j (x : Λ), x ∈ Ω j → x ∈ M8.regionPlus (Ω j) := fun j x hx => Finset.mem_union_left _ hx
  have heΩ : ∀ j t, (e (j, t)).1 ∈ Ω j := fun j t => hmemΩ j _ (Or.inl ((hsub j).1 (s j t).2))
  have he'Ω : ∀ j t, (e' (j, t)).1 ∈ Ω j := fun j t => hmemΩ j _ (Or.inr ((hsub j).2 (s' j t).2))
  have hinj : ∀ (f : Fin m × Fin r → Λ × Fin M), (∀ j t, (f (j, t)).1 ∈ Ω j) →
      (∀ j, Function.Injective fun t => f (j, t)) → Function.Injective f := by
    rintro f hf hfi ⟨j, t⟩ ⟨j', t'⟩ h
    have hj : j = j' := by
      by_contra hne
      exact hdisj j j' hne _ (hplus j _ (hf j t)) (h ▸ hplus j' _ (hf j' t'))
    subst hj
    rw [hfi j h]
  have hei : Function.Injective e := hinj e heΩ fun j => Subtype.val_injective.comp (hs j)
  have he'i : Function.Injective e' := hinj e' he'Ω fun j => Subtype.val_injective.comp (hs' j)
  refine ⟨e, e', hei, he'i, fun j t => ⟨(s j t).2, (s' j t).2⟩, ?_⟩
  set c := ((k : ℝ)⁻¹) ^ 4 with hc
  set ε := ((k : ℝ)⁻¹) ^ 38 with hε
  set D : Fin m → Matrix (Fin r) (Fin r) ℂ := fun j =>
    Matrix.of fun t t' => M8.localResolvent H (Ω j) E k (s j t).1 (s' j t').1 with hDdef
  have hG : ∀ j t j' t', (shiftMat H E η k S₀)⁻¹ (e (j, t)) (e' (j', t')) =
      (if j = j' then D j t t' else 0) - Z j (e (j, t)) (e' (j', t')) := by
    intro j t j' t'
    have h1 : e' (j', t') ∈ S₀ := hS j' _ (hplus j' _ (he'Ω j' t'))
    rw [hZG j (e (j, t)) (e' (j', t')) (Finset.mem_union_left _ ((hsub j).1 (s j t).2)) h1]
    refine congrArg (· - _) ?_
    split_ifs with hj
    · subst hj
      rfl
    · refine localResolvent_eq_zero E k (Ω j) _ _ (Or.inr fun h => ?_)
      exact hdisj j j' hj _ (hplus j _ h) (hplus j' _ (he'Ω j' t'))
  have hc0 : 0 ≤ c := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have h := block_lower D Z e e' hei he'i _ hG hc0 (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hD hZ
  have h2 := pow_le_norm_det ((shiftMat H E η k S₀)⁻¹.submatrix e e') (div_nonneg hc0 zero_le_two) fun a => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (nv_nonneg a)) (h a)
    rw [Fintype.card_fin]
    linarith
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2

end QD.M8Minors
