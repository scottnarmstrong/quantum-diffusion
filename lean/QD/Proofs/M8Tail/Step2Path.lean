module

public import QD.Proofs.M8Tail.Step2
public import QD.Proofs.M8Tail.LiveData
public import QD.Lib.Resolvent
public import QD.Lib.Displacement
public import QD.Lib.SupDist
public import QD.Lib.ColumnWeight
public import QD.Lib.M8TailShared

/-!
# Step 2 of Lemma 13.9: the one-step far bound from the tests of order `q_*eᵢ`

"A path ending there has a step longer than `r'/(2m)`. Average the tests of order `q_*eᵢ` in the appropriate orientation over
the orbital basis and use `S Im g_{s₀} ≥ R^{-1}` and `s' - s₁ ≤ h(s₁)^{-2}`. Allowing one step of `S`, the row mass of this
outside part is at most [...]"

The column test of Definition 8.5 at the pair `(γ, q eᵢ)`, for `G'` and the unit vector `e_a`, reads
`∑ₓ (S Im g₀)ₓ ‖(G'^{(qeᵢ)})_{xx₀}e_a‖² < h²U(e_a)`. Summed over the orbital basis `(e_a)`:
* `columnWeight_single`: `‖(G')_{xx₀}e_a‖² = ∑_b |G'_{(x,b)(x₀,a)}|²`;
* `columnWeight_displace`: the displacement multiplies it by `(γ_q⁻¹(x - x₀)ᵢ^q)²`;
* `sum_testU_single`: `∑_a U(e_a) = M Im⟨G₀⟩_{x₀}`;
* `moment_le`: `∑ₓ (S Im g₀)ₓ ((x - x₀)ᵢ^q)² V_{x₀x} ≤ γ_q²h² Im⟨G₀⟩_{x₀}` with `MV_{x₀x} = ∑_{a,b}|G'_{(x,b)(x₀,a)}|²`
  (`V = Re X⁺` for `G' = G^*`, `V = Re (X⁺)ᵀ` for `G' = G`: `sq_sum_conjTranspose`, `sq_sum_self`);
* `far_moment_le`: Chebyshev over the three coordinates, `b^{2q}∑_{|x - x₀|_∞ > b} (S Im g₀)ₓ V_{x₀x} ≤ 3B`;
* `far_step_le`: one step of `S` (range one): the far mass of `δVS` at radius `b + 1` is at most `δ∑_{|u - z|_∞ > b} V_{zu}(Sw)_u`;
* `far_one_step_le`: the one-step far bound `φ = 3KTδh²γ_q²/b^{2q}` (`(Sw)_u ≤ K(S Im g₀)_u`, `Im⟨G₀⟩_z ≤ Tw_z`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The displacement `G'^{(k)}` multiplies the column weight by `(γ_{|k|}⁻¹(x - x₀)^k)²`. -/
lemma columnWeight_displace (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ)
    (ψ : Fin M → ℂ) :
    QD.M3.columnWeight (orbDisplaceNorm γ k G') x₀ ψ x =
      ((γ (multiIndexAbs k))⁻¹ * (displacementMonomial k (x.1 - x₀.1) : ℝ)) ^ 2 * QD.M3.columnWeight G' x₀ ψ x := by
  have e : block (orbDisplaceNorm γ k G') x x₀ =
      ((((γ (multiIndexAbs k))⁻¹ * (displacementMonomial k (x.1 - x₀.1) : ℝ) : ℝ) : ℂ)) • block G' x x₀ := by
    ext b c
    simp only [block, orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold QD.M3.columnWeight QD.M3.euclidNormSq
  rw [e, Matrix.smul_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The orbital sum of the squared entries of `G^*` is `M Re X⁺_{x₀x}`. -/
lemma sq_sum_conjTranspose (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ) :
    ∑ a, ∑ b, ‖Gᴴ (x, b) (x₀, a)‖ ^ 2 = M * (twoRes G Gᴴ x₀ x).re := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_mul]
  simp only [Matrix.conjTranspose_apply, norm_star]

/-- The orbital sum of the squared entries of `G` is `M Re (X⁺)ᵀ_{x₀x}`. -/
lemma sq_sum_self (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ) :
    ∑ a, ∑ b, ‖G (x, b) (x₀, a)‖ ^ 2 = M * ((twoRes G Gᴴ)ᵀ x₀ x).re := by
  rw [Matrix.transpose_apply, QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_mul, Finset.sum_comm]

/-- **The tests of order `qeᵢ` averaged over the orbital basis**: with `M V_{x₀x} = ∑_{a,b}|G'_{(x,b)(x₀,a)}|²`,
`∑ₓ (S Im g₀)ₓ ((x - x₀)ᵢ^q)² V_{x₀x} ≤ γ_q²h² Im⟨G₀⟩_{x₀}`. -/
lemma moment_le (hM : 0 < M) {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {V : Matrix Λ Λ ℝ} (hV : ∀ x₀ x, ∑ a, ∑ b, ‖G' (x, b) (x₀, a)‖ ^ 2 = M * V x₀ x) {γ : ℕ → ℝ} {h : ℝ}
    (i : Fin 3) (q : ℕ) (hγ : 0 < γ q) (x₀ : Λ)
    (htest : ∀ a : Fin M, ∑ x, QD.M4.weightField S g₀ x *
      QD.M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) G') x₀ (Pi.single a 1) x <
        h ^ 2 * QD.M4.testU G₀ x₀ (Pi.single a 1)) :
    ∑ x, QD.M4.weightField S g₀ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x ≤
      γ q ^ 2 * h ^ 2 * (siteTrace G₀ x₀).im := by
  have hk : multiIndexAbs (Pi.single i q) = q := by simp [multiIndexAbs]
  have key : ∀ x : Λ, ∑ a : Fin M, QD.M4.weightField S g₀ x *
      QD.M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) G') x₀ (Pi.single a 1) x =
      (M : ℝ) * (γ q ^ 2)⁻¹ * (QD.M4.weightField S g₀ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x) := by
    intro x
    simp only [columnWeight_displace]
    simp only [hk, QD.Lib.displacementMonomial_single, QD.Lib.columnWeight_single]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hV]
    simp only [Pi.sub_apply]
    push_cast
    ring
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (htest a).le
  rw [← Finset.mul_sum, QD.Lib.M8TailShared.sum_testU_single hM, Finset.sum_comm, Finset.sum_congr rfl fun x _ => key x,
    ← Finset.mul_sum] at hsum
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 0 < (M : ℝ) * (γ q ^ 2)⁻¹ := by positivity
  set T := ∑ x, QD.M4.weightField S g₀ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x
  calc T = ((M : ℝ) * (γ q ^ 2)⁻¹)⁻¹ * ((M : ℝ) * (γ q ^ 2)⁻¹ * T) := by field_simp
    _ ≤ ((M : ℝ) * (γ q ^ 2)⁻¹)⁻¹ * (h ^ 2 * (M * (siteTrace G₀ x₀).im)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)
    _ = γ q ^ 2 * h ^ 2 * (siteTrace G₀ x₀).im := by field_simp

/-- **Chebyshev over the three coordinates**: moment bounds `≤ B` in each coordinate give
`b^{2q}∑_{|x - x₀|_∞ > b} wₓV_{x₀x} ≤ 3B`. -/
lemma far_moment_le {w : Λ → ℝ} (hw : 0 ≤ w) {V : Matrix Λ Λ ℝ} (hV : ∀ x₀ x, 0 ≤ V x₀ x) (q b : ℕ) (x₀ : Λ) {B : ℝ}
    (hB : ∀ i : Fin 3, ∑ x, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x ≤ B) :
    (b : ℝ) ^ (2 * q) * ∑ x ∈ (farSet x₀.1 b : Finset Λ), w x * V x₀ x ≤ 3 * B := by
  have hpt : ∀ x ∈ (farSet x₀.1 b : Finset Λ), (b : ℝ) ^ (2 * q) * (w x * V x₀ x) ≤
      ∑ i : Fin 3, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x := by
    intro x hx
    rw [mem_farSet] at hx
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (x.1 i - x₀.1 i).natAbs)
    have hi' : b < (x.1 i - x₀.1 i).natAbs := by
      unfold supDist at hx
      rwa [hi] at hx
    have hwv : 0 ≤ w x * V x₀ x := mul_nonneg (hw x) (hV x₀ x)
    have hb : (b : ℝ) ^ (2 * q) ≤ (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 := by
      have hd : (b : ℝ) ≤ |((x.1 i - x₀.1 i : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hi'.le
      have hb2 : (b : ℝ) ^ 2 ≤ ((x.1 i - x₀.1 i : ℤ) : ℝ) ^ 2 := by
        rw [← sq_abs ((x.1 i - x₀.1 i : ℤ) : ℝ)]
        exact pow_le_pow_left₀ (by positivity) hd 2
      calc (b : ℝ) ^ (2 * q) = ((b : ℝ) ^ 2) ^ q := pow_mul _ _ _
        _ ≤ (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) hb2 q
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hterm : w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x ≤
        ∑ i : Fin 3, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x :=
      Finset.single_le_sum (f := fun i : Fin 3 => w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x)
        (fun j _ => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (hV x₀ x)) (Finset.mem_univ i)
    calc (b : ℝ) ^ (2 * q) * (w x * V x₀ x) ≤ (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * (w x * V x₀ x) :=
          mul_le_mul_of_nonneg_right hb hwv
      _ = w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x := by ring
      _ ≤ _ := hterm
  rw [Finset.mul_sum]
  calc _ ≤ ∑ x ∈ (farSet x₀.1 b : Finset Λ), ∑ i : Fin 3, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ x, ∑ i : Fin 3, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (hV x₀ x)
    _ = ∑ i : Fin 3, ∑ x, w x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ q) ^ 2 * V x₀ x := Finset.sum_comm
    _ ≤ ∑ _i : Fin 3, B := Finset.sum_le_sum fun i _ => hB i
    _ = 3 * B := by simp

/-- The entries of `δVS` for a real `S`: `Re (δVS)_{zx} = δ∑_u Re V_{zu}S_{ux}`. -/
lemma re_smul_mul_cplx (V : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) (δ : ℝ) (z x : Λ) :
    (((δ : ℂ) • (V * cplx S)) z x).re = δ * ∑ u, (V z u).re * S u x := by
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_apply, cplx, Matrix.map_apply,
    Complex.re_sum, Complex.re_mul_ofReal]

/-- **One step of `S`** (range one): the far mass of `δVS` at radius `b + 1` is at most `δ∑_{|u - z|_∞ > b} Re V_{zu}(Sw)_u`. -/
lemma far_step_le {V : Matrix Λ Λ ℂ} (hV : IsNonneg V) {S : Matrix Λ Λ ℝ} (hS : ∀ u x, 0 ≤ S u x)
    (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) {w : Λ → ℝ} (hw : 0 ≤ w) {δ : ℝ} (hδ : 0 ≤ δ) (b : ℕ)
    (z : Λ) :
    wMass ((δ : ℂ) • (V * cplx S)) w z (farSet z.1 (b + 1)) ≤
      δ * ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * (S *ᵥ w) u := by
  have hg : ∀ u x, 0 ≤ (V z u).re * S u x * w x := fun u x =>
    mul_nonneg (mul_nonneg (re_nonneg_of hV z u) (hS u x)) (hw x)
  have hloc : ∀ x ∈ (farSet z.1 (b + 1) : Finset Λ),
      ∑ u, (V z u).re * S u x * w x = ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * S u x * w x := by
    intro x hx
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
    by_cases h0 : S u x = 0
    · rw [h0, mul_zero, zero_mul]
    · exfalso
      rw [mem_farSet] at hx hu
      have h1 := hSloc u x h0
      have h2 := QD.Lib.Walk.supDist_triangle x.1 u.1 z.1
      rw [QD.Lib.SupDist.supDist_comm x.1 u.1] at h2
      omega
  unfold wMass
  simp only [re_smul_mul_cplx]
  calc ∑ x ∈ (farSet z.1 (b + 1) : Finset Λ), δ * (∑ u, (V z u).re * S u x) * w x
      = δ * ∑ x ∈ (farSet z.1 (b + 1) : Finset Λ), ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * S u x * w x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← hloc x hx, mul_assoc, Finset.sum_mul]
    _ ≤ δ * ∑ x, ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * S u x * w x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => Finset.sum_nonneg fun u _ => hg u x) hδ
    _ = δ * ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * (S *ᵥ w) u := by
        rw [Finset.sum_comm]
        refine congrArg (δ * ·) (Finset.sum_congr rfl fun u _ => ?_)
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **The one-step far bound of Step 2**: the tests of order `qeᵢ` for `G'` (all `i`, sites, orbital basis vectors), with
`M Re V_{x₀x} = ∑_{a,b}|G'_{(x,b)(x₀,a)}|²`, `(Sw)_u ≤ K(S Im g₀)_u` and `Im⟨G₀⟩_z ≤ Tw_z`, give the far mass of `δVS` at radius
`b + 1` at most `3KTδh²γ_q²/b^{2q} · w_z`. -/
theorem far_one_step_le (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : ∀ u x, 0 ≤ S u x)
    (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) {g₀ : Λ → ℂ} (hwF : 0 ≤ QD.M4.weightField S g₀)
    {G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {V : Matrix Λ Λ ℂ} (hVn : IsNonneg V)
    (hV : ∀ x₀ x, ∑ a, ∑ b, ‖G' (x, b) (x₀, a)‖ ^ 2 = M * (V x₀ x).re) {γ : ℕ → ℝ} {h : ℝ} {q : ℕ} (hγ : 0 < γ q)
    (htest : ∀ (i : Fin 3) (x₀ : Λ) (a : Fin M), ∑ x, QD.M4.weightField S g₀ x *
      QD.M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) G') x₀ (Pi.single a 1) x <
        h ^ 2 * QD.M4.testU G₀ x₀ (Pi.single a 1))
    {w : Λ → ℝ} (hw : 0 ≤ w) {K T δ : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, (S *ᵥ w) u ≤ K * QD.M4.weightField S g₀ u)
    (hT : ∀ z, (siteTrace G₀ z).im ≤ T * w z) (hδ : 0 ≤ δ) {b : ℕ} (hb : 0 < b) (z : Λ) :
    wMass ((δ : ℂ) • (V * cplx S)) w z (farSet z.1 (b + 1)) ≤
      3 * K * T * δ * γ q ^ 2 * h ^ 2 / (b : ℝ) ^ (2 * q) * w z := by
  have hbq : 0 < (b : ℝ) ^ (2 * q) := by positivity
  have hmom := far_moment_le hwF (V := fun x₀ x => (V x₀ x).re) (fun x₀ x => re_nonneg_of hVn x₀ x) q b z
    (B := γ q ^ 2 * h ^ 2 * (siteTrace G₀ z).im) fun i => moment_le hM hV i q hγ z (htest i z)
  have hstep := far_step_le hVn hS hSloc hw hδ b z
  have h1 : ∑ u ∈ (farSet z.1 b : Finset Λ), (V z u).re * (S *ᵥ w) u ≤
      K * ∑ u ∈ (farSet z.1 b : Finset Λ), QD.M4.weightField S g₀ u * (V z u).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left (hK u) (re_nonneg_of hVn z u)
    linarith
  have h2 : ∑ u ∈ (farSet z.1 b : Finset Λ), QD.M4.weightField S g₀ u * (V z u).re ≤
      3 * (γ q ^ 2 * h ^ 2 * (T * w z)) / (b : ℝ) ^ (2 * q) := by
    rw [le_div_iff₀ hbq, mul_comm]
    refine hmom.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT z) (by positivity))
      (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK0)) hδ
  calc _ ≤ _ := hstep
    _ ≤ _ := h3
    _ = _ := by ring

/-- `𝒫 = δXS` does not increase the weight `Im g` of a Ward pair `X(c + τ₁S Im g) = Im g` for `δ ≤ τ₁`. -/
lemma step_wMass_le {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {c v : Λ → ℂ}
    (hc : 0 ≤ c) (hv : 0 ≤ v) {τ₁ δ : ℝ} (hτ : 0 < τ₁) (hδ : 0 ≤ δ) (hδτ : δ ≤ τ₁)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) (z : Λ) :
    wMass ((δ : ℂ) • (X * cplx S)) (fun x => (v x).re) z Finset.univ ≤ (v z).re := by
  obtain ⟨hP, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  exact wMass_le_of_mulVec_le hP hv (div_le_one_of_le₀ hδτ hτ.le) hPv z

/-- **The path count** (proof of Lemma 13.9): with `Aw ≤ w`, the one-step far bound `φw` at radius `b` and
`w ≥ d > 0`, the
unweighted far mass of the row `y` of `A^k` at radius `kb` is at most `kφw_y/d`. -/
lemma wMass_pow_far_one {A : Matrix Λ Λ ℂ} (hA : IsNonneg A) {w : Λ → ℝ} (hw : 0 ≤ w)
    (hAw : ∀ z, wMass A w z Finset.univ ≤ w z) {b : ℕ} {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : ∀ z : Λ, wMass A w z (farSet z.1 b) ≤ φ * w z) {d : ℝ} (hd : 0 < d) (hwd : ∀ x, d ≤ w x) (k : ℕ)
    (y : Λ) : wMass (A ^ k) (fun _ => 1) y (farSet y.1 (k * b)) ≤ k * φ * w y / d := by
  have h1 := wMass_le_weight (isNonneg_pow hA k) (w₁ := fun _ => 1) (w₂ := w) (c := d⁻¹)
    (fun x => by rw [← div_eq_inv_mul, le_div_iff₀ hd, one_mul]; exact hwd x) y (farSet y.1 (k * b))
  have h2 := wMass_pow_far hA hw hAw hφ0 hφ k y
  rw [div_eq_inv_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hd.le))

end QD.M8Tail
