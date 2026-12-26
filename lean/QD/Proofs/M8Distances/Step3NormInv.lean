module

public import QD.Proofs.M8Distances.SegHalf

/-!
# Lemma 13.8, Step 3: `NormInv` of the continuation factors on the live set (proof of Lemma 13.8)

The continuation hypotheses of Lemma 7.10 at `(s, s') = (t, s')`, for the conjugate pair `X = 𝒳(G, G^*)`:
`NormInv (1 - (s' - t)XS)` and `NormInv (1 - (s' - t)SX)`. On the live set the distance from the walk is `≤ ε₂`, so
`(1 - t + |Δ|)‖X - K‖ ≤ ε₂` with `K = K_t = (λ - tS)⁻¹`, `λ = |m|^{-2}`. The reference factor is
`1 - (s' - t)K_tS = K_t(λ - s'S)`, with inverse `1 + (s' - t)(λ - s'S)⁻¹S`, so (Neumann series, `‖S‖ ≤ 1`, `s' < λ`)
`‖(1 - (s' - t)K_tS)⁻¹‖ ≤ (λ - t)/(λ - s')` and `‖1 - (s' - t)K_tS‖ ≤ 2`; `K_t` commutes with `S`. The actual factor differs
by `(s' - t)(X - K)S`, of norm `≤ ε₂`, so for `B ≥ (λ - t)/(λ - s')` with `Bε₂ ≤ 1/2` it is invertible with inverse `≤ 2B`
(normalization `l = 1`).

* `resolvent_facts`, `refFactor_facts`: the reference factor.
* `inv_perturb`, `normInvAt_of_ref`: the perturbation.
* `norm_sub_walk_le`: the operator-norm part of `distFromWalk`.
* **`normInv_cont_of_dist`**: both continuation factors satisfy `NormInvAt 𝖶 K A` for `2B ≤ min(𝖶^K, A)`, `3 ≤ A`.
* `ratio_le`: in the bulk `s' < λ` and `(λ - t)/(λ - s') ≤ (8/√(4 - A²))(1 - t + η)/(1 - s' + η)`, i.e. `≤ 32/√(4 - A²)`
  where `h(s') ≤ 2h(t)`.

The ratio `(λ - t)/(λ - s')` is bounded on the intervals of Step 3 (`h ≤ 2h_in` up to the horizon) by the numerics.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

lemma norm_real_smul_le {r : ℝ} (hr : 0 ≤ r) (A : Matrix Λ Λ ℂ) : ‖((r : ℝ) : ℂ) • A‖ ≤ r * ‖A‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- `λ - uS` is invertible with `‖(λ - uS)⁻¹‖ ≤ (λ - u)⁻¹` for `0 ≤ u < λ`, `‖S‖ ≤ 1`. -/
lemma resolvent_facts {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {lam u : ℝ} (hu : 0 ≤ u) (hul : u < lam) :
    IsUnit ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S) ∧
      ‖((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S)⁻¹‖ ≤ (lam - u)⁻¹ := by
  have hA : ‖(u : ℂ) • cplx S‖ ≤ u := (norm_real_smul_le hu _).trans (mul_le_of_le_one_right hu hS)
  have hl : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h := QD.Lib.Walk.isUnit_and_norm_inv_le (a := (lam : ℂ)) hA (by rw [hl]; exact hul)
  rwa [hl] at h

/-- **The reference continuation factor** `1 - (s' - t)K_tS = K_t(λ - s'S)`. -/
theorem refFactor_facts {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {lam t s' : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs : s' < lam) {K : Matrix Λ Λ ℂ} (hKdef : K = ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)⁻¹) :
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (K * cplx S)) ∧
      ‖(1 - ((s' - t : ℝ) : ℂ) • (K * cplx S))⁻¹‖ ≤ (lam - t) / (lam - s') ∧
      ‖1 - ((s' - t : ℝ) : ℂ) • (K * cplx S)‖ ≤ 2 ∧ K * cplx S = cplx S * K := by
  have hst : 0 ≤ s' - t := by linarith
  obtain ⟨hBu, hK⟩ := resolvent_facts hS ht (hts.trans_lt hs)
  obtain ⟨hDu, hDi⟩ := resolvent_facts hS (ht.trans hts) hs
  rw [← hKdef] at hK
  set B : Matrix Λ Λ ℂ := (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S with hBdef
  set D : Matrix Λ Λ ℂ := (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (s' : ℂ) • cplx S with hDdef
  have hBd := (Matrix.isUnit_iff_isUnit_det B).1 hBu
  have hDd := (Matrix.isUnit_iff_isUnit_det D).1 hDu
  have hKB : K * B = 1 := by rw [hKdef]; exact Matrix.nonsing_inv_mul B hBd
  have hBK : B * K = 1 := by rw [hKdef]; exact Matrix.mul_nonsing_inv B hBd
  have hDB : D = B - ((s' - t : ℝ) : ℂ) • cplx S := by
    rw [hBdef, hDdef]
    push_cast
    rw [sub_smul]
    abel
  have hZ : 1 - ((s' - t : ℝ) : ℂ) • (K * cplx S) = K * D := by
    rw [hDB, Matrix.mul_sub, hKB, Matrix.mul_smul]
  have hKu : IsUnit K := ⟨⟨K, B, hKB, hBK⟩, rfl⟩
  have hKinv : K⁻¹ = B := by rw [hKdef]; exact Matrix.nonsing_inv_nonsing_inv B hBd
  have hc : B * cplx S = cplx S * B :=
    (((Commute.one_left (cplx S)).smul_left (lam : ℂ)).sub_left ((Commute.refl (cplx S)).smul_left (t : ℂ))).eq
  have hKS : K * cplx S = cplx S * K := by
    calc K * cplx S = K * cplx S * (B * K) := by rw [hBK, Matrix.mul_one]
      _ = K * (B * cplx S) * K := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = cplx S * K := by rw [← Matrix.mul_assoc K B, hKB, Matrix.one_mul]
  have hSn : ‖cplx S‖ ≤ 1 := hS
  refine ⟨hZ ▸ hKu.mul hDu, ?_, ?_, hKS⟩
  · rw [hZ, Matrix.mul_inv_rev, hKinv]
    have e : D⁻¹ * B = 1 + ((s' - t : ℝ) : ℂ) • (D⁻¹ * cplx S) := by
      rw [show B = D + ((s' - t : ℝ) : ℂ) • cplx S by rw [hDB, sub_add_cancel], Matrix.mul_add,
        Matrix.nonsing_inv_mul D hDd, Matrix.mul_smul]
    have hq : (lam - t) / (lam - s') = 1 + (s' - t) * (lam - s')⁻¹ := by
      field_simp [(by linarith : lam - s' ≠ 0)]
      ring
    rw [e, hq]
    refine (norm_add_le _ _).trans (add_le_add matOpNorm_one_le ?_)
    refine (norm_real_smul_le hst _).trans (mul_le_mul_of_nonneg_left ?_ hst)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hSn |>.trans hDi)
  · have h1 : ‖((s' - t : ℝ) : ℂ) • (K * cplx S)‖ ≤ (s' - t) * (lam - t)⁻¹ :=
      (norm_real_smul_le hst _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hSn |>.trans hK)) hst)
    have h2 : (s' - t) * (lam - t)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by linarith)).2 (by linarith)
    have h3 : ‖1 - ((s' - t : ℝ) : ℂ) • (K * cplx S)‖ ≤ ‖(1 : Matrix Λ Λ ℂ)‖ + ‖((s' - t : ℝ) : ℂ) • (K * cplx S)‖ :=
      norm_sub_le _ _
    have h4 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := matOpNorm_one_le
    linarith

/-- **Perturbation of an invertible matrix**: `B‖E‖ ≤ 1/2` with `‖Z₀⁻¹‖ ≤ B` gives `‖(Z₀ - E)⁻¹‖ ≤ 2B`. -/
lemma inv_perturb {Z₀ E : Matrix Λ Λ ℂ} {B : ℝ} (hZ₀ : IsUnit Z₀) (hB : ‖Z₀⁻¹‖ ≤ B) (hE : B * ‖E‖ ≤ 1 / 2) :
    IsUnit (Z₀ - E) ∧ ‖(Z₀ - E)⁻¹‖ ≤ 2 * B := by
  have hd := (Matrix.isUnit_iff_isUnit_det Z₀).1 hZ₀
  have hF : ‖Z₀⁻¹ * E‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans hE)
  obtain ⟨hu, hi⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hF (by rw [norm_one]; norm_num)
  simp only [one_smul, norm_one] at hu hi
  have e : Z₀ - E = Z₀ * (1 - Z₀⁻¹ * E) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z₀ hd, Matrix.one_mul]
  rw [e]
  refine ⟨hZ₀.mul hu, ?_⟩
  rw [Matrix.mul_inv_rev]
  calc ‖(1 - Z₀⁻¹ * E)⁻¹ * Z₀⁻¹‖ ≤ ‖(1 - Z₀⁻¹ * E)⁻¹‖ * ‖Z₀⁻¹‖ := norm_mul_le _ _
    _ ≤ 2 * B := mul_le_mul (hi.trans (by norm_num)) hB (norm_nonneg _) (by norm_num)

/-- `NormInvAt` of a perturbation `Z₀ - E` of a reference factor (`l = 1`). -/
lemma normInvAt_of_ref {Z₀ E : Matrix Λ Λ ℂ} {B ε Wt Kp A : ℝ} (hu : IsUnit Z₀) (hi : ‖Z₀⁻¹‖ ≤ B) (hn : ‖Z₀‖ ≤ 2)
    (hE : ‖E‖ ≤ ε) (hB1 : 1 ≤ B) (hsmall : B * ε ≤ 1 / 2) (hW : 2 * B ≤ Wt ^ Kp) (hA : 3 ≤ A) (hA' : 2 * B ≤ A) :
    NormInvAt Wt Kp A (Z₀ - E) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hE
  have hε : ε ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hε0 hB1) hsmall
  obtain ⟨hu', hi'⟩ := inv_perturb hu hi ((mul_le_mul_of_nonneg_left hE (by linarith)).trans hsmall)
  have hZ : ‖Z₀ - E‖ ≤ A := by
    have := norm_sub_le Z₀ E
    linarith
  refine ⟨hu', hi'.trans hW, 1, one_pos, ?_, ?_⟩
  · rw [inv_one, Complex.ofReal_one, one_smul]
    exact hZ
  · rw [Complex.ofReal_one, one_smul]
    exact hi'.trans hA'

/-- The operator-norm part of the distance from the walk: `(1 - t + |Δ|)‖X - K_t‖ ≤ ε₂`. -/
lemma norm_sub_walk_le {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {t ε₂ : ℝ} {ζ : ℂ} {g : Λ → ℂ} {X : Matrix Λ Λ ℂ}
    (hε : 0 ≤ ε₂) (hd : distFromWalk S 𝒬 t ζ (conj ζ) (scStieltjes ζ) (conj (scStieltjes ζ)) g (fun x => conj (g x)) X ≤
      ENNReal.ofReal ε₂) :
    (1 - t + ‖specGap ζ (conj ζ)‖) * ‖X - walkKernel S t (scStieltjes ζ) (conj (scStieltjes ζ))‖ ≤ ε₂ := by
  unfold distFromWalk distOpp at hd
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 (le_trans (le_trans le_add_self le_self_add) hd)

/-- `λ(m, m̄) = |m|^{-2}`. -/
lemma walkLambda_conj (m : ℂ) : walkLambda m (conj m) = (((Complex.normSq m)⁻¹ : ℝ) : ℂ) := by
  rw [walkLambda, Complex.mul_conj, Complex.ofReal_inv]

/-- **`NormInv` of the two continuation factors** of Lemma 7.10 for the conjugate pair at a live time `t`, horizon
`s' ∈ [t, 1]`, `s' < λ = |m|^{-2}`, given `B ≥ (λ - t)/(λ - s')` with `Bε₂ ≤ 1/2`. -/
theorem normInv_cont_of_dist {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {𝒬 : Matrix Λ Λ ℂ} {t s' ε₂ B Wt Kp A : ℝ}
    {ζ : ℂ} {g : Λ → ℂ} {X : Matrix Λ Λ ℂ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (hε : 0 ≤ ε₂)
    (hd : distFromWalk S 𝒬 t ζ (conj ζ) (scStieltjes ζ) (conj (scStieltjes ζ)) g (fun x => conj (g x)) X ≤
      ENNReal.ofReal ε₂)
    (hlam : s' < (Complex.normSq (scStieltjes ζ))⁻¹)
    (hB : ((Complex.normSq (scStieltjes ζ))⁻¹ - t) / ((Complex.normSq (scStieltjes ζ))⁻¹ - s') ≤ B)
    (hsmall : B * ε₂ ≤ 1 / 2) (hW : 2 * B ≤ Wt ^ Kp) (hA : 3 ≤ A) (hA' : 2 * B ≤ A) :
    NormInvAt Wt Kp A (1 - ((s' - t : ℝ) : ℂ) • (X * cplx S)) ∧
      NormInvAt Wt Kp A (1 - ((s' - t : ℝ) : ℂ) • (cplx S * X)) := by
  set lam := (Complex.normSq (scStieltjes ζ))⁻¹ with hlamdef
  set K := walkKernel S t (scStieltjes ζ) (conj (scStieltjes ζ)) with hK
  have hKdef : K = ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)⁻¹ := by
    rw [hK, walkKernel, walkLambda_conj]
  obtain ⟨hu, hi, hn, hKS⟩ := refFactor_facts hS ht hts hlam hKdef
  have hB1 : 1 ≤ B := le_trans ((one_le_div (by linarith)).2 (by linarith)) hB
  have hdist := norm_sub_walk_le hε hd
  rw [← hK] at hdist
  have hst : 0 ≤ s' - t := by linarith
  have hc : (s' - t) * ‖X - K‖ ≤ ε₂ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (specGap ζ (conj ζ))]) (norm_nonneg _)) hdist
  have hSn : ‖cplx S‖ ≤ 1 := hS
  have hE1 : ‖((s' - t : ℝ) : ℂ) • ((X - K) * cplx S)‖ ≤ ε₂ :=
    (norm_real_smul_le hst _).trans (le_trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hSn)) hst) hc)
  have hE2 : ‖((s' - t : ℝ) : ℂ) • (cplx S * (X - K))‖ ≤ ε₂ :=
    (norm_real_smul_le hst _).trans (le_trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hSn)) hst) hc)
  have e1 : 1 - ((s' - t : ℝ) : ℂ) • (X * cplx S) =
      (1 - ((s' - t : ℝ) : ℂ) • (K * cplx S)) - ((s' - t : ℝ) : ℂ) • ((X - K) * cplx S) := by
    rw [Matrix.sub_mul, smul_sub]
    abel
  have e2 : 1 - ((s' - t : ℝ) : ℂ) • (cplx S * X) =
      (1 - ((s' - t : ℝ) : ℂ) • (K * cplx S)) - ((s' - t : ℝ) : ℂ) • (cplx S * (X - K)) := by
    rw [hKS, Matrix.mul_sub, smul_sub]
    abel
  rw [e1, e2]
  exact ⟨normInvAt_of_ref hu (hi.trans hB) hn hE1 hB1 hsmall hW hA hA',
    normInvAt_of_ref hu (hi.trans hB) hn hE2 hB1 hsmall hW hA hA'⟩

/-- **The ratio of the continuation factor** in the bulk: for `z = E + iη` (`|E| ≤ A < 2`, `0 < η ≤ 1`), `t ≤ s' ≤ 1`,
`s' < λ = |m|^{-2} = 1 + η/Im m` and `(λ - t)/(λ - s') ≤ (8/√(4 - A²))(1 - t + η)/(1 - s' + η)` (`Im m ≥ √(4 - A²)/8`). -/
lemma ratio_le {E η A t s' : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hη : 0 < η) (hη1 : η ≤ 1) (hts : t ≤ s') (hs1 : s' ≤ 1) :
    s' < (Complex.normSq (scStieltjes ⟨E, η⟩))⁻¹ ∧
      ((Complex.normSq (scStieltjes ⟨E, η⟩))⁻¹ - t) / ((Complex.normSq (scStieltjes ⟨E, η⟩))⁻¹ - s') ≤
        8 / √(4 - A ^ 2) * ((1 - t + η) / (1 - s' + η)) := by
  set m := scStieltjes ⟨E, η⟩ with hmdef
  have hz : 0 < (⟨E, η⟩ : ℂ).im := hη
  have hv : 0 < m.im := im_scStieltjes_pos_of_re hz (show |(⟨E, η⟩ : ℂ).re| < 2 from hE.trans_lt hA)
  obtain ⟨hm1, hlam, hv2⟩ := QD.Lib.Semicircle.root_bounds (QD.Lib.Semicircle.scStieltjes_equation hz).1
    (show |(⟨E, η⟩ : ℂ).re| ≤ A from hE) hA (show |(⟨E, η⟩ : ℂ).im| ≤ 1 by rw [abs_of_pos hz]; exact hη1)
    (mul_pos hz hv).le hv.ne'
  rw [show |(⟨E, η⟩ : ℂ).im| = η from abs_of_pos hz, abs_of_pos hv, ← Complex.normSq_eq_norm_sq] at hlam
  rw [hlam]
  have hv1 : m.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm m).trans hm1)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have hc : 0 < √(4 - A ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hvc : √(4 - A ^ 2) / 8 ≤ m.im := by
    have h := Real.sqrt_le_sqrt hv2
    rwa [Real.sqrt_sq hv.le, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 64),
      show √(64 : ℝ) = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hr : η ≤ η / m.im := le_div_self hη.le hv hv1
  have ht1 : 0 ≤ 1 - t := by linarith
  refine ⟨by linarith [div_pos hη hv], ?_⟩
  have hnum : 1 + η / m.im - t ≤ (1 - t + η) / m.im := by
    rw [add_div]
    linarith [le_div_self ht1 hv hv1]
  have hden : 1 - s' + η ≤ 1 + η / m.im - s' := by linarith
  have hinv : 1 / m.im ≤ 8 / √(4 - A ^ 2) := by
    have h := one_div_le_one_div_of_le (by positivity) hvc
    rwa [one_div_div] at h
  calc (1 + η / m.im - t) / (1 + η / m.im - s') ≤ (1 - t + η) / m.im / (1 - s' + η) :=
        div_le_div₀ (by positivity) hnum (by linarith) hden
    _ = 1 / m.im * ((1 - t + η) / (1 - s' + η)) := by ring
    _ ≤ 8 / √(4 - A ^ 2) * ((1 - t + η) / (1 - s' + η)) :=
        mul_le_mul_of_nonneg_right hinv (div_nonneg (by linarith) (by linarith))

end QD.M8Distances
