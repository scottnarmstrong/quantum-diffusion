module

public import QD.Proofs.M14Hopping.Form
public import QD.Lib.SphereNet

/-!
# Lemma 19.7: the nets and the reduction of unit inputs to net points

"For each unit input, some interval `[J^{-ν_h(i+1)}, J^{-ν_h(i)})` contains no site
norm. Take `ν' = ν_h(i)`, `ν'' = ν_h(i+1)` and keep the sites of norm at least `J^{-ν'}`. They form a nonempty set `𝒜` …
Discard the other components, normalize, and approximate by a point of a fixed `J^{-ν''}`-net of the unit sphere on `𝒜`."
Here `θ i = J^{-ν_h(i)}`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

variable {σ T : Type*} [Fintype σ] [DecidableEq σ] [Fintype T] {M : ℕ}

/-- The norm of the component of `u` at the site `x`. -/
noncomputable def siteNorm (u : σ × Fin M → ℂ) (x : σ) : ℝ :=
  √(∑ o, ‖u (x, o)‖ ^ 2)

omit [DecidableEq σ] in
lemma sum_siteNorm_sq (u : σ × Fin M → ℂ) : ∑ x, siteNorm u x ^ 2 = ∑ p, ‖u p‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype σ] [DecidableEq σ] in
lemma siteNorm_eq_norm (u : σ × Fin M → ℂ) (x : σ) :
    siteNorm u x = ‖(WithLp.toLp 2 fun o => u (x, o) : EuclideanSpace ℂ (Fin M))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

omit [DecidableEq σ] in
/-- A net of the unit sphere of the vectors supported on the sites of `A`. -/
lemma exists_support_net (A : Finset σ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (σ × Fin M → ℂ), (N.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * (A.card * M)) ∧
      (∀ w ∈ N, ∑ p, ‖w p‖ ^ 2 = 1) ∧
      ∀ v : σ × Fin M → ℂ, ∑ p, ‖v p‖ ^ 2 = 1 → (∀ x ∉ A, ∀ o, v (x, o) = 0) →
        ∃ w ∈ N, (∀ x ∉ A, ∀ o, w (x, o) = 0) ∧ ∑ p, ‖v p - w p‖ ^ 2 ≤ ε ^ 2 := by
  classical
  obtain ⟨N, ⟨hN1, hN2⟩, hcard⟩ := QD.Lib.SphereNet.exists_net (A.card * M) hε
  set g : Fin (A.card * M) ≃ A × Fin M :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])).symm with hg
  set emb : Fin (A.card * M) → σ × Fin M := fun j => (((g j).1 : σ), (g j).2) with hemb
  have hinj : Function.Injective emb := fun i j h => by
    have h1 : ((g i).1 : σ) = (g j).1 ∧ (g i).2 = (g j).2 := Prod.mk.inj h
    exact g.injective (Prod.ext (Subtype.ext h1.1) h1.2)
  have hrange : ∀ p : σ × Fin M, p.1 ∈ A → p ∈ Set.range emb := fun p hp =>
    ⟨g.symm (⟨p.1, hp⟩, p.2), by simp [hemb]⟩
  set ext : EuclideanSpace ℂ (Fin (A.card * M)) → σ × Fin M → ℂ :=
    fun w p => Function.extend emb w.ofLp 0 p with hext
  have hsupp : ∀ w, ∀ x ∉ A, ∀ o, ext w (x, o) = 0 := by
    intro w x hx o
    refine Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hx ?_
    rw [hemb] at hj
    have h1 : ((g j).1 : σ) = x := (Prod.mk.inj hj).1
    exact h1 ▸ (g j).1.2
  have hsum : ∀ f : σ × Fin M → ℂ, (∀ x ∉ A, ∀ o, f (x, o) = 0) → ∑ p, ‖f p‖ ^ 2 = ∑ j, ‖f (emb j)‖ ^ 2 := by
    intro f hf
    refine (Fintype.sum_of_injective emb hinj _ _ (fun p hp => ?_) fun j => rfl).symm
    have : p.1 ∉ A := fun c => hp (hrange p c)
    rw [hf p.1 this p.2, norm_zero, zero_pow two_ne_zero]
  have hext_emb : ∀ w j, ext w (emb j) = w j := fun w j => hinj.extend_apply _ _ _
  refine ⟨N.image ext, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.2 Finset.card_image_le).trans hcard
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [hsum _ (hsupp z)]
    simp only [hext_emb]
    rw [← EuclideanSpace.norm_sq_eq, hN1 z hz, one_pow]
  · intro v hv hvA
    set z : EuclideanSpace ℂ (Fin (A.card * M)) := WithLp.toLp 2 fun j => v (emb j) with hz
    have hz1 : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← hv, hsum v hvA]
      nlinarith [norm_nonneg z]
    obtain ⟨y, hy, hyz⟩ := hN2 z hz1
    refine ⟨ext y, Finset.mem_image_of_mem _ hy, hsupp y, ?_⟩
    rw [hsum (fun p => v p - ext y p) fun x hx o => by rw [hvA x hx o, hsupp y x hx o, sub_zero]]
    have h1 : ∑ j, ‖v (emb j) - ext y (emb j)‖ ^ 2 = ‖z - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hext_emb]
      rfl
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hyz 2

/-- Every unit input is close to a multiple of a net point whose site norms are large on its support. -/
lemma exists_netPoint {K : ℕ} (hσ : Fintype.card σ ≤ K) {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i) (hanti : Antitone θ)
    (h34 : ∀ i, (K : ℝ) * θ (i + 1) ^ 2 ≤ 3 / 4) (hhalf : ∀ i, θ (i + 1) ≤ θ i / 2)
    (N : Finset σ → ℕ → Finset (σ × Fin M → ℂ))
    (hN : ∀ A i, ∀ v : σ × Fin M → ℂ, ∑ p, ‖v p‖ ^ 2 = 1 → (∀ x ∉ A, ∀ o, v (x, o) = 0) →
      ∃ w ∈ N A i, (∀ x ∉ A, ∀ o, w (x, o) = 0) ∧ ∑ p, ‖v p - w p‖ ^ 2 ≤ θ (i + 1) ^ 2)
    (u : σ × Fin M → ℂ) (hu : ∑ p, ‖u p‖ ^ 2 = 1) :
    ∃ i ∈ Finset.range (K + 1), ∃ A : Finset σ, A.Nonempty ∧ ∃ w ∈ N A i, (∀ x ∈ A, θ i / 2 ≤ siteNorm w x) ∧
      ∃ α : ℝ, 1 / 2 ≤ α ∧ ∑ p, ‖u p - (α : ℂ) * w p‖ ^ 2 ≤ (K + 1) * θ (i + 1) ^ 2 := by
  classical
  -- an empty interval
  obtain ⟨i, hi, hgap⟩ : ∃ i ∈ Finset.range (K + 1), ∀ x, θ (i + 1) ≤ siteNorm u x → θ i ≤ siteNorm u x := by
    by_contra h
    push Not at h
    choose f hf1 hf2 using fun i : Fin (K + 1) => h i (Finset.mem_range.2 i.2)
    have hlt : ∀ i j : Fin (K + 1), i < j → f i ≠ f j := by
      intro i j hij c
      have h1 : θ j ≤ θ (i + 1) := hanti (by exact_mod_cast hij)
      have h2 := hf1 i
      have h3 := hf2 j
      rw [← c] at h3
      linarith
    have hfi : Function.Injective f := fun i j c => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd c (hlt i j h)
      · exact h
      · exact absurd c.symm (hlt j i h)
    have := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_fin] at this
    omega
  set A : Finset σ := Finset.univ.filter fun x => θ i ≤ siteNorm u x with hA
  set uA : σ × Fin M → ℂ := fun p => if p.1 ∈ A then u p else 0 with huA
  set rest : ℝ := ∑ p, ‖u p - uA p‖ ^ 2 with hrest
  have hrest_le : rest ≤ K * θ (i + 1) ^ 2 := by
    have h1 : rest = ∑ x, if x ∈ A then 0 else siteNorm u x ^ 2 := by
      rw [hrest, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · simp [huA, hx]
      · rw [ite_eq_right hx, siteNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [huA, hx]
    rw [h1]
    refine (Finset.sum_le_sum (g := fun _ => θ (i + 1) ^ 2) fun x _ => ?_).trans ?_
    · split_ifs with hx
      · exact sq_nonneg _
      · refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge fun c => hx ?_) 2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgap x c⟩
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hσ) (sq_nonneg _)
  have hsplit : ∑ p, ‖uA p‖ ^ 2 = 1 - rest := by
    rw [eq_sub_iff_add_eq, hrest, ← Finset.sum_add_distrib, ← hu]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ A <;> simp [huA, hp]
  have hrest0 : 0 ≤ rest := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set α : ℝ := √(1 - rest) with hα
  have h14 : 1 / 4 ≤ 1 - rest := by linarith [h34 i]
  have hα2 : α ^ 2 = 1 - rest := Real.sq_sqrt (by linarith)
  have hαhalf : 1 / 2 ≤ α := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hα0 : 0 < α := by linarith
  have hα1 : α ≤ 1 := by
    have h1 : α ≤ √1 := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at h1
  set v : σ × Fin M → ℂ := fun p => (α : ℂ)⁻¹ * uA p with hv
  have hv1 : ∑ p, ‖v p‖ ^ 2 = 1 := by
    simp only [hv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le, mul_pow, inv_pow]
    rw [← Finset.mul_sum, hsplit, ← hα2, inv_mul_cancel₀ (pow_ne_zero 2 hα0.ne')]
  have hvA : ∀ x ∉ A, ∀ o, v (x, o) = 0 := fun x hx o => by simp [hv, huA, hx]
  have hAne : A.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun c => ?_
    have h0 : ∑ p, ‖uA p‖ ^ 2 = 0 := Finset.sum_eq_zero fun p _ => by simp [huA, c]
    rw [hsplit] at h0
    linarith
  obtain ⟨w, hw, hwA, hvw⟩ := hN A i v hv1 hvA
  refine ⟨i, hi, A, hAne, w, hw, fun x hx => ?_, α, hαhalf, ?_⟩
  · have h1 : θ i ≤ siteNorm v x := by
      have e : siteNorm v x = α⁻¹ * siteNorm u x := by
        have e1 : ∑ o, ‖v (x, o)‖ ^ 2 = (α⁻¹) ^ 2 * ∑ o, ‖u (x, o)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          simp [hv, huA, hx, mul_pow, abs_of_pos hα0]
        rw [siteNorm, siteNorm, e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hα0.le)]
      rw [e]
      refine ((Finset.mem_filter.1 hx).2).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_)
      exact (one_le_inv₀ hα0).2 hα1
    have h2 : siteNorm (v - w) x ≤ θ (i + 1) := by
      have h3 : siteNorm (v - w) x ^ 2 ≤ θ (i + 1) ^ 2 := by
        refine le_trans ?_ hvw
        have e := sum_siteNorm_sq (v - w)
        refine le_trans ?_ (e.le.trans_eq rfl)
        exact Finset.single_le_sum (f := fun y => siteNorm (v - w) y ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ x)
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (hθ _).le).1 h3
    have h4 : siteNorm v x ≤ siteNorm w x + siteNorm (v - w) x := by
      rw [siteNorm_eq_norm, siteNorm_eq_norm, siteNorm_eq_norm]
      refine norm_le_norm_add_norm_sub' _ _
    linarith [hhalf i]
  · have e : ∑ p, ‖u p - (α : ℂ) * w p‖ ^ 2 = rest + α ^ 2 * ∑ p, ‖v p - w p‖ ^ 2 := by
      rw [hrest, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
      by_cases hp : p.1 ∈ A
      · have e1 : uA p = u p := by simp [huA, hp]
        have e2 : u p - (α : ℂ) * w p = (α : ℂ) * (v p - w p) := by
          simp only [hv, e1]
          rw [mul_sub, mul_inv_cancel_left₀ hαc]
        rw [e1, e2, sub_self, norm_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
        ring
      · have e1 : uA p = 0 := by simp [huA, hp]
        have e2 : w p = 0 := hwA p.1 hp p.2
        have e3 : v p = 0 := hvA p.1 hp p.2
        simp [e1, e2, e3]
    rw [e]
    have h1 : α ^ 2 * ∑ p, ‖v p - w p‖ ^ 2 ≤ 1 * θ (i + 1) ^ 2 :=
      mul_le_mul (pow_le_one₀ hα0.le hα1) hvw (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    linarith

/-- The lower bound of the form on all unit inputs follows from its lower bounds on the net points. -/
lemma form_lower {K : ℕ} (hσ : Fintype.card σ ≤ K) {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i) (hanti : Antitone θ)
    (h34 : ∀ i, (K : ℝ) * θ (i + 1) ^ 2 ≤ 3 / 4) (hhalf : ∀ i, θ (i + 1) ≤ θ i / 2)
    (N : Finset σ → ℕ → Finset (σ × Fin M → ℂ))
    (hN : ∀ A i, ∀ v : σ × Fin M → ℂ, ∑ p, ‖v p‖ ^ 2 = 1 → (∀ x ∉ A, ∀ o, v (x, o) = 0) →
      ∃ w ∈ N A i, (∀ x ∉ A, ∀ o, w (x, o) = 0) ∧ ∑ p, ‖v p - w p‖ ^ 2 ≤ θ (i + 1) ^ 2)
    [DecidableEq T] {C : Matrix T T ℂ} (hC : C.PosSemidef) {Cn wb L : ℝ} (hCn : matOpNorm C ≤ Cn)
    (W : Matrix T (σ × Fin M) ℂ) (hW : ∀ y, ∑ r, ‖(W *ᵥ y) r‖ ^ 2 ≤ wb ^ 2 * ∑ p, ‖y p‖ ^ 2) {ε : ℕ → ℝ}
    (hε : ∀ i ∈ Finset.range (K + 1), 8 * L + 8 * (Cn * (wb ^ 2 * ((K + 1) * θ (i + 1) ^ 2))) ≤ ε i)
    (hnet : ∀ i ∈ Finset.range (K + 1), ∀ A : Finset σ, A.Nonempty → ∀ w ∈ N A i,
      (∀ x ∈ A, θ i / 2 ≤ siteNorm w x) → ε i < qf C (W *ᵥ w))
    (u : σ × Fin M → ℂ) (hu : ∑ p, ‖u p‖ ^ 2 = 1) : L ≤ qf C (W *ᵥ u) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, A, hA, w, hw, hwA, α, hα, hr⟩ := exists_netPoint hσ hθ hanti h34 hhalf N hN u hu
  set r : σ × Fin M → ℂ := fun p => u p - (α : ℂ) * w p with hrdef
  have hα0 : 0 < α := by linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have e : W *ᵥ w = (α : ℂ)⁻¹ • (W *ᵥ u + (-1 : ℂ) • (W *ᵥ r)) := by
    have e1 : w = (α : ℂ)⁻¹ • (u + (-1 : ℂ) • r) := by
      funext p
      simp only [hrdef, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    conv_lhs => rw [e1]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 := hnet i hi A hA w hw hwA
  rw [e, qf_smul] at h1
  have h2 : ‖(α : ℂ)⁻¹‖ ^ 2 ≤ 4 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le, inv_pow]
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) hα 2
    have h4 := inv_anti₀ (by norm_num) h3
    norm_num at h4 ⊢
    exact h4
  have h3 := qf_add_le hC (W *ᵥ u) ((-1 : ℂ) • (W *ᵥ r))
  rw [qf_smul C (-1), norm_neg, norm_one, one_pow, one_mul] at h3
  have hCn0 : 0 ≤ Cn := (norm_nonneg _).trans hCn
  have h4 : qf C (W *ᵥ r) ≤ Cn * (wb ^ 2 * ((K + 1) * θ (i + 1) ^ 2)) := by
    refine (qf_le_opNorm C _).trans (mul_le_mul hCn ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCn0)
    exact (hW r).trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  have h5 := qf_nonneg hC (W *ᵥ u + (-1 : ℂ) • (W *ᵥ r))
  have h6 := mul_le_mul_of_nonneg_right h2 h5
  linarith [hε i hi]

end QD.M14Hopping
