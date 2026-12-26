module

public import QD.Proofs.PHomresp.WeakForm

/-!
# Proposition 16.3: bounds of the sesquilinear cube form

With the bounds `0 ≤ q(P) ≤ K‖P‖²_Λ` of a quadratic form (`QD.EllipticClaim.Stmt` for `B^Λ`), its sesquilinear extension is
bounded by `4K` times the `ℓ²` norms on `Λ` (`norm_sesq_polarize_le`). A comparison `|b₁(P', P) - b₂(P', P)| ≤ ε‖P'‖_Λ ‖P‖` of two
real forms on real fields with given supports (`QD.M11Interior.Stmt`) passes to the complex fields (`norm_sesq_sub_le`).
-/

@[expose] public section

namespace QD.PHomresp

variable {Λ : Finset Site}

lemma sum_ite_le (x : Site) (P : EdgeScalarField Site) :
    P x none ^ 2 + ∑ i : Fin 3, (if x + coordVec i ∈ Λ then P x (some i) ^ 2 else 0) ≤ ∑ c, P x c ^ 2 := by
  rw [Fintype.sum_option]
  gcongr with i
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma cubeNorm_le_of (p : CField) (P : EdgeScalarField Site) (hP : ∀ x c, |P x c| ≤ ‖p x c‖) : cubeNorm Λ P ≤ cn Λ p := by
  unfold cubeNorm cn
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => (sum_ite_le x P).trans (Finset.sum_le_sum fun c _ => ?_))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hP x c) 2

lemma abs_reF_le (p : CField) (x : Site) (c : Option (Fin 3)) : |reF p x c| ≤ ‖p x c‖ := Complex.abs_re_le_norm _

lemma abs_imF_le (p : CField) (x : Site) (c : Option (Fin 3)) : |imF p x c| ≤ ‖p x c‖ := Complex.abs_im_le_norm _

lemma cubeNorm_reF_le (p : CField) : cubeNorm Λ (reF p) ≤ cn Λ p := cubeNorm_le_of p _ (abs_reF_le p)

lemma cubeNorm_imF_le (p : CField) : cubeNorm Λ (imF p) ≤ cn Λ p := cubeNorm_le_of p _ (abs_imF_le p)

lemma cubeNorm_nonneg (P : EdgeScalarField Site) : 0 ≤ cubeNorm Λ P := Real.sqrt_nonneg _

/-- **The sesquilinear cube form is bounded.** -/
theorem norm_sesq_polarize_le {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
    (hQ : ∀ p, Q p = B p p) (hpos : ∀ p, 0 ≤ Q p) {K : ℝ} (hK : 0 ≤ K) (hN : ∀ p, Q p ≤ K * cubeNorm Λ p ^ 2)
    (p' p : CField) : ‖sesq (polarize Q) p' p‖ ≤ 4 * K * cn Λ p' * cn Λ p := by
  have h := norm_sesq_le (polarize Q) p' p (N' := cubeNorm Λ) (N := cubeNorm Λ) (K := K) fun P' _ P _ =>
    abs_polarize_le hQ hpos hK hN cubeNorm_nonneg P' P
  have h1 : cubeNorm Λ (reF p') + cubeNorm Λ (imF p') ≤ 2 * cn Λ p' := by
    linarith [cubeNorm_reF_le (Λ := Λ) p', cubeNorm_imF_le (Λ := Λ) p']
  have h2 : cubeNorm Λ (reF p) + cubeNorm Λ (imF p) ≤ 2 * cn Λ p := by
    linarith [cubeNorm_reF_le (Λ := Λ) p, cubeNorm_imF_le (Λ := Λ) p]
  calc _ ≤ K * (cubeNorm Λ (reF p') + cubeNorm Λ (imF p')) * (cubeNorm Λ (reF p) + cubeNorm Λ (imF p)) := h
    _ ≤ K * (2 * cn Λ p') * (2 * cn Λ p) := by
        have := cn_nonneg (Λ := Λ) p'
        gcongr
        · exact add_nonneg (cubeNorm_nonneg _) (cubeNorm_nonneg _)
    _ = 4 * K * cn Λ p' * cn Λ p := by ring

/-- The plain `ℓ²` norm of a real field. -/
noncomputable def fnorm (P : EdgeScalarField Site) : ℝ := √(∑ᶠ x : Site, ∑ c, P x c ^ 2)

lemma fnorm_le_of (p : CField) (P : EdgeScalarField Site) (hP : ∀ x c, |P x c| ≤ ‖p x c‖) (hsupp : ∀ x ∉ Λ, ∀ c, p x c = 0) :
    fnorm P ≤ cn Λ p := by
  unfold fnorm cn
  have hz : ∀ x ∉ Λ, ∑ c, P x c ^ 2 = 0 := fun x hx => Finset.sum_eq_zero fun c _ => by
    have := hP x c
    rw [hsupp x hx c, norm_zero] at this
    have : P x c = 0 := abs_nonpos_iff.1 this
    rw [this]
    ring
  rw [finsum_eq_sum_of_support_subset _ (s := Λ) fun x hx => by
    by_contra h
    exact hx (hz x h)]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun c _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hP x c) 2

/-- **A comparison of real forms passes to the sesquilinear extensions.** -/
theorem norm_sesq_sub_le (b₁ b₂ : EdgeScalarField Site → EdgeScalarField Site → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (Sp Sp' : Site → Prop) (hb : ∀ P P' : EdgeScalarField Site, (∀ x c, P x c ≠ 0 → Sp x) → (∀ x c, P' x c ≠ 0 → Sp' x) →
      |b₁ P' P - b₂ P' P| ≤ ε * cubeNorm Λ P' * fnorm P)
    (p' p : CField) (hp : ∀ x c, p x c ≠ 0 → Sp x) (hp' : ∀ x c, p' x c ≠ 0 → Sp' x) (hsupp : ∀ x ∉ Λ, ∀ c, p x c = 0) :
    ‖sesq b₁ p' p - sesq b₂ p' p‖ ≤ 4 * ε * cn Λ p' * cn Λ p := by
  rw [sesq_sub_form]
  have hre : ∀ x c, reF p x c ≠ 0 → Sp x := fun x c h => hp x c fun h0 => h (by simp [reF, h0])
  have him : ∀ x c, imF p x c ≠ 0 → Sp x := fun x c h => hp x c fun h0 => h (by simp [imF, h0])
  have hre' : ∀ x c, reF p' x c ≠ 0 → Sp' x := fun x c h => hp' x c fun h0 => h (by simp [reF, h0])
  have him' : ∀ x c, imF p' x c ≠ 0 → Sp' x := fun x c h => hp' x c fun h0 => h (by simp [imF, h0])
  have h := norm_sesq_le (fun P' P => b₁ P' P - b₂ P' P) p' p (N' := cubeNorm Λ) (N := fnorm) (K := ε) fun P' hP' P hP => by
    have hP1 : ∀ x c, P x c ≠ 0 → Sp x := by
      rcases hP with rfl | rfl
      · exact hre
      · exact him
    have hP2 : ∀ x c, P' x c ≠ 0 → Sp' x := by
      rcases hP' with rfl | rfl
      · exact hre'
      · exact him'
    exact hb P P' hP1 hP2
  have h1 : cubeNorm Λ (reF p') + cubeNorm Λ (imF p') ≤ 2 * cn Λ p' := by
    linarith [cubeNorm_reF_le (Λ := Λ) p', cubeNorm_imF_le (Λ := Λ) p']
  have h2 : fnorm (reF p) + fnorm (imF p) ≤ 2 * cn Λ p := by
    linarith [fnorm_le_of (Λ := Λ) p _ (abs_reF_le p) hsupp, fnorm_le_of (Λ := Λ) p _ (abs_imF_le p) hsupp]
  calc _ ≤ ε * (cubeNorm Λ (reF p') + cubeNorm Λ (imF p')) * (fnorm (reF p) + fnorm (imF p)) := h
    _ ≤ ε * (2 * cn Λ p') * (2 * cn Λ p) := by
        have := cn_nonneg (Λ := Λ) p'
        gcongr
        · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 4 * ε * cn Λ p' * cn Λ p := by ring

end QD.PHomresp
