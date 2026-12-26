module

public import QD.Lib.LocalityCentred
public import QD.Defs.M7.ContinuationIto

/-!
# Library: The coefficients at one root (Lemma 7.10, Steps 2 and 3)

The noise coefficients and drifts of `G`, `g`, `X`, `𝒴`, and the Itô coefficients of `C°` and of the
centred `𝒞`, computed from the derivatives along a line.

Moved unchanged from `Proofs/M2Locality/Drift.lean` (Lemma 7.10; also used for `M3LocderivClaim`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Locality

open QD.Lib.Approx QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U V d s s' : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ} {Q : Matrix Λ Λ ℂ}
  {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Δ vs : ℂ}

/-- Subtracting a map which is affine along the line changes the first derivative by its slope and not the second. -/
lemma fderiv_sub_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {p q : E} {c0 c1 : F} (hf : ContDiffAt ℝ 2 f p) (hg : ContDiff ℝ 2 g)
    (h : ∀ x : ℝ, g (p + x • q) = c0 + x • c1) :
    fderiv ℝ (f - g) p q = fderiv ℝ f p q - c1 ∧
      fderiv ℝ (fderiv ℝ (f - g)) p q q = fderiv ℝ (fderiv ℝ f) p q q := by
  have hg' := fderiv_of_cubic (Φ := g) (p := p) (q := q) hg.contDiffAt (c0 := c0) (c1 := c1) (c2 := 0) (c3 := 0)
    fun x => by rw [h x, smul_zero, smul_zero, add_zero, add_zero]
  have hev : fderiv ℝ (f - g) =ᶠ[nhds p] fderiv ℝ f - fderiv ℝ g := by
    refine (hf.eventually (by simp)).mono fun z hz => ?_
    exact fderiv_sub (hz.differentiableAt two_ne_zero) (hg.contDiffAt.differentiableAt two_ne_zero)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hev.eq_of_nhds, Pi.sub_apply, _root_.sub_apply, hg'.1]
  · rw [hev.fderiv_eq, fderiv_sub hdf hdg, _root_.sub_apply, _root_.sub_apply, hg'.2, smul_zero, sub_zero]

/-- The coefficients of `v` and `𝒴` in the directions of the root and their drift are localized. -/
lemma coef_of (h : Scales M W δ U u) (hS : WalkOK S) (hs : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1)
    (hP : PairOK W δ U u S s s' G₁ G₂) (hUV : U ≤ V) (r : Root Λ) :
    (∀ ι ∈ M7.directionSet r,
      Coef W δ V u r.site (M7.traceGapNoise S s G₁ G₂ ι) (M7.contNoise S s s' G₁ G₂ ι)) ∧
    Coef W δ V u r.site (M7.traceGapRootDrift S s G₁ G₂ r) (M7.contRootDrift S s s' G₁ G₂ r) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s1 : 1 - s ≤ 1 := by linarith
  refine ⟨fun ι hι => ?_, ?_⟩
  · have h' := ap_pairNoise h hS h1s h1s1 hP r ι (Finset.mem_filter.1 hι).2
    exact ⟨(h'.2.2.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith),
      (h'.2.1.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith)⟩
  · have h' := ap_pairDrift h hS h1s h1s1 (by linarith) (by linarith) hP r
    exact ⟨(h'.2.2.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith),
      (h'.2.1.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith)⟩

/-- The noise of `C°` in a direction of the root. -/
lemma ap_centredNoise {T 𝒴 : Matrix Λ Λ ℂ} {r : Root Λ} (hT : T = transformT Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂).1)
    (h𝒴 : 𝒴 = Matrix.of (M7.contPoint S s s' G₁ G₂).2)
    (F : Fac W δ V d u S Q T 𝒴 (kappa (1 - s') Δ vs) (alphaTau (1 - s') Δ vs) (1 - s')) (ι : CubeDirection Λ M)
    (C : Coef W δ V u r.site (M7.traceGapNoise S s G₁ G₂ ι) (M7.contNoise S s s' G₁ G₂ ι)) :
    Ap W δ opn (Supp id r.site (19 * V)) (100 * u) (M7.centredCircNoise S Q Δ vs s s' G₁ G₂ ι) := by
  have e := (fderiv_centredCircMap S Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂)
    (M7.contPointNoise S s s' G₁ G₂ ι)).1
  have h := F.ap_circ1 C
  subst hT h𝒴
  unfold M7.centredCircNoise M7.itoNoise
  rw [e]
  exact h

/-- The drift of `C°` at the root. -/
lemma ap_centredDrift {T 𝒴 : Matrix Λ Λ ℂ} {r : Root Λ} (hT : T = transformT Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂).1)
    (h𝒴 : 𝒴 = Matrix.of (M7.contPoint S s s' G₁ G₂).2)
    (F : Fac W δ V d u S Q T 𝒴 (kappa (1 - s') Δ vs) (alphaTau (1 - s') Δ vs) (1 - s'))
    (hN : ∀ ι ∈ M7.directionSet r,
      Coef W δ V u r.site (M7.traceGapNoise S s G₁ G₂ ι) (M7.contNoise S s s' G₁ G₂ ι))
    (hD : Coef W δ V u r.site (M7.traceGapRootDrift S s G₁ G₂ r) (M7.contRootDrift S s s' G₁ G₂ r))
    (hcard : ((M7.directionSet r : Finset (CubeDirection Λ M)).card : ℝ) ≤ W ^ (3 * u)) :
    Ap W δ opn (Supp id r.site (19 * V)) (180 * u) (M7.centredCircRootDrift S Q Δ vs s s' G₁ G₂ r) := by
  have hu := F.hu
  have h1 := F.ap_circ1 hD
  have h2 := Ap.sum (M := 170 * u) (m := 3 * u) (fun ι hι => F.ap_circ2 (hN ι hι)) F.hW F.hδ Supp.zero
    (fun _ _ => Supp.add) hcard (by omega)
  have h3 := h1.add h2 (M := 180 * u) F.hW F.hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have e1 := (fderiv_centredCircMap S Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂)
    (M7.contPointRootDrift S s s' G₁ G₂ r)).1
  have e2 := fun ι : CubeDirection Λ M => (fderiv_centredCircMap S Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂)
    (M7.contPointNoise S s s' G₁ G₂ ι)).2
  subst hT h𝒴
  unfold M7.centredCircRootDrift M7.itoRootDrift
  rw [e1, Finset.sum_congr rfl fun ι _ => e2 ι, ← Finset.smul_sum, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    one_smul]
  refine Eq.subst (motive := fun Z => Ap W δ opn (Supp id r.site (19 * V)) (180 * u) Z) ?_ h3
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Pi.add_apply, Finset.sum_apply, Matrix.of_symm_apply]
  rfl

/-- The centred comparison matrix as a map of `(v, 𝒴)`. -/
noncomputable def centredComp (S : Matrix Λ Λ ℝ) (Q : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) :
    (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ) :=
  M7.comparisonMap S Q τ Δ vs -
    fun p => Matrix.of.symm (alphaTau τ Δ vs • Matrix.diagonal ((transformT Q τ Δ vs p.1)ᵀ *ᵥ fun _ => 1))

lemma contDiff_diagPart (Q : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) :
    ContDiff ℝ 2 (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) =>
      Matrix.of.symm (alphaTau τ Δ vs • Matrix.diagonal ((transformT Q τ Δ vs p.1)ᵀ *ᵥ fun _ => 1))) := by
  have hT := contDiff_transformT (Λ := Λ) Q τ Δ vs (m := 2)
  exact ofSymmL.contDiff.comp
    ((diagL.contDiff.comp (colSumL.contDiff.comp hT)).const_smul (alphaTau τ Δ vs))

/-- The first and second derivatives of the centred comparison matrix. -/
lemma fderiv_centredComp (S : Matrix Λ Λ ℝ) (Q : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) {p : (Λ → ℂ) × (Λ → Λ → ℂ)}
    (hM : IsUnit (facM S τ p)) (q : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    ContDiffAt ℝ 2 (centredComp S Q τ Δ vs) p ∧
    fderiv ℝ (centredComp S Q τ Δ vs) p q =
      Matrix.of.symm (comp1 (transformT Q τ Δ vs p.1) (facF S τ p) (tq (kappa τ Δ vs) Q q.1) (facF1 S τ p q) -
        alphaTau τ Δ vs • Matrix.diagonal ((tq (kappa τ Δ vs) Q q.1)ᵀ *ᵥ fun _ => 1)) ∧
    fderiv ℝ (fderiv ℝ (centredComp S Q τ Δ vs)) p q q =
      Matrix.of.symm (comp2 (transformT Q τ Δ vs p.1) (facF S τ p) (tq (kappa τ Δ vs) Q q.1) (facF1 S τ p q)
        (facF2 S τ p q)) := by
  have hcs : ContDiffAt ℝ 2 (M7.comparisonMap S Q τ Δ vs) p := contDiffAt_comparisonMap S Q τ Δ vs hM
  have hg := contDiff_diagPart (Λ := Λ) Q τ Δ vs
  have hline : ∀ x : ℝ,
      Matrix.of.symm (alphaTau τ Δ vs • Matrix.diagonal ((transformT Q τ Δ vs (p + x • q).1)ᵀ *ᵥ fun _ => 1)) =
      Matrix.of.symm (alphaTau τ Δ vs • Matrix.diagonal ((transformT Q τ Δ vs p.1)ᵀ *ᵥ fun _ => 1)) +
        x • Matrix.of.symm (alphaTau τ Δ vs • Matrix.diagonal ((tq (kappa τ Δ vs) Q q.1)ᵀ *ᵥ fun _ => 1)) := by
    intro x
    have h1 : transformT Q τ Δ vs (p + x • q).1 = transformT Q τ Δ vs p.1 + x • tq (kappa τ Δ vs) Q q.1 :=
      transformT_line Q τ Δ vs p.1 q.1 x
    have h2 : ∀ A B : Matrix Λ Λ ℂ, Matrix.diagonal ((A + x • B)ᵀ *ᵥ fun _ => (1 : ℂ)) =
        Matrix.diagonal (Aᵀ *ᵥ fun _ => 1) + x • Matrix.diagonal (Bᵀ *ᵥ fun _ => 1) := by
      intro A B
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.diagonal_smul,
        Matrix.diagonal_add]
      rfl
    rw [h1, h2, smul_add, smul_comm (alphaTau τ Δ vs) x]
    rfl
  have hsub := fderiv_sub_affine (q := q) hcs hg hline
  have hcomp := fderiv_comparisonMap S Q τ Δ vs (p := p) q hM
  refine ⟨hcs.sub hg.contDiffAt, ?_, ?_⟩
  · unfold centredComp
    rw [hsub.1, hcomp.1]
    rfl
  · unfold centredComp
    rw [hsub.2, hcomp.2]
    rfl

/-- The noise and the drift of the centred `𝒞`. -/
lemma ap_comparison {T 𝒴 : Matrix Λ Λ ℂ} {r : Root Λ}
    (hT : T = transformT Q (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂).1)
    (h𝒴 : 𝒴 = Matrix.of (M7.contPoint S s s' G₁ G₂).2)
    (F : Fac W δ V d u S Q T 𝒴 (kappa (1 - s') Δ vs) (alphaTau (1 - s') Δ vs) (1 - s'))
    (R : Trans W δ V u S 𝒴 (1 + ((1 - s' : ℝ) : ℂ) • (𝒴 * (1 - cplx S)))⁻¹ (1 - s'))
    (hM : IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (𝒴 * (1 - cplx S))))
    (hN : ∀ ι ∈ M7.directionSet r,
      Coef W δ V u r.site (M7.traceGapNoise S s G₁ G₂ ι) (M7.contNoise S s s' G₁ G₂ ι))
    (hD : Coef W δ V u r.site (M7.traceGapRootDrift S s G₁ G₂ r) (M7.contRootDrift S s s' G₁ G₂ r))
    (hcard : ((M7.directionSet r : Finset (CubeDirection Λ M)).card : ℝ) ≤ W ^ (3 * u)) :
    ContDiffAt ℝ 2 (centredComp S Q (1 - s') Δ vs) (M7.contPoint S s s' G₁ G₂) ∧
    (∀ ι ∈ M7.directionSet r, Ap W δ opn (Supp id r.site (21 * V)) (140 * u)
      (Matrix.of (M7.itoNoise (centredComp S Q (1 - s') Δ vs) (M7.contPoint S s s' G₁ G₂)
        (M7.contPointNoise S s s' G₁ G₂ ι)))) ∧
    Ap W δ opn (Supp id r.site (21 * V)) (260 * u)
      (Matrix.of (M7.itoRootDrift (centredComp S Q (1 - s') Δ vs) (M7.contPoint S s s' G₁ G₂)
        (M7.contPointRootDrift S s s' G₁ G₂ r) (M7.directionSet r) (M7.contPointNoise S s s' G₁ G₂))) := by
  have hu := F.hu
  have hW := F.hW
  have hδ := F.hδ
  have h1 := F.ap_comp1 R hD
  have h2 := Ap.sum (M := 255 * u) (m := 3 * u) (fun ι hι => F.ap_comp2 R (hN ι hι)) hW hδ Supp.zero
    (fun _ _ => Supp.add) hcard (by omega)
  have hhalf : ‖(((1 / 2 : ℝ)) : ℂ)‖ ≤ W ^ 0 := norm_coe_le_pow hW (by norm_num) (by norm_num)
  have h3 := ap_csmul (M := 255 * u) h2 hW hδ opn_smul hhalf (fun _ => Supp.smul _) (by omega)
  have h4 := h1.add h3 (M := 260 * u) hW hδ (fun _ _ => Supp.add) (by omega) (by omega)
  have h5 := fun ι (hι : ι ∈ M7.directionSet r) => F.ap_comp1 R (hN ι hι)
  have hMp : IsUnit (facM S (1 - s') (M7.contPoint S s s' G₁ G₂)) := by
    rw [h𝒴] at hM
    exact hM
  have e := fun q => (fderiv_centredComp S Q (1 - s') Δ vs hMp q).2
  subst hT h𝒴
  refine ⟨(fderiv_centredComp S Q (1 - s') Δ vs hMp 0).1, fun ι hι => ?_, ?_⟩
  · unfold M7.itoNoise
    rw [(e _).1]
    exact h5 ι hι
  · unfold M7.itoRootDrift
    rw [(e _).1, Finset.sum_congr rfl fun ι _ => (e _).2]
    refine Eq.subst (motive := fun Z => Ap W δ opn (Supp id r.site (21 * V)) (260 * u) Z) ?_ h4
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Complex.coe_smul]
    rfl

end QD.Lib.Locality
