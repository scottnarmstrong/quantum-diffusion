module

public import QD.Defs.M7.ContinuationIto
public import QD.Defs.M3.Increments
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: continuity in time of the coefficients of `v` and `𝒴`

The coefficients are polynomials in the resolvents and in the inverses defining them, so they are continuous on the stopped
interval, where these inverses exist. (Moved from the proof of Proposition 7.1.)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.CoeffContinuity

variable {X : Type*} [TopologicalSpace X] {u : Set X}

section Entries

variable {m n : Type*}

lemma continuousOn_entry {f : X → Matrix m n ℂ} (hf : ContinuousOn f u) (i : m) (j : n) :
    ContinuousOn (fun x => f x i j) u :=
  (Continuous.matrix_elem continuous_id i j).comp_continuousOn hf

lemma continuousOn_of_entries {f : X → Matrix m n ℂ} (h : ∀ i j, ContinuousOn (fun x => f x i j) u) :
    ContinuousOn f u :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j

end Entries

lemma continuousOn_matInv {n : Type*} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (hf : ContinuousOn f u)
    (h : ∀ x ∈ u, IsUnit (f x)) : ContinuousOn (fun x => (f x)⁻¹) u := by
  intro x hx
  have e : (fun x => (f x)⁻¹) = fun x => Ring.inverse (f x) :=
    funext fun x => Matrix.nonsing_inv_eq_ringInverse (f x)
  rw [e]
  obtain ⟨a, ha⟩ := h x hx
  have h1 : ContinuousAt Ring.inverse (f x) := by
    rw [← ha]
    exact NormedRing.inverse_continuousAt a
  exact h1.comp_continuousWithinAt (hf x hx)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma continuousOn_mulVec {f : X → Matrix Λ Λ ℂ} {v : X → Λ → ℂ} (hf : ContinuousOn f u) (hv : ContinuousOn v u) :
    ContinuousOn (fun x => f x *ᵥ v x) u :=
  continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_entry hf i j).mul ((continuous_apply j).comp_continuousOn hv)

lemma continuousOn_orbDiag {v : X → Λ → ℂ} (hv : ContinuousOn v u) :
    ContinuousOn (fun x => (orbDiag (v x) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) u := by
  refine continuousOn_of_entries fun i j => ?_
  simp only [orbDiag, Matrix.diagonal_apply]
  split_ifs
  · exact (continuous_apply i.1).comp_continuousOn hv
  · exact continuousOn_const

lemma continuousOn_conjTranspose {f : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hf : ContinuousOn f u) :
    ContinuousOn (fun x => (f x)ᴴ) u :=
  continuousOn_of_entries fun i j => (continuousOn_entry hf j i).star

lemma continuousOn_twoRes {f g : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hf : ContinuousOn f u) (hg : ContinuousOn g u) :
    ContinuousOn (fun x => twoRes (f x) (g x)) u :=
  continuousOn_of_entries fun i j => continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ =>
    continuousOn_finsetSum _ fun b _ => (continuousOn_entry hf (i, a) (j, b)).mul (continuousOn_entry hg (j, b) (i, a))

lemma continuousOn_siteTraces {f : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hf : ContinuousOn f u) :
    ContinuousOn (fun x => siteTraces (f x)) u :=
  continuousOn_pi.2 fun i => continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ => continuousOn_entry hf (i, a) (i, a)

lemma continuousOn_traceGap {f g : X → Λ → ℂ} (hf : ContinuousOn f u) (hg : ContinuousOn g u) :
    ContinuousOn (fun x => traceGap (f x) (g x)) u :=
  continuousOn_pi.2 fun i =>
    (((continuous_apply i).comp_continuousOn hf).sub ((continuous_apply i).comp_continuousOn hg)).div_const _

/-! ### The resolvent -/

lemma continuousOn_shiftedResolvent {H : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : X → Λ → ℂ} {s : X → ℝ}
    (S : Matrix Λ Λ ℝ) (z : ℂ) (hH : ContinuousOn H u) (hg : ContinuousOn g u) (hs : ContinuousOn s u)
    (h : ∀ x ∈ u, IsUnit (shiftedArg (H x) S (s x) z (g x))) :
    ContinuousOn (fun x => shiftedResolvent (H x) S (s x) z (g x)) u := by
  refine continuousOn_matInv ?_ h
  have h1 : ContinuousOn (fun x => (((1 - s x : ℝ)) : ℂ)) u :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)
  exact (hH.sub continuousOn_const).sub
    (h1.smul (continuousOn_orbDiag (continuousOn_mulVec continuousOn_const hg)))

/-! ### The coefficients of the trace fields and of `X` -/

variable {S : Matrix Λ Λ ℝ} {s : X → ℝ} {G G₁ G₂ : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma continuousOn_tau (hs : ContinuousOn s u) : ContinuousOn (fun x => (((1 - s x : ℝ)) : ℂ)) u :=
  Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)

lemma continuousOn_traceSolve (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S))) :
    ContinuousOn (fun x => traceSolve S (s x) (G x)) u :=
  continuousOn_matInv (continuousOn_const.sub
    ((continuousOn_tau hs).smul ((continuousOn_twoRes hG hG).mul continuousOn_const))) h

lemma continuousOn_traceCoeff (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S)))
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ContinuousOn (fun x => traceCoeff S (s x) (G x) V) u :=
  (continuousOn_mulVec (continuousOn_traceSolve hs hG h)
    (continuousOn_siteTraces ((hG.mul continuousOn_const).mul hG))).neg

lemma continuousOn_modDirection (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S)))
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ContinuousOn (fun x => modDirection S (s x) (G x) V) u :=
  continuousOn_const.sub ((continuousOn_tau hs).smul
    (continuousOn_orbDiag (continuousOn_mulVec continuousOn_const (continuousOn_traceCoeff hs hG h V))))

lemma continuousOn_resolventNoise (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S))) (ι : CubeDirection Λ M) :
    ContinuousOn (fun x => resolventNoise S (s x) (G x) ι) u :=
  ((hG.mul (continuousOn_modDirection hs hG h _)).mul hG).neg

lemma continuousOn_upsilonZero (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S))) (b : Root Λ) :
    ContinuousOn (fun x => upsilonZero (M := M) S (s x) (G x) b) u :=
  continuousOn_finsetSum _ fun _ _ =>
    (((continuousOn_modDirection hs hG h _).mul hG).mul (continuousOn_modDirection hs hG h _)).sub
      ((continuousOn_const.mul hG).mul continuousOn_const)

lemma continuousOn_rootTraceDrift (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S))) (b : Root Λ) :
    ContinuousOn (fun x => rootTraceDrift S (s x) (G x) b) u :=
  continuousOn_mulVec (continuousOn_traceSolve hs hG h)
    (continuousOn_siteTraces ((hG.mul (continuousOn_upsilonZero hs hG h b)).mul hG))

lemma continuousOn_rootDrift (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (h : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G x) (G x) * cplx S))) (b : Root Λ) :
    ContinuousOn (fun x => rootDrift (M := M) S (s x) (G x) b) u :=
  (hG.mul ((continuousOn_upsilonZero hs hG h b).add ((continuousOn_tau hs).smul
    (continuousOn_orbDiag (continuousOn_mulVec continuousOn_const (continuousOn_rootTraceDrift hs hG h b)))))).mul hG

variable (hs : ContinuousOn s u) (hG₁ : ContinuousOn G₁ u) (hG₂ : ContinuousOn G₂ u)
  (h₁ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G₁ x) (G₁ x) * cplx S)))
  (h₂ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G₂ x) (G₂ x) * cplx S)))

include hs hG₁ hG₂ h₁ h₂

lemma continuousOn_pairNoise (ι : CubeDirection Λ M) :
    ContinuousOn (fun x => pairNoise S (s x) (G₁ x) (G₂ x) ι) u :=
  (continuousOn_twoRes (continuousOn_resolventNoise hs hG₁ h₁ ι) hG₂).add
    (continuousOn_twoRes hG₁ (continuousOn_resolventNoise hs hG₂ h₂ ι))

lemma continuousOn_pairRootDrift (b : Root Λ) :
    ContinuousOn (fun x => pairRootDrift (M := M) S (s x) (G₁ x) (G₂ x) b) u := by
  refine ((continuousOn_twoRes (continuousOn_rootDrift hs hG₁ h₁ b) hG₂).add
    (continuousOn_twoRes hG₁ (continuousOn_rootDrift hs hG₂ h₂ b))).add (continuousOn_finsetSum _ fun ι _ => ?_)
  exact (continuousOn_twoRes ((hG₁.mul (continuousOn_modDirection hs hG₁ h₁ _)).mul hG₁)
    ((hG₂.mul (continuousOn_modDirection hs hG₂ h₂ _)).mul hG₂)).sub
    (continuousOn_twoRes ((hG₁.mul continuousOn_const).mul hG₁) ((hG₂.mul continuousOn_const).mul hG₂))

omit h₁ h₂ in
lemma continuousOn_contFactor {s' : ℝ}
    (hl : ∀ x ∈ u, IsUnit (1 - ((s' - s x : ℝ) : ℂ) • (twoRes (G₁ x) (G₂ x) * cplx S)))
    (hr : ∀ x ∈ u, IsUnit (1 - ((s' - s x : ℝ) : ℂ) • (cplx S * twoRes (G₁ x) (G₂ x)))) :
    ContinuousOn (fun x => contFactorLeft S (s' - s x) (twoRes (G₁ x) (G₂ x))) u ∧
      ContinuousOn (fun x => contFactorRight S (s' - s x) (twoRes (G₁ x) (G₂ x))) u := by
  have h1 : ContinuousOn (fun x => (((s' - s x : ℝ)) : ℂ)) u :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)
  exact ⟨continuousOn_matInv (continuousOn_const.sub
      (h1.smul ((continuousOn_twoRes hG₁ hG₂).mul continuousOn_const))) hl,
    continuousOn_matInv (continuousOn_const.sub
      (h1.smul (continuousOn_const.mul (continuousOn_twoRes hG₁ hG₂)))) hr⟩

variable {s' : ℝ} (hl : ∀ x ∈ u, IsUnit (1 - ((s' - s x : ℝ) : ℂ) • (twoRes (G₁ x) (G₂ x) * cplx S)))
  (hr : ∀ x ∈ u, IsUnit (1 - ((s' - s x : ℝ) : ℂ) • (cplx S * twoRes (G₁ x) (G₂ x))))

include hl hr

lemma continuousOn_contNoise (ι : CubeDirection Λ M) :
    ContinuousOn (fun x => M7.contNoise S (s x) s' (G₁ x) (G₂ x) ι) u :=
  ((continuousOn_contFactor hs hG₁ hG₂ hl hr).1.mul (continuousOn_pairNoise hs hG₁ hG₂ h₁ h₂ ι)).mul
    (continuousOn_contFactor hs hG₁ hG₂ hl hr).2

lemma continuousOn_contRootDrift (b : Root Λ) :
    ContinuousOn (fun x => M7.contRootDrift (M := M) S (s x) s' (G₁ x) (G₂ x) b) u := by
  have h1 : ContinuousOn (fun x => (((s' - s x : ℝ)) : ℂ)) u :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)
  have hf := continuousOn_contFactor hs hG₁ hG₂ hl hr
  refine (hf.1.mul ((continuousOn_pairRootDrift hs hG₁ hG₂ h₁ h₂ b).add
    (h1.smul (continuousOn_finsetSum _ fun ι _ => ?_)))).mul hf.2
  exact (((continuousOn_pairNoise hs hG₁ hG₂ h₁ h₂ ι).mul continuousOn_const).mul hf.1).mul
    (continuousOn_pairNoise hs hG₁ hG₂ h₁ h₂ ι)

omit h₁ h₂ in
lemma continuousOn_contPoint : ContinuousOn (fun x => M7.contPoint (M := M) S (s x) s' (G₁ x) (G₂ x)) u := by
  have hf := continuousOn_contFactor hs hG₁ hG₂ hl hr
  exact (continuousOn_traceGap (continuousOn_siteTraces hG₁) (continuousOn_siteTraces hG₂)).prodMk
    (hf.1.mul (continuousOn_twoRes hG₁ hG₂))

lemma continuousOn_contPointNoise (ι : CubeDirection Λ M) :
    ContinuousOn (fun x => M7.contPointNoise S (s x) s' (G₁ x) (G₂ x) ι) u :=
  (continuousOn_traceGap (continuousOn_traceCoeff hs hG₁ h₁ _) (continuousOn_traceCoeff hs hG₂ h₂ _)).prodMk
    (continuousOn_contNoise hs hG₁ hG₂ h₁ h₂ hl hr ι)

lemma continuousOn_contPointRootDrift (b : Root Λ) :
    ContinuousOn (fun x => M7.contPointRootDrift (M := M) S (s x) s' (G₁ x) (G₂ x) b) u :=
  (continuousOn_traceGap (continuousOn_rootTraceDrift hs hG₁ h₁ b) (continuousOn_rootTraceDrift hs hG₂ h₂ b)).prodMk
    (continuousOn_contRootDrift hs hG₁ hG₂ h₁ h₂ hl hr b)

omit hs hG₁ hG₂ h₁ h₂ hl hr in
/-- The drift of a smooth function of the state is continuous. -/
lemma continuousOn_itoRootDrift {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E → F} {p d : X → E} {q : κ → X → E} (A : Finset κ) (hΦ : ∀ x ∈ u, ContDiffAt ℝ 2 Φ (p x))
    (hp : ContinuousOn p u) (hd : ContinuousOn d u) (hq : ∀ i, ContinuousOn (q i) u) :
    ContinuousOn (fun x => M7.itoRootDrift Φ (p x) (d x) A (fun i => q i x)) u := by
  have h1 : ContinuousOn (fun x => fderiv ℝ Φ (p x)) u := fun x hx =>
    ((hΦ x hx).continuousAt_fderiv two_ne_zero).comp_continuousWithinAt (hp x hx)
  have h2 : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ Φ) (p x)) u := fun x hx => by
    have h3 : ContDiffAt ℝ 1 (fderiv ℝ Φ) (p x) := (hΦ x hx).fderiv_right (by norm_num)
    exact (h3.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hp x hx)
  exact (h1.clm_apply hd).add <|
    (continuousOn_finsetSum _ fun i _ => (h2.clm_apply (hq i)).clm_apply (hq i)).const_smul _

end QD.Lib.CoeffContinuity
