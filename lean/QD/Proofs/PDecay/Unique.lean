module

public import QD.Proofs.PDecay.Symbol
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Proposition 16.2: uniqueness of the decaying solution

The paper obtains a unique tempered solution from the multiplier. For the classical decaying solutions of
`QD.IsDecayingSolution` we use the maximum principle for `|w|²`.
-/

@[expose] public section

open scoped ContDiff Matrix Topology
open Filter

namespace QD.PDecay

lemma secondDeriv_nonpos {φ φ' : ℝ → ℝ} {c : ℝ} (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' c 0)
    (hmax : IsLocalMax φ 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hd : deriv φ = φ' := funext fun t => (h1 t).deriv
  have h0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin φ 0 :=
    isLocalMin_of_deriv_deriv_pos (by rwa [hd, h2.deriv]) h0 (h1 0).continuousAt
  have hconst : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmax, hmin] with t ht ht' using le_antisymm ht ht'
  have : deriv (deriv φ) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  rw [hd, h2.deriv] at this
  exact hc.ne' this

variable {w : E3 → ℂ}

lemma hasDerivAt_line (x0 v : E3) (t : ℝ) : HasDerivAt (fun s : ℝ => x0 + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x0

lemma hasDerivAt_along (hw : ContDiff ℝ 2 w) (x0 v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => w (x0 + s • v)) (fderiv ℝ w (x0 + t • v) v) t :=
  ((hw.differentiable two_ne_zero) (x0 + t • v)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x0 v t)

lemma hasDerivAt_fderiv_along (hw : ContDiff ℝ 2 w) (x0 v : E3) :
    HasDerivAt (fun s : ℝ => fderiv ℝ w (x0 + s • v) v) (fderiv ℝ (fderiv ℝ w) x0 v v) 0 := by
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x0) x0 :=
    (((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x0).hasFDerivAt
  have h : HasDerivAt (fun s : ℝ => fderiv ℝ w (x0 + s • v)) (fderiv ℝ (fderiv ℝ w) x0 v) 0 :=
    hd.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x0 v 0) (by simp)
  simpa only [map_zero, add_zero] using h.clm_apply (hasDerivAt_const (0 : ℝ) v)

lemma second_le_of_isLocalMax {ψ ψ' : ℝ → ℂ} {c : ℂ} (h1 : ∀ t, HasDerivAt ψ (ψ' t) t)
    (h2 : HasDerivAt ψ' c 0) (hmax : ∀ t, ‖ψ t‖ ^ 2 ≤ ‖ψ 0‖ ^ 2) : inner ℝ (ψ 0) c ≤ 0 := by
  have h3 : ∀ t, HasDerivAt (fun s => ‖ψ s‖ ^ 2) (2 * inner ℝ (ψ t) (ψ' t)) t := fun t => (h1 t).norm_sq
  have h4 : HasDerivAt (fun s => 2 * inner ℝ (ψ s) (ψ' s)) (2 * (inner ℝ (ψ 0) c + inner ℝ (ψ' 0) (ψ' 0))) 0 :=
    ((h1 0).inner ℝ h2).const_mul 2
  have h5 := secondDeriv_nonpos h3 h4 (Eventually.of_forall hmax)
  have h6 : 0 ≤ inner ℝ (ψ' 0) (ψ' 0) := real_inner_self_nonneg
  linarith only [h5, h6]

/-- At a maximum of `‖w‖²` the second derivative of `w` in any direction has a nonpositive component along `w`. -/
lemma inner_secondDeriv_nonpos (hw : ContDiff ℝ 2 w) {x0 : E3} (hmax : ∀ x, ‖w x‖ ^ 2 ≤ ‖w x0‖ ^ 2)
    (v : E3) : inner ℝ (w x0) (fderiv ℝ (fderiv ℝ w) x0 v v) ≤ 0 := by
  have h0 : w (x0 + (0 : ℝ) • v) = w x0 := by rw [zero_smul, add_zero]
  have h := second_le_of_isLocalMax (hasDerivAt_along hw x0 v) (hasDerivAt_fderiv_along hw x0 v)
    (fun t => by
      rw [h0]
      exact hmax _)
  rwa [h0] at h

lemma secondPartial_eq (hw : ContDiff ℝ 2 w) (i j : Fin 3) (x : E3) :
    secondPartial w i j x = fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
  rw [secondPartial, fderiv_clm_apply h (differentiableAt_const _)]
  simp

lemma secondPartial_sub {u v : E3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin 3) (x : E3) :
    secondPartial (u - v) i j x = secondPartial u i j x - secondPartial v i j x := by
  have h1 : fderiv ℝ (u - v) = fderiv ℝ u - fderiv ℝ v := by
    funext y
    exact fderiv_sub (hu.differentiable two_ne_zero y) (hv.differentiable two_ne_zero y)
  have h2 : ContDiff ℝ 2 (u - v) := hu.sub hv
  rw [secondPartial_eq h2, secondPartial_eq hu, secondPartial_eq hv, h1,
    fderiv_sub (((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)
      (((hv.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)]
  rfl

/-- The maximum principle: the homogeneous equation has no nonzero decaying solution. -/
lemma eq_zero_of_homogeneous {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} {ζ : ℂ} (ha : a.PosDef) (hρ : 0 < ρ)
    (hζ : 0 < ζ.re) (hw : ContDiff ℝ 2 w)
    (heq : ∀ x, ∑ i : Fin 3, ∑ j : Fin 3, ((a i j : ℝ) : ℂ) * secondPartial w i j x = ζ * ρ * w x)
    (hlim : Tendsto w (cocompact _) (𝓝 0)) : ∀ x, w x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x1, hx1⟩ := hne
  have hsq : Tendsto (fun x => ‖w x‖ ^ 2) (cocompact _) (𝓝 0) := by simpa using hlim.norm.pow 2
  obtain ⟨x0, hx0⟩ := (hw.continuous.norm.pow 2).exists_forall_ge' x1
    (hsq.eventually_le_const (pow_pos (norm_pos_iff.mpr hx1) 2))
  obtain ⟨m, c, hc⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha.posSemidef
  set H := fderiv ℝ (fderiv ℝ w) x0 with hH
  set e : Fin 3 → E3 := fun i => EuclideanSpace.single i 1 with he
  have haij : ∀ i j, a i j = ∑ k, c k i * c k j := fun i j => by
    rw [hc, Matrix.sum_apply]
    simp [Matrix.vecMulVec_apply]
  have hcomb : ∀ k, H (∑ i, c k i • e i) (∑ i, c k i • e i) =
      ∑ i, ∑ j, (c k i * c k j) • H (e i) (e j) := fun k => by
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (c k j)]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ((a i j : ℝ) : ℂ) * secondPartial w i j x0 =
      ∑ k, H (∑ i, c k i • e i) (∑ i, c k i • e i) := by
    have h1 : ∀ i j, ((a i j : ℝ) : ℂ) * secondPartial w i j x0 = ∑ k, (c k i * c k j) • H (e i) (e j) :=
      fun i j => by rw [secondPartial_eq hw, ← Complex.real_smul, haij, Finset.sum_smul]
    simp only [h1, hcomb]
    refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_))
    exact Finset.sum_comm
  have hnonpos : inner ℝ (w x0) (∑ k, H (∑ i, c k i • e i) (∑ i, c k i • e i)) ≤ 0 := by
    rw [inner_sum]
    exact Finset.sum_nonpos fun k _ => inner_secondDeriv_nonpos hw hx0 _
  rw [← hsum, heq] at hnonpos
  have hval : inner ℝ (w x0) (ζ * ρ * w x0) = ζ.re * ρ * ‖w x0‖ ^ 2 := by
    rw [Complex.inner, mul_assoc, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.re_mul_ofReal,
      Complex.normSq_eq_norm_sq]
    ring
  rw [hval] at hnonpos
  have h1 : 0 < ‖w x0‖ ^ 2 := (pow_pos (norm_pos_iff.mpr hx1) 2).trans_le (hx0 x1)
  exact absurd hnonpos (not_le.mpr (mul_pos (mul_pos hζ hρ) h1))

lemma tendsto_sub_decay {u v : E3 → ℂ} (hu : Tendsto u (cocompact _) (𝓝 0)) (hv : Tendsto v (cocompact _) (𝓝 0)) :
    Tendsto (u - v) (cocompact _) (𝓝 0) := by
  have h := hu.sub hv
  rw [sub_zero] at h
  exact h

/-- Two decaying solutions of the same equation coincide. -/
lemma decaying_unique {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} {ζ : ℂ} (ha : a.PosDef) (hρ : 0 < ρ)
    (hζ : 0 < ζ.re) {f u v : E3 → ℂ} (hu : IsDecayingSolution a ρ ζ f u) (hv : IsDecayingSolution a ρ ζ f v) :
    u = v := by
  have h := eq_zero_of_homogeneous (w := u - v) ha hρ hζ (hu.1.sub hv.1) (fun x => ?_)
    (tendsto_sub_decay hu.2.2 hv.2.2)
  · funext x
    exact sub_eq_zero.mp (h x)
  · simp only [secondPartial_sub hu.1 hv.1, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply]
    linear_combination hv.2.1 x - hu.2.1 x

end QD.PDecay
