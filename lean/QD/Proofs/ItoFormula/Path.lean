module

public import QD.Proofs.ItoFormula.Bracket
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Pathwise identities for brackets and coordinates

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.JointIto.ae_brk_eq`: almost surely the products `bᵃ bᵃ'` are locally integrable in time and the polarized
  bracket is `brk b a a' u = ∫₀ᵘ ∑ᵢ bᵃᵢ bᵃ'ᵢ` (no time-measurable integrand is needed: `bᵃbᵃ'` is a combination of squares).
* Coordinates in a basis: `‖v‖² ≤ C ∑ⱼ cⱼ(v)²`, and expansions of linear and bilinear forms.
* Derivatives of two functions agreeing on an open set agree there, to second order.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace QD.ItoFormula

section Bracket

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {A : Type*} [Fintype A] [DecidableEq A] {b : A → κ → ℝ≥0 → Ω → ℝ}
  {M : A → ℝ≥0 → Ω → ℝ}

lemma JointIto.ae_brk_eq (hJ : JointIto P ℱ W b M) :
    ∀ᵐ ω ∂P, (∀ a a' i (T : ℝ≥0), IntervalIntegrable (fun s : ℝ => b a i s.toNNReal ω * b a' i s.toNNReal ω)
      volume 0 T) ∧ ∀ a a' (u : ℝ≥0), brk b a a' u ω = QD.timeIntegral (fun s => ∑ i, b a i s ω * b a' i s ω) 0 u := by
  have h : ∀ᵐ ω ∂P, ∀ a a' : A, ∀ i (T : ℝ≥0),
      IntervalIntegrable (fun s : ℝ => (∑ x, cvec a a' x * b x i s.toNNReal ω) ^ 2) volume 0 T :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun a' => (hJ (cvec a a')).2.1
  filter_upwards [h] with ω hω
  have hsq : ∀ a a' i (T : ℝ≥0), IntervalIntegrable (fun s : ℝ => (b a i s.toNNReal ω + b a' i s.toNNReal ω) ^ 2)
      volume 0 T := fun a a' i T => by simpa only [sum_cvec_mul] using hω a a' i T
  have hprod : ∀ a a' i (T : ℝ≥0), IntervalIntegrable (fun s : ℝ => b a i s.toNNReal ω * b a' i s.toNNReal ω)
      volume 0 T := by
    intro a a' i T
    have := (((hsq a a' i T).const_mul (1 / 2)).sub ((hsq a a i T).const_mul (1 / 8))).sub
      ((hsq a' a' i T).const_mul (1 / 8))
    convert this using 1
    funext s
    ring
  refine ⟨hprod, fun a a' u => ?_⟩
  have hs (c d : A) : IntervalIntegrable (fun s : ℝ => ∑ i, (b c i s.toNNReal ω + b d i s.toNNReal ω) ^ 2)
      volume ((0 : ℝ≥0) : ℝ) u := by
    have := IntervalIntegrable.sum (μ := volume) (a := ((0 : ℝ≥0) : ℝ)) (b := (u : ℝ)) Finset.univ
      (f := fun i (s : ℝ) => (b c i s.toNNReal ω + b d i s.toNNReal ω) ^ 2) fun i _ => by simpa using hsq c d i u
    rw [Finset.sum_fn] at this
    simpa using this
  simp only [brk, qv, QD.timeIntegral, sum_cvec_mul]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub ((hs a a').div_const 2) ((hs a a).div_const 8),
    ← intervalIntegral.integral_sub (((hs a a').div_const 2).sub ((hs a a).div_const 8)) ((hs a' a').div_const 8)]
  congr 1
  funext s
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Bracket

section Coord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

lemma norm_sq_le_coord (bE : Module.Basis ι ℝ E) (v : E) :
    ‖v‖ ^ 2 ≤ (∑ j, ‖bE j‖ ^ 2) * ∑ j, (bE.coord j v) ^ 2 := by
  have h1 : ‖v‖ ≤ ∑ j, |bE.coord j v| * ‖bE j‖ := by
    conv_lhs => rw [← bE.sum_repr v]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, Module.Basis.coord_apply]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |bE.coord j v|) (fun j => ‖bE j‖)
  simp only [sq_abs] at h2
  calc ‖v‖ ^ 2 ≤ (∑ j, |bE.coord j v| * ‖bE j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, (bE.coord j v) ^ 2) * ∑ j, ‖bE j‖ ^ 2 := h2
    _ = _ := mul_comm _ _

lemma clm_expand (bE : Module.Basis ι ℝ E) (L : E →L[ℝ] ℝ) (v : E) : L v = ∑ j, L (bE j) * bE.coord j v := by
  conv_lhs => rw [← bE.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma bilin_expand (bE : Module.Basis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    B v w = ∑ j, ∑ j', B (bE j) (bE j') * (bE.coord j v * bE.coord j' w) := by
  conv_lhs => rw [← bE.sum_repr v, ← bE.sum_repr w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

end Coord

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv_eq_of_eqOn {f g : E → ℝ} {V : Set E} (hV : IsOpen V) (h : EqOn f g V) {x : E} (hx : x ∈ V) :
    fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hev : f =ᶠ[𝓝 x] g := eventually_of_mem (hV.mem_nhds hx) fun y hy => h hy
  refine ⟨Filter.EventuallyEq.fderiv_eq hev, ?_⟩
  have hev2 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV.mem_nhds hy) fun z hz => h hz)
  exact Filter.EventuallyEq.fderiv_eq hev2

end Deriv

end QD.ItoFormula
