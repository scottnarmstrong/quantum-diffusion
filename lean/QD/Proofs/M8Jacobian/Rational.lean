module

public import QD.Proofs.M8Jacobian.Count
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 13.12: projections of a rational map have at most `(m')^N` regular preimages

proof of Lemma 13.12: "For a prescribed real output, multiply the equations by the squared moduli of the
denominators. Their degrees are less than `m' = 2(p+1)m + 1`, and regular solutions on the domain stay regular."
-/

public section

open MvPolynomial Filter Topology
open scoped ComplexConjugate

namespace QD.M8Jacobian

variable {N m : ℕ}

/-- The real (`false`) or imaginary (`true`) part. -/
@[expose] noncomputable def part (s : Bool) : ℂ →L[ℝ] ℝ :=
  if s then Complex.imCLM else Complex.reCLM

/-- The value of a polynomial at a real point. -/
@[expose] noncomputable def evalR (p : MvPolynomial (Fin N) ℂ) (t : Fin N → ℝ) : ℂ :=
  eval (fun k => (t k : ℂ)) p

/-- The projected rational map `t ↦ (part (σ i) (n_i(t) / q(t)))_i`. -/
@[expose] noncomputable def ratMap (σ : Fin N → Bool) (n : Fin N → MvPolynomial (Fin N) ℂ) (q : MvPolynomial (Fin N) ℂ)
    (t : Fin N → ℝ) : Fin N → ℝ :=
  fun i => part (σ i) (evalR (n i) t / evalR q t)

lemma contDiff_evalR (p : MvPolynomial (Fin N) ℂ) : ContDiff ℝ 1 (evalR p) := by
  unfold evalR
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k))

lemma contDiffAt_ratMap (σ : Fin N → Bool) (n : Fin N → MvPolynomial (Fin N) ℂ) (q : MvPolynomial (Fin N) ℂ)
    (t : Fin N → ℝ) (h : evalR q t ≠ 0) : ContDiffAt ℝ 1 (ratMap σ n q) t := by
  refine contDiffAt_pi.2 fun i => (part (σ i)).contDiff.contDiffAt.comp t ?_
  simp only [div_eq_mul_inv]
  exact (contDiff_evalR _).contDiffAt.mul ((contDiff_evalR q).contDiffAt.inv h)

lemma hasStrictFDerivAt_ratMap (σ : Fin N → Bool) (n : Fin N → MvPolynomial (Fin N) ℂ) (q : MvPolynomial (Fin N) ℂ)
    (t : Fin N → ℝ) (h : evalR q t ≠ 0) :
    HasStrictFDerivAt (ratMap σ n q) (fderiv ℝ (ratMap σ n q) t) t :=
  (contDiffAt_ratMap σ n q t h).hasStrictFDerivAt one_ne_zero

/-- The polynomial `|q|² (part (n / q) - y)`. -/
noncomputable def clearedPoly (s : Bool) (n q : MvPolynomial (Fin N) ℂ) (y : ℝ) : MvPolynomial (Fin N) ℂ :=
  (if s then C (2 * Complex.I)⁻¹ * (n * map (starRingEnd ℂ) q - map (starRingEnd ℂ) n * q)
    else C 2⁻¹ * (n * map (starRingEnd ℂ) q + map (starRingEnd ℂ) n * q)) - C (y : ℂ) * (q * map (starRingEnd ℂ) q)

lemma evalR_map_conj (p : MvPolynomial (Fin N) ℂ) (t : Fin N → ℝ) :
    eval (fun k => (t k : ℂ)) (map (starRingEnd ℂ) p) = conj (eval (fun k => (t k : ℂ)) p) := by
  rw [map_eval]
  congr 2
  funext k
  simp

lemma eval_clearedPoly (s : Bool) (n q : MvPolynomial (Fin N) ℂ) (y : ℝ) (t : Fin N → ℝ) (h : evalR q t ≠ 0) :
    eval (fun k => (t k : ℂ)) (clearedPoly s n q y) =
      ((Complex.normSq (evalR q t) * (part s (evalR n t / evalR q t) - y) : ℝ) : ℂ) := by
  have key : evalR n t * conj (evalR q t) = (Complex.normSq (evalR q t) : ℂ) * (evalR n t / evalR q t) := by
    rw [← Complex.mul_conj]
    field_simp
  have hsw : eval (fun k => (t k : ℂ)) (map (starRingEnd ℂ) n) * evalR q t = conj (evalR n t * conj (evalR q t)) := by
    rw [evalR_map_conj, map_mul, Complex.conj_conj]
    rfl
  have hq : evalR q t * conj (evalR q t) = (Complex.normSq (evalR q t) : ℂ) := Complex.mul_conj _
  have hpart : (if s then (2 * Complex.I)⁻¹ * (evalR n t * conj (evalR q t) - conj (evalR n t * conj (evalR q t)))
      else 2⁻¹ * (evalR n t * conj (evalR q t) + conj (evalR n t * conj (evalR q t)))) =
      ((Complex.normSq (evalR q t) * part s (evalR n t / evalR q t) : ℝ) : ℂ) := by
    have hre : (evalR n t * conj (evalR q t)).re = Complex.normSq (evalR q t) * (evalR n t / evalR q t).re := by
      rw [key, Complex.re_ofReal_mul]
    have him : (evalR n t * conj (evalR q t)).im = Complex.normSq (evalR q t) * (evalR n t / evalR q t).im := by
      rw [key, Complex.im_ofReal_mul]
    cases s
    · simp only [Bool.false_eq_true, ite_false, part, Complex.reCLM_apply, Complex.add_conj, ← hre]
      push_cast
      ring
    · simp only [ite_true, part, Complex.imCLM_apply, Complex.sub_conj, ← him]
      have : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [inv_mul_eq_iff_eq_mul₀ this]
      push_cast
      ring
  unfold evalR at hsw hq hpart key ⊢
  have hsplit : eval (fun k => (t k : ℂ)) (clearedPoly s n q y) =
      (if s then (2 * Complex.I)⁻¹ * (eval (fun k => (t k : ℂ)) n * conj (eval (fun k => (t k : ℂ)) q) -
          eval (fun k => (t k : ℂ)) (map (starRingEnd ℂ) n) * eval (fun k => (t k : ℂ)) q)
        else 2⁻¹ * (eval (fun k => (t k : ℂ)) n * conj (eval (fun k => (t k : ℂ)) q) +
          eval (fun k => (t k : ℂ)) (map (starRingEnd ℂ) n) * eval (fun k => (t k : ℂ)) q)) -
        (y : ℂ) * (eval (fun k => (t k : ℂ)) q * conj (eval (fun k => (t k : ℂ)) q)) := by
    cases s <;> simp only [clearedPoly, Bool.false_eq_true, ite_false, ite_true, map_sub, map_add, map_mul, eval_C,
      evalR_map_conj]
  rw [hsplit, hsw, hq, hpart]
  push_cast
  ring

lemma totalDegree_clearedPoly (s : Bool) {n q : MvPolynomial (Fin N) ℂ} (y : ℝ) (hn : n.totalDegree ≤ m)
    (hq : q.totalDegree ≤ m) : (clearedPoly s n q y).totalDegree < 2 * m + 1 := by
  have hmap : ∀ p : MvPolynomial (Fin N) ℂ, p.totalDegree ≤ m → (map (starRingEnd ℂ) p).totalDegree ≤ m :=
    fun p hp => (Finset.sup_mono (support_map_subset _ _)).trans hp
  have hmul : ∀ a b : MvPolynomial (Fin N) ℂ, a.totalDegree ≤ m → b.totalDegree ≤ m → (a * b).totalDegree ≤ 2 * m :=
    fun a b ha hb => (totalDegree_mul _ _).trans (by omega)
  have hC : ∀ (c : ℂ) (a : MvPolynomial (Fin N) ℂ), a.totalDegree ≤ 2 * m → (C c * a).totalDegree ≤ 2 * m :=
    fun c a ha => (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
  have h1 := hmul _ _ hn (hmap _ hq)
  have h2 := hmul _ _ (hmap _ hn) hq
  refine Nat.lt_succ_of_le ((totalDegree_sub _ _).trans (max_le ?_ (hC _ _ (hmul _ _ hq (hmap _ hq)))))
  split_ifs
  · exact hC _ _ ((totalDegree_sub _ _).trans (max_le h1 h2))
  · exact hC _ _ ((totalDegree_add _ _).trans (max_le h1 h2))

/-- On a set where the denominator does not vanish, every value of the projected rational map is taken at no more than
`(2m+1)^N` regular points. -/
lemma card_le_ratMap (σ : Fin N → Bool) (n : Fin N → MvPolynomial (Fin N) ℂ) (q : MvPolynomial (Fin N) ℂ)
    (hn : ∀ i, (n i).totalDegree ≤ m) (hq : q.totalDegree ≤ m) (y : Fin N → ℝ) (Z : Finset (Fin N → ℝ))
    (hZ : ∀ t ∈ Z, evalR q t ≠ 0 ∧ (fderiv ℝ (ratMap σ n q) t).det ≠ 0 ∧ ratMap σ n q t = y) :
    Z.card ≤ (2 * m + 1) ^ N := by
  refine card_le_of_regular_zeros (fun i => clearedPoly (σ i) (n i) q (y i))
    (fun i => totalDegree_clearedPoly _ _ (hn i) hq) ?_ Z fun z hz => ?_
  · intro u i
    have hreal : conj (eval (fun k => (u k : ℂ)) (clearedPoly (σ i) (n i) q (y i))) =
        eval (fun k => (u k : ℂ)) (clearedPoly (σ i) (n i) q (y i)) := by
      have hmap : map (starRingEnd ℂ) (clearedPoly (σ i) (n i) q (y i)) = clearedPoly (σ i) (n i) q (y i) := by
        have hcc : ∀ p : MvPolynomial (Fin N) ℂ, map (starRingEnd ℂ) (map (starRingEnd ℂ) p) = p := by
          intro p
          rw [MvPolynomial.map_map]
          have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := RingHom.ext fun x => Complex.conj_conj x
          rw [this, MvPolynomial.map_id]
        have c1 : conj ((2 : ℂ) * Complex.I)⁻¹ = -((2 : ℂ) * Complex.I)⁻¹ := by
          rw [map_inv₀, map_mul, Complex.conj_I, map_ofNat, mul_neg, inv_neg]
        have c2 : conj (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
        unfold clearedPoly
        cases σ i
        · simp only [Bool.false_eq_true, ite_false, map_sub, map_mul, map_add, map_C, hcc, c2, Complex.conj_ofReal]
          ring
        · simp only [ite_true, map_sub, map_mul, map_C, hcc, c1, map_neg, Complex.conj_ofReal]
          ring
      rw [← evalR_map_conj, hmap]
    exact Complex.conj_eq_iff_im.1 hreal
  · obtain ⟨hqz, hdet, hy⟩ := hZ z hz
    have hzero : ∀ i, ratMap σ n q z i - y i = 0 := fun i => by rw [hy, sub_self]
    refine ⟨fun i => ?_, ?_⟩
    · rw [eval_clearedPoly _ _ _ _ _ hqz]
      have : part (σ i) (evalR (n i) z / evalR q z) - y i = 0 := hzero i
      rw [this, mul_zero, Complex.ofReal_zero]
    set c : ℝ := Complex.normSq (evalR q z) with hc
    have hc0 : c ≠ 0 := (Complex.normSq_pos.2 hqz).ne'
    have hdet' : (c • fderiv ℝ (ratMap σ n q) z).det ≠ 0 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hc0) hdet
    refine ⟨(c • fderiv ℝ (ratMap σ n q) z).toContinuousLinearEquivOfDetNeZero hdet', ?_⟩
    have hcd : HasStrictFDerivAt (fun t => Complex.normSq (evalR q t))
        (fderiv ℝ (fun t => Complex.normSq (evalR q t)) z) z := by
      have : ContDiff ℝ 1 (fun t => Complex.normSq (evalR q t)) := by
        have h := contDiff_evalR q
        simp only [Complex.normSq_apply]
        exact ((Complex.reCLM.contDiff.comp h).mul (Complex.reCLM.contDiff.comp h)).add
          ((Complex.imCLM.contDiff.comp h).mul (Complex.imCLM.contDiff.comp h))
      exact this.contDiffAt.hasStrictFDerivAt one_ne_zero
    have hF := (hasStrictFDerivAt_ratMap σ n q z hqz).sub_const y
    have hprod := hcd.smul hF
    rw [hy, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at hprod
    refine hprod.congr_of_eventuallyEq ?_
    have hcont : Continuous (evalR q) := (contDiff_evalR q).continuous
    filter_upwards [hcont.continuousAt.eventually_ne hqz] with t ht
    funext i
    change Complex.normSq (evalR q t) * (ratMap σ n q t i - y i) =
      (eval (fun k => (t k : ℂ)) (clearedPoly (σ i) (n i) q (y i))).re
    rw [eval_clearedPoly _ _ _ _ _ ht, Complex.ofReal_re]
    rfl

end QD.M8Jacobian
