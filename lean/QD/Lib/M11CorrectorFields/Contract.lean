module

public import QD.Lib.M11CorrectorFields.L2Cov

/-!
# Library: `𝒫_R` is a contraction on `L²` (§16.6)

For a measure preserving action of `ℤ³` on a measure space (the law of the inputs, or counting measure on the lattice), the edge
part `∂ Υ_R(𝓛) ∂*` of `𝒫_R` does not increase `∑_i ∫ v_i²` (`sum_integral_sq_projR_le`). With `T = ∂Υ_R(𝓛)∂*` and `w = ∂*v`:
`∑_i ∫ (Tv)_i² = ∫ w Υ_R 𝓛 Υ_R w = ∫ w (1 - Φ_R)Υ_R w` and `∑_i ∫ (Tv)_i v_i = ∫ w Υ_R w`, and their difference `∫ w Φ_RΥ_R w` is
nonnegative because `Φ_RΥ_R ≥ 0` on `[0, 12]`, which contains the spectrum of `𝓛` (`integral_mul_aeval_nonneg`, from the
contraction bound `integral_sq_act_le`).
-/

@[expose] public section

open MeasureTheory Polynomial

namespace QD.Lib.M11CorrectorFields

variable {α : Type*} [MeasurableSpace α] {P : Measure α}
  {sh : Site → α → α} (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x)
  (hsh : ∀ z, MeasurePreserving (sh z) P P)

lemma integrable_mul_two {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun x => f x * g x) P :=
  hf.integrable_mul hg

include hsh in
lemma integral_comp_shift (z : Site) {g : α → ℝ} (hg : Integrable g P) : ∫ x, g (sh z x) ∂P = ∫ x, g x ∂P := by
  have h := integral_map (hsh z).measurable.aemeasurable (f := g) (by rw [(hsh z).map_eq]; exact hg.aestronglyMeasurable)
  rw [(hsh z).map_eq] at h
  exact h.symm

include h0 hadd hsh in
/-- The shift by `z` is adjoint to the shift by `-z`. -/
lemma integral_shift_mul (z : Site) {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, f (sh z x) * g x ∂P = ∫ x, f x * g (sh (-z) x) ∂P := by
  have hg' : MemLp (fun x => g (sh (-z) x)) 2 P := hg.comp_measurePreserving (hsh (-z))
  have h := integral_comp_shift hsh z (integrable_mul_two hf hg')
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h
  rw [hadd, neg_add_cancel, h0]

/-- `a` is symmetric for the pairing `∫ f g`. -/
def SymmOp (a : Grp) : Prop :=
  ∀ f g : α → ℝ, MemLp f 2 P → MemLp g 2 P →
    ∫ x, actHom h0 hadd a f x * g x ∂P = ∫ x, f x * actHom h0 hadd a g x ∂P

include hsh in
lemma integral_dF_mul (j : Fin 3) {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, actHom h0 hadd (dF j) f x * g x ∂P = ∫ x, f x * actHom h0 hadd (dB j) g x ∂P := by
  simp only [actHom_dF, actHom_dB, sub_mul, mul_sub]
  have i1 : Integrable (fun x => f (sh (coordVec j) x) * g x) P :=
    integrable_mul_two (hf.comp_measurePreserving (hsh _)) hg
  have i2 : Integrable (fun x => f x * g (sh (-coordVec j) x)) P :=
    integrable_mul_two hf (hg.comp_measurePreserving (hsh _))
  rw [integral_sub i1 (integrable_mul_two hf hg), integral_sub i2 (integrable_mul_two hf hg),
    integral_shift_mul h0 hadd hsh _ hf hg]

include hsh in
lemma integral_dB_mul (j : Fin 3) {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, actHom h0 hadd (dB j) f x * g x ∂P = ∫ x, f x * actHom h0 hadd (dF j) g x ∂P := by
  have h := integral_dF_mul h0 hadd hsh j hg hf
  simp only [mul_comm (g _), mul_comm (actHom h0 hadd (dF j) g _)] at h
  exact h.symm

lemma symmOp_one : SymmOp h0 hadd (P := P) 1 := fun f g _ _ => by
  simp only [map_one, Module.End.one_apply]

include hsh in
lemma SymmOp.add {a b : Grp} (ha : SymmOp h0 hadd (P := P) a) (hb : SymmOp h0 hadd (P := P) b) :
    SymmOp h0 hadd (P := P) (a + b) := fun f g hf hg => by
  simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, mul_add]
  rw [integral_add (integrable_mul_two (memLp_act h0 hadd hsh a hf) hg) (integrable_mul_two (memLp_act h0 hadd hsh b hf) hg),
    integral_add (integrable_mul_two hf (memLp_act h0 hadd hsh a hg)) (integrable_mul_two hf (memLp_act h0 hadd hsh b hg)),
    ha f g hf hg, hb f g hf hg]

lemma SymmOp.smul (c : ℝ) {a : Grp} (ha : SymmOp h0 hadd (P := P) a) : SymmOp h0 hadd (P := P) (c • a) :=
  fun f g hf hg => by
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    simp only [← mul_assoc, mul_comm (f _) c]
    simp only [mul_assoc, integral_const_mul]
    rw [ha f g hf hg]

include hsh in
lemma SymmOp.mul {a b : Grp} (ha : SymmOp h0 hadd (P := P) a) (hb : SymmOp h0 hadd (P := P) b) :
    SymmOp h0 hadd (P := P) (a * b) := fun f g hf hg => by
  simp only [map_mul, Module.End.mul_apply]
  rw [ha _ g (memLp_act h0 hadd hsh b hf) hg, hb f _ hf (memLp_act h0 hadd hsh a hg), ← Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]

include hsh in
lemma symmOp_lap : SymmOp h0 hadd (P := P) lap := by
  have h : ∀ s : Finset (Fin 3), SymmOp h0 hadd (P := P) (∑ j ∈ s, dB j * dF j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun f g _ _ => by simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine SymmOp.add h0 hadd hsh (fun f g hf hg => ?_) ih
      simp only [map_mul, Module.End.mul_apply]
      rw [integral_dB_mul h0 hadd hsh j (memLp_act h0 hadd hsh _ hf) hg,
        integral_dF_mul h0 hadd hsh j hf (memLp_act h0 hadd hsh _ hg)]
  exact h Finset.univ

include hsh in
lemma symmOp_aeval (p : ℝ[X]) : SymmOp h0 hadd (P := P) (aeval lap p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact SymmOp.add h0 hadd hsh hp hq
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def]
    refine SymmOp.smul h0 hadd c ?_
    induction n with
    | zero => rw [pow_zero]; exact symmOp_one h0 hadd
    | succ n ih => rw [pow_succ]; exact SymmOp.mul h0 hadd hsh ih (symmOp_lap h0 hadd hsh)

include h0 hadd hsh in
/-- **Positivity**: `∫ f p(𝓛) f ≥ 0` for a polynomial with `0 ≤ p ≤ m` on `[0, 12]`. -/
lemma integral_mul_aeval_nonneg {p : ℝ[X]} {m : ℝ} (hm : 0 < m) (hp : ∀ t, 0 ≤ t → t ≤ 12 → 0 ≤ p.eval t ∧ p.eval t ≤ m)
    {f : α → ℝ} (hf : MemLp f 2 P) : 0 ≤ ∫ x, f x * actHom h0 hadd (aeval lap p) f x ∂P := by
  set s : ℝ[X] := C (2 / m) * p - 1 with hs
  have hs1 : ∀ t, 0 ≤ t → t ≤ 12 → |s.eval t| ≤ 1 := fun t ht0 ht => by
    obtain ⟨h1, h2⟩ := hp t ht0 ht
    rw [hs, eval_sub, eval_mul, eval_C, eval_one, abs_le]
    constructor
    · have : 0 ≤ 2 / m * p.eval t := by positivity
      linarith
    · have : 2 / m * p.eval t ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hm]
        linarith
      linarith
  have hsq := integral_sq_act_le h0 hadd hsh hs1 hf
  set g := actHom h0 hadd (aeval lap s) f with hg
  have hgL : MemLp g 2 P := memLp_act h0 hadd hsh _ hf
  have hpL : MemLp (actHom h0 hadd (aeval lap p) f) 2 P := memLp_act h0 hadd hsh _ hf
  have hge : ∀ x, g x = 2 / m * actHom h0 hadd (aeval lap p) f x - f x := fun x => by
    simp only [hg, hs, map_sub, map_mul, aeval_C, map_one, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply,
      Module.End.one_apply, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, map_one, Module.End.one_apply]
  have h1 : ∀ x, -(f x ^ 2 + g x ^ 2) / 2 ≤ f x * g x := fun x => by nlinarith [sq_nonneg (f x + g x)]
  have h2 : ∫ x, -(f x ^ 2 + g x ^ 2) / 2 ∂P ≤ ∫ x, f x * g x ∂P :=
    integral_mono ((hf.integrable_sq.add hgL.integrable_sq).neg.div_const 2) (integrable_mul_two hf hgL) h1
  have e1 : ∫ x, -(f x ^ 2 + g x ^ 2) / 2 ∂P = -(∫ x, f x ^ 2 ∂P + ∫ x, g x ^ 2 ∂P) / 2 := by
    rw [integral_div, integral_neg, integral_add hf.integrable_sq hgL.integrable_sq]
  have e2 : ∫ x, f x * g x ∂P = 2 / m * ∫ x, f x * actHom h0 hadd (aeval lap p) f x ∂P - ∫ x, f x ^ 2 ∂P := by
    have e : (fun x => f x * g x) = fun x => 2 / m * (f x * actHom h0 hadd (aeval lap p) f x) - f x ^ 2 :=
      funext fun x => by rw [hge]; ring
    rw [e, integral_sub ((integrable_mul_two hf hpL).const_mul (2 / m)) hf.integrable_sq, integral_const_mul]
  have h3 : 0 ≤ 2 / m * ∫ x, f x * actHom h0 hadd (aeval lap p) f x ∂P := by linarith
  exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 / m)).1 h3

/-! ### The polynomials -/

omit [MeasurableSpace α] in
lemma upsilon_mul_X {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) : upsilonRPoly R * X = 1 - phiRPoly R := by
  have h1 := divX_mul_X_add (1 - phiRPoly R)
  rwa [coeff_zero_eq_eval_zero, eval_sub, eval_one, h0R, sub_self, map_zero, add_zero] at h1

lemma phi_mem {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 12) : 0 ≤ (phiRPoly R).eval t ∧ (phiRPoly R).eval t ≤ 1 := by
  rw [hpoly t ht0 ht]
  exact ⟨(phiR_bounds hR ht0 ht).1, (phiR_bounds hR ht0 ht).2.1⟩

lemma upsilon_nonneg {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) :
    0 ≤ (upsilonRPoly R).eval t := by
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 12 → 0 ≤ (upsilonRPoly R).eval s := fun s hs hs12 => by
    have h := congrArg (eval s) (upsilon_mul_X h0R)
    rw [eval_mul, eval_X, eval_sub, eval_one] at h
    have := (phi_mem hR hpoly hs.le hs12).2
    by_contra hneg
    push Not at hneg
    nlinarith
  rcases ht0.eq_or_lt with rfl | htp
  · have hlim : Filter.Tendsto (fun s => (upsilonRPoly R).eval s) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((upsilonRPoly R).eval 0)) :=
      ((upsilonRPoly R).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 12)] with s hs
    exact hpos s hs.1 hs.2.le
  · exact hpos t htp ht

lemma exists_bound_poly (p : ℝ[X]) : ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 12 → p.eval t ≤ m := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (p.continuous.continuousOn (s := Set.Icc (0 : ℝ) 12))
  refine ⟨max C 1, by positivity, fun t ht0 ht => ?_⟩
  exact (le_abs_self _).trans ((hC t ⟨ht0, ht⟩).trans (le_max_left _ _))

/-! ### The contraction -/

include h0 hadd hsh in
/-- **`𝒫_R` is a contraction on edge fields**: `∑_i ∫ (∂_iΥ_R(𝓛)∂*v)² ≤ ∑_i ∫ v_i²`. -/
lemma sum_integral_sq_projR_le {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {v : α → Fin 3 → ℝ}
    (hv : ∀ j, MemLp (fun x => v x j) 2 P) :
    ∑ i, ∫ x, actHom h0 hadd (dF i * kUps R) (∑ j, actHom h0 hadd (dB j) fun y => v y j) x ^ 2 ∂P ≤
      ∑ i, ∫ x, v x i ^ 2 ∂P := by
  set w : α → ℝ := ∑ j, actHom h0 hadd (dB j) fun y => v y j with hw
  have hwL : MemLp w 2 P := by
    rw [hw]
    exact memLp_finsetSum' _ fun j _ => memLp_act h0 hadd hsh _ (hv j)
  set u := actHom h0 hadd (kUps R) w with hu
  have huL : MemLp u 2 P := memLp_act h0 hadd hsh _ hwL
  have hT : ∀ i, actHom h0 hadd (dF i * kUps R) w = actHom h0 hadd (dF i) u := fun i => by
    rw [map_mul, Module.End.mul_apply]
  simp only [hT]
  have hdL : ∀ i, MemLp (actHom h0 hadd (dF i) u) 2 P := fun i => memLp_act h0 hadd hsh _ huL
  -- the two pairings
  have hS : ∑ i, ∫ x, actHom h0 hadd (dF i) u x ^ 2 ∂P = ∫ x, w x * actHom h0 hadd (kUps R * lap * kUps R) w x ∂P := by
    have e1 : ∀ i, ∫ x, actHom h0 hadd (dF i) u x ^ 2 ∂P = ∫ x, u x * actHom h0 hadd (dB i * dF i) u x ∂P := fun i => by
      rw [map_mul, Module.End.mul_apply, ← integral_dF_mul h0 hadd hsh i huL (hdL i)]
      simp only [sq]
    simp only [e1]
    rw [← integral_finsetSum _ fun i _ => integrable_mul_two huL (memLp_act h0 hadd hsh _ huL)]
    have e2 : (fun x => ∑ i, u x * actHom h0 hadd (dB i * dF i) u x) = fun x => u x * actHom h0 hadd lap u x := by
      funext x
      rw [lap, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
    have hlu : MemLp (actHom h0 hadd lap u) 2 P := memLp_act h0 hadd hsh _ huL
    have hk : SymmOp h0 hadd (P := P) (kUps R) := symmOp_aeval h0 hadd hsh _
    rw [e2]
    conv_lhs => arg 2; ext x; arg 1; rw [hu]
    rw [hk w _ hwL hlu]
    simp only [hu, map_mul, Module.End.mul_apply]
  have hk : SymmOp h0 hadd (P := P) (kUps R) := symmOp_aeval h0 hadd hsh _
  have hX : ∑ i, ∫ x, actHom h0 hadd (dF i) u x * v x i ∂P = ∫ x, w x * actHom h0 hadd (kUps R) w x ∂P := by
    simp only [fun i => integral_dF_mul h0 hadd hsh i huL (hv i)]
    rw [← integral_finsetSum _ fun i _ => integrable_mul_two huL (memLp_act h0 hadd hsh _ (hv i))]
    have e : (fun x => ∑ i, u x * actHom h0 hadd (dB i) (fun y => v y i) x) = fun x => u x * w x := by
      funext x
      rw [← Finset.mul_sum, hw, Finset.sum_apply]
    rw [e, hu, hk w w hwL hwL]
  have hdiff : 0 ≤ ∫ x, w x * actHom h0 hadd (kUps R) w x ∂P -
      ∫ x, w x * actHom h0 hadd (kUps R * lap * kUps R) w x ∂P := by
    rw [← integral_sub (integrable_mul_two hwL (memLp_act h0 hadd hsh _ hwL))
      (integrable_mul_two hwL (memLp_act h0 hadd hsh _ hwL))]
    have e : kUps R - kUps R * lap * kUps R = aeval lap (upsilonRPoly R * phiRPoly R) := by
      rw [map_mul, ← kUps, ← kPhi, mul_assoc, mul_comm lap, kUps_mul_lap h0R]
      ring
    have e2 : (fun x => w x * actHom h0 hadd (kUps R) w x - w x * actHom h0 hadd (kUps R * lap * kUps R) w x) =
        fun x => w x * actHom h0 hadd (aeval lap (upsilonRPoly R * phiRPoly R)) w x := by
      funext x
      rw [← e, map_sub, LinearMap.sub_apply, Pi.sub_apply, mul_sub]
    rw [e2]
    obtain ⟨m, hm, hmb⟩ := exists_bound_poly (upsilonRPoly R * phiRPoly R)
    refine integral_mul_aeval_nonneg h0 hadd hsh hm (fun t ht0 ht => ⟨?_, hmb t ht0 ht⟩) hwL
    rw [eval_mul]
    exact mul_nonneg (upsilon_nonneg hR h0R hpoly ht0 ht) (phi_mem hR hpoly ht0 ht).1
  have hXle : ∑ i, ∫ x, actHom h0 hadd (dF i) u x * v x i ∂P ≤
      (∑ i, ∫ x, actHom h0 hadd (dF i) u x ^ 2 ∂P + ∑ i, ∫ x, v x i ^ 2 ∂P) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_add (hdL i).integrable_sq (hv i).integrable_sq, ← integral_div]
    refine integral_mono (integrable_mul_two (hdL i) (hv i)) (((hdL i).integrable_sq.add (hv i).integrable_sq).div_const 2)
      fun x => ?_
    change actHom h0 hadd (dF i) u x * v x i ≤ (actHom h0 hadd (dF i) u x ^ 2 + v x i ^ 2) / 2
    nlinarith [sq_nonneg (actHom h0 hadd (dF i) u x - v x i)]
  rw [hX] at hXle
  rw [hS] at hXle ⊢
  linarith

end QD.Lib.M11CorrectorFields
