module

public import QD.Proofs.M11Averages.Count
public import QD.Proofs.M11Averages.Ups

/-!
# Lemma 16.10: (16.24) on the lattice (§16.6)

"On either space the bound on `√λ Υ_R(λ)` gives `‖∂Υ_R(𝓛)‖ + ‖Υ_R(𝓛)∂*‖ ≤ CR`." On `ℓ²(ℤ³)`, with `m = R²/3 ≥ Υ_R` on
`[0, 12]`:
* `sum_int_grad_ups`: `∑_i ‖∂_iΥ_R g‖² = ⟨g, (1 - Φ_R)Υ_R g⟩ ≤ m‖g‖²`;
* `int_ups_grad`: `‖Υ_R∂_k f‖² ≤ m‖f‖²`;
* `int_ups_div`: `‖Υ_R∂*v‖² ≤ m‖v‖²`, from `‖Υ_R∂*v‖² = ⟨v, ∂Υ_R(Υ_R∂*v)⟩` and the first bound.
All of them follow from positivity of polynomials in `𝓛` that are nonnegative on `[0, 12]` (`integral_mul_aeval_le`).
-/

@[expose] public section

open MeasureTheory Polynomial

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields

/-- The action of `ℝ[ℤ³]` on lattice fields. -/
noncomputable abbrev actL : AlgHom ℝ Grp (Module.End ℝ (Site → ℝ)) :=
  actHom latSh_zero latSh_add

lemma memLp_actL (a : Grp) {f : Site → ℝ} (hf : MemLp f 2 (Measure.count : Measure Site)) : MemLp (actL a f) 2 (Measure.count : Measure Site) :=
  memLp_act latSh_zero latSh_add latSh_mp a hf

lemma int_mul_two {f g : Site → ℝ} (hf : MemLp f 2 (Measure.count : Measure Site)) (hg : MemLp g 2 (Measure.count : Measure Site)) : Integrable (fun x => f x * g x) (Measure.count : Measure Site) :=
  hf.integrable_mul hg

/-- **Positivity bound**: `∫ f p(𝓛) f ≤ m ∫ f²` for a polynomial with `0 ≤ p ≤ m` on `[0, 12]`. -/
lemma integral_mul_aeval_le {p : ℝ[X]} {m : ℝ} (hm : 0 < m) (hp : ∀ t, 0 ≤ t → t ≤ 12 → 0 ≤ p.eval t ∧ p.eval t ≤ m)
    {f : Site → ℝ} (hf : MemLp f 2 (Measure.count : Measure Site)) : ∫ x, f x * actL (aeval lap p) f x ∂(Measure.count : Measure Site) ≤ m * ∫ x, f x ^ 2 ∂(Measure.count : Measure Site) := by
  have hq : ∀ t, 0 ≤ t → t ≤ 12 → 0 ≤ (C m - p).eval t ∧ (C m - p).eval t ≤ m := fun t h0 h12 => by
    rw [eval_sub, eval_C]
    exact ⟨by linarith [(hp t h0 h12).2], by linarith [(hp t h0 h12).1]⟩
  have h := integral_mul_aeval_nonneg latSh_zero latSh_add latSh_mp hm hq hf
  have e : ∀ x, actL (aeval lap (C m - p)) f x = m * f x - actL (aeval lap p) f x := fun x => by
    simp only [map_sub, aeval_C, LinearMap.sub_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one]
    rw [map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
  have hpL := memLp_actL (aeval lap p) hf
  have e2 : ∫ x, f x * actL (aeval lap (C m - p)) f x ∂(Measure.count : Measure Site) =
      m * ∫ x, f x ^ 2 ∂(Measure.count : Measure Site) - ∫ x, f x * actL (aeval lap p) f x ∂(Measure.count : Measure Site) := by
    have e3 : (fun x => f x * actL (aeval lap (C m - p)) f x) =
        fun x => m * f x ^ 2 - f x * actL (aeval lap p) f x := funext fun x => by rw [e]; ring
    rw [e3, integral_sub (hf.integrable_sq.const_mul m) (int_mul_two hf hpL), integral_const_mul]
  linarith

/-- `Υ_R(𝓛) 𝓛 Υ_R(𝓛) = ((1 - Φ_R)Υ_R)(𝓛)`. -/
lemma kUps_lap_kUps (R : ℕ) : kUps R * lap * kUps R = aeval lap (upsilonRPoly R * X * upsilonRPoly R) := by
  rw [map_mul, map_mul, aeval_X, kUps]

variable {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
  (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
include hR h0R hpoly

lemma bounds_ups_lap_ups {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) :
    0 ≤ (upsilonRPoly R * X * upsilonRPoly R).eval t ∧
      (upsilonRPoly R * X * upsilonRPoly R).eval t ≤ (R : ℝ) ^ 2 / 3 := by
  have h := congrArg (eval t) (upsilon_mul_X h0R)
  rw [eval_mul, eval_X, eval_sub, eval_one] at h
  rw [eval_mul, eval_mul, eval_X, h]
  have h1 := phi_mem hR hpoly ht0 ht
  have h2 := upsilon_nonneg hR h0R hpoly ht0 ht
  have h3 := upsilon_le hR h0R hpoly ht0 ht
  constructor
  · exact mul_nonneg (by linarith) h2
  · nlinarith

omit h0R hpoly in
lemma R2_pos : (0 : ℝ) < (R : ℝ) ^ 2 / 3 := by
  have : (2 : ℝ) ≤ R := by exact_mod_cast hR
  positivity

/-- **`∑_i ‖∂_iΥ_R(𝓛) g‖² ≤ (R²/3)‖g‖²`.** -/
lemma sum_int_grad_ups {g : Site → ℝ} (hg : MemLp g 2 (Measure.count : Measure Site)) :
    ∑ i, ∫ x, actL (dF i * kUps R) g x ^ 2 ∂(Measure.count : Measure Site) ≤ (R : ℝ) ^ 2 / 3 * ∫ x, g x ^ 2 ∂(Measure.count : Measure Site) := by
  set u := actL (kUps R) g with hu
  have huL : MemLp u 2 (Measure.count : Measure Site) := memLp_actL _ hg
  have hT : ∀ i, actL (dF i * kUps R) g = actL (dF i) u := fun i => by
    rw [map_mul, Module.End.mul_apply]
  simp only [hT]
  have hdL : ∀ i, MemLp (actL (dF i) u) 2 (Measure.count : Measure Site) := fun i => memLp_actL _ huL
  have h1 : ∀ i, ∫ x, actL (dF i) u x ^ 2 ∂(Measure.count : Measure Site) = ∫ x, u x * actL (dB i) (actL (dF i) u) x ∂(Measure.count : Measure Site) := fun i => by
    rw [← integral_dF_mul latSh_zero latSh_add latSh_mp i huL (hdL i)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h2 : ∑ i, ∫ x, u x * actL (dB i) (actL (dF i) u) x ∂(Measure.count : Measure Site) = ∫ x, u x * actL lap u x ∂(Measure.count : Measure Site) := by
    rw [← integral_finsetSum _ fun i _ => int_mul_two huL (memLp_actL _ (hdL i))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [lap, map_sum, map_mul, Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
  have h3 : ∫ x, u x * actL lap u x ∂(Measure.count : Measure Site) = ∫ x, g x * actL (kUps R * lap * kUps R) g x ∂(Measure.count : Measure Site) := by
    have hs := symmOp_aeval latSh_zero latSh_add latSh_mp (upsilonRPoly R) g (actL lap u) hg (memLp_actL _ huL)
    rw [← kUps] at hs
    rw [hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hu, map_mul, Module.End.mul_apply]
  simp only [h1]
  rw [h2, h3, kUps_lap_kUps]
  exact integral_mul_aeval_le (R2_pos hR) (fun t h0 h12 => bounds_ups_lap_ups hR h0R hpoly h0 h12) hg

/-- **`‖Υ_R(𝓛)∂_k f‖² ≤ (R²/3)‖f‖²`.** -/
lemma int_ups_grad (k : Fin 3) {f : Site → ℝ} (hf : MemLp f 2 (Measure.count : Measure Site)) :
    ∫ x, actL (kUps R * dF k) f x ^ 2 ∂(Measure.count : Measure Site) ≤ (R : ℝ) ^ 2 / 3 * ∫ x, f x ^ 2 ∂(Measure.count : Measure Site) := by
  rw [mul_comm]
  refine le_trans ?_ (sum_int_grad_ups hR h0R hpoly hf)
  exact Finset.single_le_sum (f := fun i => ∫ x, actL (dF i * kUps R) f x ^ 2 ∂(Measure.count : Measure Site))
    (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ k)

/-- **`‖Υ_R(𝓛)∂*v‖² ≤ (R²/3)‖v‖²`.** -/
lemma int_ups_div {v : Site → Fin 3 → ℝ} (hv : ∀ j, MemLp (fun x => v x j) 2 (Measure.count : Measure Site)) :
    ∫ x, actL (kUps R) (∑ j, actL (dB j) fun y => v y j) x ^ 2 ∂(Measure.count : Measure Site) ≤
      (R : ℝ) ^ 2 / 3 * ∑ j, ∫ x, v x j ^ 2 ∂(Measure.count : Measure Site) := by
  set m : ℝ := (R : ℝ) ^ 2 / 3 with hm
  have hm0 : 0 < m := R2_pos hR
  set w : Site → ℝ := ∑ j, actL (dB j) fun y => v y j with hw
  have hwL : MemLp w 2 (Measure.count : Measure Site) := by
    rw [hw]
    exact memLp_finsetSum' _ fun j _ => memLp_actL _ (hv j)
  set u := actL (kUps R) w with hu
  have huL : MemLp u 2 (Measure.count : Measure Site) := memLp_actL _ hwL
  set uu := actL (kUps R) u with huu
  have huuL : MemLp uu 2 (Measure.count : Measure Site) := memLp_actL _ huL
  have ha : ∀ j, MemLp (actL (dF j) uu) 2 (Measure.count : Measure Site) := fun j => memLp_actL _ huuL
  -- `‖u‖² = ∑_j ⟨v_j, ∂_j uu⟩`
  have h1 : ∫ x, u x ^ 2 ∂(Measure.count : Measure Site) = ∑ j, ∫ x, v x j * actL (dF j) uu x ∂(Measure.count : Measure Site) := by
    have hs := symmOp_aeval latSh_zero latSh_add latSh_mp (upsilonRPoly R) w u hwL huL
    rw [← kUps] at hs
    have e1 : ∫ x, u x ^ 2 ∂(Measure.count : Measure Site) = ∫ x, w x * uu x ∂(Measure.count : Measure Site) := by
      rw [← hs]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1]
    have e2 : (fun x => w x * uu x) = fun x => ∑ j, actL (dB j) (fun y => v y j) x * uu x := funext fun x => by
      simp only [hw, Finset.sum_apply, Finset.sum_mul]
    rw [e2, integral_finsetSum _ fun j _ => int_mul_two (memLp_actL _ (hv j)) huuL]
    exact Finset.sum_congr rfl fun j _ => integral_dB_mul latSh_zero latSh_add latSh_mp j (hv j) huuL
  -- `∑_j ‖∂_j uu‖² ≤ m‖u‖²`
  have h2 : ∑ j, ∫ x, actL (dF j) uu x ^ 2 ∂(Measure.count : Measure Site) ≤ m * ∫ x, u x ^ 2 ∂(Measure.count : Measure Site) := by
    have h := sum_int_grad_ups hR h0R hpoly huL
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    rw [huu, map_mul, Module.End.mul_apply]
  -- Young's inequality
  have h3 : ∀ j, ∫ x, v x j * actL (dF j) uu x ∂(Measure.count : Measure Site) ≤
      m / 2 * ∫ x, v x j ^ 2 ∂(Measure.count : Measure Site) + 1 / (2 * m) * ∫ x, actL (dF j) uu x ^ 2 ∂(Measure.count : Measure Site) := fun j => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hv j).integrable_sq.const_mul _)
      ((ha j).integrable_sq.const_mul _)]
    refine integral_mono (int_mul_two (hv j) (ha j)) (((hv j).integrable_sq.const_mul _).add
      ((ha j).integrable_sq.const_mul _)) fun x => ?_
    have key : 0 ≤ (m * v x j - actL (dF j) uu x) ^ 2 / (2 * m) := by positivity
    have e : (m * v x j - actL (dF j) uu x) ^ 2 / (2 * m) =
        m / 2 * v x j ^ 2 + 1 / (2 * m) * actL (dF j) uu x ^ 2 - v x j * actL (dF j) uu x := by
      field_simp
      ring
    simp only
    linarith
  have h4 : ∫ x, u x ^ 2 ∂(Measure.count : Measure Site) ≤
      m / 2 * ∑ j, ∫ x, v x j ^ 2 ∂(Measure.count : Measure Site) + 1 / (2 * m) * ∑ j, ∫ x, actL (dF j) uu x ^ 2 ∂(Measure.count : Measure Site) := by
    rw [h1]
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * m))
  have e : 1 / (2 * m) * (m * ∫ x, u x ^ 2 ∂(Measure.count : Measure Site)) = (∫ x, u x ^ 2 ∂(Measure.count : Measure Site)) / 2 := by
    field_simp
  rw [e] at h5
  linarith

end QD.M11Averages
