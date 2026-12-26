module

public import QD.Proofs.PHomresp.Sesq
public import QD.Defs.M11.Response

/-!
# Proposition 16.3: coercivity of the weak form and the error estimate

"by (16.7) and the coercivity of `B^Λ`, the real part of the left side of (16.16) tested on the pair itself is at least
`c min{1, Re ζ}(‖u‖_{(r)} + r‖(∂v, w)‖_{(r)})²`. This gives existence and uniqueness in finite dimension, hence also for the cube
equation. Testing with the error pair divided by its norm … bounds `‖u - u^a‖_{(r)}` by (16.40)."

The weak form `aform b r J ζ ϖ vw' vw = r²r^{-3} B(p', p) + ζ⟨u', ϖu⟩_{(r)}` of (16.16) (`B = sesq b`, `p = (∂v, w)` = `pOf`,
`u = v + Jw`), exactly as in `QD.WeakClaim.Stmt`. The test norm is `tnorm = ‖u‖_{(r)} + r‖p‖_{(r)}`.
* `re_aform_self_ge`: for `b` coercive with constant `c_*/2` on the cube and `ϖ` real with `Re ϖ ≥ 1/2`, the real part of
  `aform vw vw` is at least `(m/2) tnorm(vw)²`, `m = min(c_*/2, Re ζ/2)`;
* `tnorm_sub_le`: if `aform · vw = S` and `|aform vw' vwᵃ - S vw'| ≤ ε tnorm(vw')` for every test, then
  `tnorm(vw - vwᵃ) ≤ 2ε/m`.
-/

@[expose] public section

namespace QD.PHomresp

variable {Λ : Finset Site}

/-- The complex field `(∂v, w)` of a pair of site functions of `Λ`, `∂v` on the internal bonds (as in `QD.WeakClaim.Stmt`). -/
def pOf (Λ : Finset Site) (v w : Λ → ℂ) : CField := fun x c =>
  match c with
  | some i => if x ∈ Λ ∧ x + coordVec i ∈ Λ then siteValue v (x + coordVec i) - siteValue v x else 0
  | none => siteValue w x

/-- The norm of `Λ` of a real field: the scalar components at the sites and the edge components on the internal bonds. -/
noncomputable def cubeNorm (Λ : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))

/-- The `ℓ²` norm on `Λ` of a complex field. -/
noncomputable def cn (Λ : Finset Site) (p : CField) : ℝ :=
  √(∑ x ∈ Λ, ∑ c, ‖p x c‖ ^ 2)

/-- The test norm `‖u‖_{(r)} + r‖(∂v, w)‖_{(r)}`, `u = v + Jw`. -/
noncomputable def tnorm (r J : ℝ) (vw : (Λ → ℂ) × (Λ → ℂ)) : ℝ :=
  scaledNorm r (vw.1 + (J : ℂ) • vw.2) + r * (r ^ (-(3 / 2 : ℝ)) * cn Λ (pOf Λ vw.1 vw.2))

/-- The weak form of (16.16). -/
noncomputable def aform (b : EdgeScalarField Site → EdgeScalarField Site → ℝ) (r J : ℝ) (ζ : ℂ) (ϖ : Λ → ℂ)
    (vw' vw : (Λ → ℂ) × (Λ → ℂ)) : ℂ :=
  ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * sesq b (pOf Λ vw'.1 vw'.2) (pOf Λ vw.1 vw.2) +
    ζ * scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (fun x => ϖ x * (vw.1 + (J : ℂ) • vw.2) x)

lemma pOf_sub (v w v' w' : Λ → ℂ) : pOf Λ (v - v') (w - w') = pOf Λ v w - pOf Λ v' w' := by
  funext x c
  cases c with
  | none => simp [pOf, siteValue]; split_ifs <;> simp
  | some i =>
    simp only [pOf, Pi.sub_apply]
    split_ifs with h
    · simp [siteValue, h.1, h.2]
      ring
    · simp

lemma scaledInner_sub_right (r : ℝ) (φ ψ ψ' : Λ → ℂ) :
    scaledInner r φ (ψ - ψ') = scaledInner r φ ψ - scaledInner r φ ψ' := by
  simp only [scaledInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The weak form is additive in the solution pair. -/
lemma aform_sub_right {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
    (hQ : ∀ p, Q p = B p p) (r J : ℝ) (ζ : ℂ) (ϖ : Λ → ℂ) (vw' vw₁ vw₂ : (Λ → ℂ) × (Λ → ℂ)) :
    aform (polarize Q) r J ζ ϖ vw' (vw₁ - vw₂) = aform (polarize Q) r J ζ ϖ vw' vw₁ - aform (polarize Q) r J ζ ϖ vw' vw₂ := by
  unfold aform
  rw [Prod.fst_sub, Prod.snd_sub, pOf_sub, sesq_sub_right hQ]
  have e : (fun x => ϖ x * ((vw₁.1 - vw₂.1) + (J : ℂ) • (vw₁.2 - vw₂.2)) x) =
      (fun x => ϖ x * (vw₁.1 + (J : ℂ) • vw₁.2) x) - fun x => ϖ x * (vw₂.1 + (J : ℂ) • vw₂.2) x := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, scaledInner_sub_right]
  ring

/-- The two parts of `pOf` on `Λ` make up its `ℓ²` norm. -/
lemma cubeNorm_sq_add (v w : Λ → ℂ) :
    cubeNorm Λ (reF (pOf Λ v w)) ^ 2 + cubeNorm Λ (imF (pOf Λ v w)) ^ 2 = cn Λ (pOf Λ v w) ^ 2 := by
  have hnn : ∀ (P : EdgeScalarField Site), 0 ≤ ∑ x ∈ Λ,
      (P x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then P x (some i) ^ 2 else 0) := fun P =>
    Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  rw [cubeNorm, cubeNorm, cn, Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Fintype.sum_option]
  have hn : ‖pOf Λ v w x none‖ ^ 2 = (reF (pOf Λ v w) x none) ^ 2 + (imF (pOf Λ v w) x none) ^ 2 := by
    rw [reF, imF, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : ∀ i, ‖pOf Λ v w x (some i)‖ ^ 2 =
      (if x + coordVec i ∈ Λ then reF (pOf Λ v w) x (some i) ^ 2 else 0) +
        (if x + coordVec i ∈ Λ then imF (pOf Λ v w) x (some i) ^ 2 else 0) := fun i => by
    split_ifs with h
    · rw [reF, imF, Complex.sq_norm, Complex.normSq_apply]
      ring
    · simp [pOf, h]
  rw [hn, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_add_distrib]
  ring

lemma scaledNorm_sq {r : ℝ} (hr : 0 < r) (φ : Λ → ℂ) : scaledNorm r φ ^ 2 = r ^ (-3 : ℤ) * ∑ x, ‖φ x‖ ^ 2 := by
  rw [scaledNorm, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le]
  norm_num

lemma scaledNorm_nonneg {r : ℝ} (hr : 0 < r) (φ : Λ → ℂ) : 0 ≤ scaledNorm r φ :=
  mul_nonneg (Real.rpow_nonneg hr.le _) (Real.sqrt_nonneg _)

lemma cn_nonneg (p : CField) : 0 ≤ cn Λ p := Real.sqrt_nonneg _

lemma tnorm_nonneg {r : ℝ} (hr : 0 < r) (J : ℝ) (vw : (Λ → ℂ) × (Λ → ℂ)) : 0 ≤ tnorm r J vw :=
  add_nonneg (scaledNorm_nonneg hr _)
    (mul_nonneg hr.le (mul_nonneg (Real.rpow_nonneg hr.le _) (cn_nonneg _)))

/-- `scaledInner r u (ϖ u)` for a real mass. -/
lemma scaledInner_mass {r : ℝ} (ϖ : Λ → ℂ) (hϖ : ∀ x, (ϖ x).im = 0) (u : Λ → ℂ) :
    scaledInner r u (fun x => ϖ x * u x) = ((r ^ (-3 : ℤ) * ∑ x, (ϖ x).re * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  unfold scaledInner
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ϖ x = ((ϖ x).re : ℂ) := Complex.ext rfl (by simp [hϖ x])
  rw [hx, Complex.ofReal_re, ← Complex.mul_conj', Complex.star_def]
  ring

/-- **Coercivity of the weak form.** -/
theorem re_aform_self_ge {b : EdgeScalarField Site → EdgeScalarField Site → ℝ} {cst r J : ℝ} {ζ : ℂ} {ϖ : Λ → ℂ}
    (hr : 0 < r) (hc : 0 < cst) (hζ : 0 < ζ.re) (hcoer : ∀ P, cst / 2 * cubeNorm Λ P ^ 2 ≤ b P P)
    (hϖ : ∀ x, (ϖ x).im = 0) (hϖ1 : ∀ x, 1 / 2 ≤ (ϖ x).re) (vw : (Λ → ℂ) × (Λ → ℂ)) :
    min (cst / 2) (ζ.re / 2) / 2 * tnorm r J vw ^ 2 ≤ (aform b r J ζ ϖ vw vw).re := by
  set p := pOf Λ vw.1 vw.2 with hp
  set u := vw.1 + (J : ℂ) • vw.2 with hu
  set m := min (cst / 2) (ζ.re / 2) with hm
  have hr3 : (0 : ℝ) < r ^ (-3 : ℤ) := zpow_pos hr _
  have hA : r ^ 2 * r ^ (-3 : ℤ) = r ^ (-3 : ℤ) * r ^ 2 := mul_comm _ _
  -- the form part
  have h1 : cst / 2 * (r ^ 2 * r ^ (-3 : ℤ)) * cn Λ p ^ 2 ≤
      (((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * sesq b p p).re := by
    rw [Complex.re_ofReal_mul, re_sesq_self, ← cubeNorm_sq_add]
    have := hcoer (reF p)
    have := hcoer (imF p)
    have hpos : 0 ≤ r ^ 2 * r ^ (-3 : ℤ) := by positivity
    nlinarith
  -- the mass part
  have h2 : ζ.re / 2 * scaledNorm r u ^ 2 ≤ (ζ * scaledInner r u (fun x => ϖ x * u x)).re := by
    rw [scaledInner_mass ϖ hϖ u, Complex.re_mul_ofReal, scaledNorm_sq hr]
    have : r ^ (-3 : ℤ) * ∑ x, ‖u x‖ ^ 2 / 2 ≤ r ^ (-3 : ℤ) * ∑ x, (ϖ x).re * ‖u x‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hr3.le
      have := hϖ1 x
      nlinarith [sq_nonneg ‖u x‖]
    have e : r ^ (-3 : ℤ) * ∑ x, ‖u x‖ ^ 2 / 2 = (r ^ (-3 : ℤ) * ∑ x, ‖u x‖ ^ 2) / 2 := by
      rw [← Finset.sum_div]
      ring
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_left this hζ.le]
  -- the test norm
  have hsq : (r * (r ^ (-(3 / 2 : ℝ)) * cn Λ p)) ^ 2 = r ^ 2 * r ^ (-3 : ℤ) * cn Λ p ^ 2 := by
    have e : (r ^ (-(3 / 2 : ℝ))) ^ 2 = r ^ (-3 : ℤ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    rw [mul_pow, mul_pow, e]
    ring
  have hre : (aform b r J ζ ϖ vw vw).re =
      (((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * sesq b p p).re + (ζ * scaledInner r u (fun x => ϖ x * u x)).re := by
    rw [aform, Complex.add_re]
  rw [hre]
  have hm1 : m ≤ cst / 2 := min_le_left _ _
  have hm2 : m ≤ ζ.re / 2 := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (by linarith) (by linarith)
  set A := scaledNorm r u with hAdef
  set Bn := r * (r ^ (-(3 / 2 : ℝ)) * cn Λ p) with hBdef
  have hAB : tnorm r J vw = A + Bn := rfl
  rw [hAB]
  have hB2 : Bn ^ 2 = r ^ 2 * r ^ (-3 : ℤ) * cn Λ p ^ 2 := hsq
  have hcnn : 0 ≤ r ^ 2 * r ^ (-3 : ℤ) * cn Λ p ^ 2 := by positivity
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
  have key : m / 2 * (A + Bn) ^ 2 ≤ m * (A ^ 2 + Bn ^ 2) := by nlinarith [sq_nonneg (A - Bn)]
  have k1 : m * Bn ^ 2 ≤ cst / 2 * (r ^ 2 * r ^ (-3 : ℤ)) * cn Λ p ^ 2 := by
    rw [hB2]
    nlinarith
  have k2 : m * A ^ 2 ≤ ζ.re / 2 * A ^ 2 := mul_le_mul_of_nonneg_right hm2 hA2
  linarith

/-- **The error estimate** from coercivity. -/
theorem tnorm_sub_le {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
    (hQ : ∀ p, Q p = B p p) {cst r J ε : ℝ} {ζ : ℂ} {ϖ : Λ → ℂ}
    (hr : 0 < r) (hc : 0 < cst) (hζ : 0 < ζ.re) (hε : 0 ≤ ε) (hcoer : ∀ P, cst / 2 * cubeNorm Λ P ^ 2 ≤ polarize Q P P)
    (hϖ : ∀ x, (ϖ x).im = 0) (hϖ1 : ∀ x, 1 / 2 ≤ (ϖ x).re) (S : (Λ → ℂ) × (Λ → ℂ) → ℂ)
    {vw vwa : (Λ → ℂ) × (Λ → ℂ)} (heq : ∀ vw', aform (polarize Q) r J ζ ϖ vw' vw = S vw')
    (hres : ∀ vw', ‖aform (polarize Q) r J ζ ϖ vw' vwa - S vw'‖ ≤ ε * tnorm r J vw') :
    tnorm r J (vw - vwa) ≤ 2 * ε / min (cst / 2) (ζ.re / 2) := by
  set e := vw - vwa with he
  set m := min (cst / 2) (ζ.re / 2) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hco := re_aform_self_ge (J := J) hr hc hζ hcoer hϖ hϖ1 e
  have hsplit : aform (polarize Q) r J ζ ϖ e e = -(aform (polarize Q) r J ζ ϖ e vwa - S e) := by
    rw [he, aform_sub_right hQ, ← he, heq]
    ring
  have hup : (aform (polarize Q) r J ζ ϖ e e).re ≤ ε * tnorm r J e := by
    rw [hsplit, Complex.neg_re]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hres e))
  have ht0 := tnorm_nonneg hr J e
  rw [le_div_iff₀ hm0]
  rcases ht0.lt_or_eq with hpos | hzero
  · have : m / 2 * tnorm r J e ^ 2 ≤ ε * tnorm r J e := hco.trans hup
    have h2 : m / 2 * tnorm r J e ≤ ε := by
      rw [sq, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this hpos
    linarith
  · rw [← hzero, zero_mul]
    linarith

lemma scaledNorm_le_tnorm {r : ℝ} (hr : 0 < r) (J : ℝ) (vw : (Λ → ℂ) × (Λ → ℂ)) :
    scaledNorm r (vw.1 + (J : ℂ) • vw.2) ≤ tnorm r J vw :=
  le_add_of_nonneg_right (mul_nonneg hr.le (mul_nonneg (Real.rpow_nonneg hr.le _) (cn_nonneg _)))

end QD.PHomresp
