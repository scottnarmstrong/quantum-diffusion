module

public import QD.Proofs.Tails.Column
public import QD.Defs.Setting.Boundary
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Proposition 20.1, Step 3: the multiplier `𝗆_q = e^{iq·x/r}` and its variation in `q`

`𝗆_q` acts by `e^{iq·x/r}` on the fibre at `x` and has norm at most one. For a filtered column `v = T e_{y₀,o'}`,
`‖(𝗆_q - 𝗆_{q'}) v‖ ≤ ρ ‖v‖ + 2 (∑_{x ∈ S} ‖T_{xy₀}‖²_HS)^{1/2}` when `|q - q'| |x|/r ≤ ρ` off the set `S`
(proof of Proposition 20.1: "for `q` we estimate the variation on a filtered column").
-/

@[expose] public section

open scoped InnerProductSpace

namespace QD.Tails

variable {M : ℕ}

/-- The phase `e^{iq·u/r}` of the multiplier. -/
noncomputable def qPhase (q : R3) (r : ℝ) (u : Site) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ q (r⁻¹ • Site.toE u) : ℂ))

lemma norm_qPhase (q : R3) (r : ℝ) (u : Site) : ‖qPhase q r u‖ = 1 := by
  rw [qPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma qPhase_bdd (q : R3) (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖qPhase q r x‖ ≤ C :=
  ⟨1, zero_le_one, fun x => (norm_qPhase q r x).le⟩

lemma phaseMultiplier_eq (q : R3) (r : ℝ) (v : Hil M) :
    phaseMultiplier M q r v = siteMulLin (qPhase q r) (fun x => (norm_qPhase q r x).le) v := by
  have h := qPhase_bdd q r
  change siteMultiplier M (qPhase q r) v = _
  rw [siteMultiplier, dite_eq_left h, LinearMap.mkContinuous_apply]
  rfl

lemma phaseMultiplier_apply (q : R3) (r : ℝ) (v : Hil M) (a : Site × Fin M) :
    (phaseMultiplier M q r v : Site × Fin M → ℂ) a = qPhase q r a.1 * (v : Site × Fin M → ℂ) a := by
  rw [phaseMultiplier_eq]
  rfl

/-- The multiplier has norm at most one. -/
lemma norm_phaseMultiplier_le (q : R3) (r : ℝ) : ‖phaseMultiplier M q r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [phaseMultiplier_eq]
  exact norm_siteMulLin_le _ _ zero_le_one v

/-- Parseval in `ℓ²(ℤ³ × Fin M)`. -/
lemma hasSum_norm_sq (v : Hil M) : HasSum (fun a : Site × Fin M => ‖(v : Site × Fin M → ℂ) a‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

/-- The change of the phase with the frequency. -/
lemma norm_qPhase_sub_le (q q' : R3) {r : ℝ} (hr : 0 < r) (u : Site) :
    ‖qPhase q r u - qPhase q' r u‖ ≤ ‖q - q'‖ * ‖Site.toE u‖ / r := by
  have e : qPhase q r u - qPhase q' r u =
      qPhase q' r u * (Complex.exp (Complex.I * ((inner ℝ (q - q') (r⁻¹ • Site.toE u) : ℝ) : ℂ)) - 1) := by
    unfold qPhase
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_left]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_qPhase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hr]
  calc r⁻¹ * |inner ℝ (q - q') (Site.toE u)| ≤ r⁻¹ * (‖q - q'‖ * ‖Site.toE u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = ‖q - q'‖ * ‖Site.toE u‖ / r := by ring

/-- **The variation in `q` on a filtered column.** -/
lemma norm_phaseMultiplier_sub_apply_le (q q' : R3) {r : ℝ} (hr : 0 < r) (T : Hil M →L[ℂ] Hil M) (y₀ : Site)
    (o' : Fin M) (S : Set Site) [DecidablePred (· ∈ S)] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x, x ∉ S → ‖q - q'‖ * ‖Site.toE x‖ / r ≤ ρ) :
    ‖(phaseMultiplier M q r - phaseMultiplier M q' r) (T (basisVec y₀ o'))‖ ≤
      ρ * ‖T (basisVec y₀ o')‖ + 2 * √(∑' x, if x ∈ S then hsNorm (siteBlock M T x y₀) ^ 2 else 0) := by
  set v := T (basisVec y₀ o') with hv
  set w := (phaseMultiplier M q r - phaseMultiplier M q' r) v with hw
  have hwa : ∀ a : Site × Fin M, (w : Site × Fin M → ℂ) a = (qPhase q r a.1 - qPhase q' r a.1) * (v : _ → ℂ) a := by
    intro a
    rw [hw, sub_apply, lp.coeFn_sub, Pi.sub_apply, phaseMultiplier_apply, phaseMultiplier_apply,
      sub_mul]
  set f : Site × Fin M → ℝ := fun a => if a.1 ∈ S then ‖(v : Site × Fin M → ℂ) a‖ ^ 2 else 0 with hf
  have hv2 := hasSum_norm_sq v
  have hf0 : ∀ a, 0 ≤ f a := fun a => by rw [hf]; dsimp only; split_ifs <;> positivity
  have hfle : ∀ a, f a ≤ ‖(v : Site × Fin M → ℂ) a‖ ^ 2 := fun a => by
    rw [hf]; dsimp only; split_ifs
    · exact le_rfl
    · positivity
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfle hv2.summable
  -- pointwise bound
  have hpt : ∀ a, ‖(w : Site × Fin M → ℂ) a‖ ^ 2 ≤ ρ ^ 2 * ‖(v : Site × Fin M → ℂ) a‖ ^ 2 + 4 * f a := by
    intro a
    rw [hwa, norm_mul, mul_pow]
    by_cases ha : a.1 ∈ S
    · have h2 : ‖qPhase q r a.1 - qPhase q' r a.1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_qPhase, norm_qPhase]; norm_num)
      rw [hf]
      dsimp only
      rw [ite_eq_left ha]
      have : ‖qPhase q r a.1 - qPhase q' r a.1‖ ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 2
        norm_num at this
        exact this
      nlinarith [sq_nonneg ρ, sq_nonneg ‖(v : Site × Fin M → ℂ) a‖]
    · have h1 : ‖qPhase q r a.1 - qPhase q' r a.1‖ ≤ ρ := (norm_qPhase_sub_le q q' hr a.1).trans (hρ a.1 ha)
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [hf0 a, sq_nonneg ‖(v : Site × Fin M → ℂ) a‖]
  have hw2 := hasSum_norm_sq w
  have hsum : ‖w‖ ^ 2 ≤ ρ ^ 2 * ‖v‖ ^ 2 + 4 * ∑' a, f a := by
    have hr' : HasSum (fun a => ρ ^ 2 * ‖(v : Site × Fin M → ℂ) a‖ ^ 2 + 4 * f a) (ρ ^ 2 * ‖v‖ ^ 2 + 4 * ∑' a, f a) :=
      (hv2.mul_left _).add (hfs.hasSum.mul_left 4)
    exact hasSum_le hpt hw2 hr'
  -- the sum over the set `S` by sites
  have hfx : ∑' a, f a ≤ ∑' x, if x ∈ S then hsNorm (siteBlock M T x y₀) ^ 2 else 0 := by
    have h1 := hfs.hasSum.prod_fiberwise (fun x => hasSum_fintype fun o => f (x, o))
    rw [← h1.tsum_eq]
    have hcol := (column_summable T y₀).1
    have hs2 : Summable fun x : Site => if x ∈ S then hsNorm (siteBlock M T x y₀) ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
        (fun x => by split_ifs; exacts [le_rfl, sq_nonneg _]) hcol
    refine h1.summable.tsum_le_tsum (fun x => ?_) hs2
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, QD.Lib.ColumnParseval.hsNorm_siteBlock_sq]
      refine Finset.sum_le_sum fun o _ => ?_
      rw [hf]
      dsimp only
      rw [ite_eq_left hx, hv, ← QD.Lib.ColumnParseval.inner_basisVec_left]
      exact Finset.single_le_sum (f := fun o'' => ‖⟪basisVec x o, T (basisVec y₀ o'')⟫_ℂ‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ o')
    · rw [ite_eq_right hx]
      refine le_of_eq (Finset.sum_eq_zero fun o _ => ?_)
      rw [hf]
      dsimp only
      rw [ite_eq_right hx]
  set X := ∑' x, if x ∈ S then hsNorm (siteBlock M T x y₀) ^ 2 else 0 with hX
  have hX0 : 0 ≤ X := tsum_nonneg fun x => by split_ifs <;> positivity
  have h3 : ‖w‖ ^ 2 ≤ (ρ * ‖v‖ + 2 * √X) ^ 2 := by
    have hs := Real.sq_sqrt hX0
    nlinarith [hsum, hfx, Real.sqrt_nonneg X, norm_nonneg v, mul_nonneg hρ0 (norm_nonneg v)]
  exact le_of_sq_le_sq (by simpa using h3) (by positivity)

end QD.Tails
