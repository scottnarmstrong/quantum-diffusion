module

public import QD.Proofs.Persist.NetRatio
public import QD.Defs.M3.Columns
public import QD.Proofs.Persist.QuadForm

/-!
# Persistence: the fourth-power and column tests from the net points to all unit vectors

Proposition 8.11 (Step 4: "`(∑ₓ (S Im g_{s₀})ₓ p^{(k)}ₓ/(h²U(ψ)))^{1/2}` and `(∑ₓ pₓ²/𝗐)^{1/4}` are
seminorms in `u` divided by `‖u‖` [...] Passing from the nets to all unit vectors multiplies these bounds by `(10/9)⁴` for the
fourth-power test and `(10/9)²` for the column test"). `QD.Persist.net_ratio` for the seminorms `(∑ₓ ‖G_{xx₀}ψ‖⁴)^{1/4}` and
`(∑ₓ Wₓ ‖G_{xx₀}ψ‖²)^{1/2}` (`Wₓ ≥ 0`), built by clause (e) of `M2NetsClaim`. The form `U` is `U(ψ)` (continuation, and the column
test)
or `1` (the fourth-power test with jumps, whose threshold does not contain `U(ψ)`).
-/

public section

open Matrix
open scoped ComplexOrder

namespace QD.Persist

variable {M : ℕ} {σ : Type} [Fintype σ]

/-- `u ↦ c (B u)` as a linear map of `ℂ^M`. -/
noncomputable def colLin (B : Matrix (Fin M) (Fin M) ℂ) (c : ℂ) :
    EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) where
  toFun u := WithLp.toLp 2 (c • (B *ᵥ u.ofLp))
  map_add' u v := by
    simp only [WithLp.ofLp_add, mulVec_add, smul_add, WithLp.toLp_add]
  map_smul' a u := by
    simp only [WithLp.ofLp_smul, mulVec_smul, smul_comm c a, RingHom.id_apply, WithLp.toLp_smul]

lemma norm_sq_toLp (v : Fin M → ℂ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin M))‖ ^ 2 = M3.euclidNormSq v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rfl

lemma norm_sq_colLin (B : Matrix (Fin M) (Fin M) ℂ) (c : ℂ) (u : EuclideanSpace ℂ (Fin M)) :
    ‖colLin B c u‖ ^ 2 = ‖c‖ ^ 2 * M3.euclidNormSq (B *ᵥ u.ofLp) := by
  change ‖(WithLp.toLp 2 (c • (B *ᵥ u.ofLp)) : EuclideanSpace ℂ (Fin M))‖ ^ 2 = _
  rw [norm_sq_toLp]
  unfold M3.euclidNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma sum_norm_sq_ofLp (ψ : EuclideanSpace ℂ (Fin M)) : ∑ i, ‖ψ.ofLp i‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- The hypotheses of `QD.Persist.net_ratio` on `U` for `U(ψ) = Re ⟨ψ, Aψ⟩`, `R⁻¹ ≤ A ≤ R`. -/
lemma quad_net_hyps {A : Matrix (Fin M) (Fin M) ℂ} {R : ℝ} (hR : 0 < R)
    (hlo : (A - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (hhi : (((R : ℝ) : ℂ) • 1 - A).PosSemidef) :
    (∀ ψ : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → R⁻¹ ≤ quadRe A ψ.ofLp) ∧
    (∀ ψ : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → quadRe A ψ.ofLp ≤ R) ∧
    ∀ ψ w : EuclideanSpace ℂ (Fin M), ‖ψ‖ = 1 → ‖w‖ = 1 → ‖ψ - w‖ ≤ 1 →
      quadRe A w.ofLp - quadRe A ψ.ofLp ≤ 3 * R * ‖ψ - w‖ := by
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_, fun ψ w hψ hw hd => ?_⟩
  · have h := (quadRe_bounds hlo hhi ψ.ofLp).1
    rwa [sum_norm_sq_ofLp, hψ, one_pow, mul_one] at h
  · have h := (quadRe_bounds hlo hhi ψ.ofLp).2
    rwa [sum_norm_sq_ofLp, hψ, one_pow, mul_one] at h
  · have hv : ∑ i, ‖ψ.ofLp i‖ ^ 2 = 1 := by rw [sum_norm_sq_ofLp, hψ, one_pow]
    have hδ : ∑ i, ‖(w - ψ).ofLp i‖ ^ 2 = ‖ψ - w‖ ^ 2 := by rw [sum_norm_sq_ofLp, norm_sub_rev]
    have h := quadRe_add_le hlo hhi hR hv hδ (norm_nonneg _) hd
    rw [WithLp.ofLp_sub, add_sub_cancel] at h
    linarith

/-- **The fourth-power test from the net points.** -/
theorem net_fourth (hnets : QD.M2NetsClaim.Stmt) {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N)
    {U : EuclideanSpace ℂ (Fin M) → ℝ} (hUlo : ∀ ψ, ‖ψ‖ = 1 → R⁻¹ ≤ U ψ) (hUhi : ∀ ψ, ‖ψ‖ = 1 → U ψ ≤ R)
    (hUdiff : ∀ ψ w, ‖ψ‖ = 1 → ‖w‖ = 1 → ‖ψ - w‖ ≤ 1 → U w - U ψ ≤ 3 * R * ‖ψ - w‖)
    (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ) {c : ℝ} (hc : 0 ≤ c)
    (hnet : ∀ w ∈ N, ∑ x, M3.columnWeight G x₀ w.ofLp x ^ 2 ≤ c * U w ^ 2) :
    ∀ ψ, ‖ψ‖ = 1 → ∑ x, M3.columnWeight G x₀ ψ.ofLp x ^ 2 ≤ (10 / 9) ^ 4 * c * U ψ ^ 2 := by
  obtain ⟨⟨p, hp⟩, -⟩ := (hnets M ε hε0 (by nlinarith)).2 N hN |>.2.2.2 σ (fun _ => EuclideanSpace ℂ (Fin M))
    (fun x => colLin (block G x x₀) 1)
  have hp4 : ∀ u, p u ^ 4 = ∑ x, M3.columnWeight G x₀ u.ofLp x ^ 2 := by
    intro u
    have h0 : 0 ≤ ∑ x, ‖colLin (block G x x₀) 1 u‖ ^ 4 := Finset.sum_nonneg fun x _ => by positivity
    rw [hp u, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm_sq_colLin, norm_one, one_pow, one_mul]
    rfl
  have hU0 : ∀ w, ‖w‖ = 1 → 0 ≤ U w := fun w hw => (inv_nonneg.2 (by linarith)).trans (hUlo w hw)
  have hQ : ∀ w ∈ N, p w ^ 2 ≤ √c * U w := by
    intro w hw
    have h := hnet w hw
    rw [← hp4] at h
    have hU := hU0 w (hN.1 w hw)
    have : (p w ^ 2) ^ 2 ≤ (√c * U w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, ← pow_mul]
      exact h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  intro ψ hψ
  have h := net_ratio hnets hR hε0 hε hN p hUlo hUhi hUdiff (Real.sqrt_nonneg c) hQ ψ hψ
  rw [← hp4]
  have hU := hU0 ψ hψ
  have := pow_le_pow_left₀ (by positivity) h 2
  calc p ψ ^ 4 = (p ψ ^ 2) ^ 2 := by ring
    _ ≤ ((10 / 9) ^ 2 * √c * U ψ) ^ 2 := this
    _ = (10 / 9) ^ 4 * c * U ψ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc]
      ring

/-- **The column test from the net points**, for nonnegative weights `W`. -/
theorem net_column (hnets : QD.M2NetsClaim.Stmt) {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N)
    {U : EuclideanSpace ℂ (Fin M) → ℝ} (hUlo : ∀ ψ, ‖ψ‖ = 1 → R⁻¹ ≤ U ψ) (hUhi : ∀ ψ, ‖ψ‖ = 1 → U ψ ≤ R)
    (hUdiff : ∀ ψ w, ‖ψ‖ = 1 → ‖w‖ = 1 → ‖ψ - w‖ ≤ 1 → U w - U ψ ≤ 3 * R * ‖ψ - w‖)
    (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ) {Wt : σ → ℝ} (hW : ∀ x, 0 ≤ Wt x) {c : ℝ} (hc : 0 ≤ c)
    (hnet : ∀ w ∈ N, ∑ x, Wt x * M3.columnWeight G x₀ w.ofLp x ≤ c * U w) :
    ∀ ψ, ‖ψ‖ = 1 → ∑ x, Wt x * M3.columnWeight G x₀ ψ.ofLp x ≤ (10 / 9) ^ 2 * c * U ψ := by
  obtain ⟨-, ⟨p, hp⟩⟩ := (hnets M ε hε0 (by nlinarith)).2 N hN |>.2.2.2 σ (fun _ => EuclideanSpace ℂ (Fin M))
    (fun x => colLin (block G x x₀) ((√(Wt x) : ℝ) : ℂ))
  have hp2 : ∀ u, p u ^ 2 = ∑ x, Wt x * M3.columnWeight G x₀ u.ofLp x := by
    intro u
    rw [hp u, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_sq_colLin, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hW x)]
    rfl
  intro ψ hψ
  rw [← hp2]
  exact net_ratio hnets hR hε0 hε hN p hUlo hUhi hUdiff hc (fun w hw => by rw [hp2]; exact hnet w hw) ψ hψ

end QD.Persist
