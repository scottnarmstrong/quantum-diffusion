module

public import QD.Lib.BranchRegularity.Limit
public import QD.Defs.M4.Setting
public import QD.Lib.Semicircle
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Persistence: the branch at a limit of times at which the bounds hold

Proposition 8.11, Definition 8.10 (Lemma 5.3 ). Along a sequence of times
`q_k → t` and inputs `H_k → H` at which the trace fields are on the branch with `‖G_{xx}‖ ≤ R²`, `Im g ≥ R⁻²` and (at `η = 0`)
`‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`, a subsequence of the trace fields converges to a trace field on the branch at `(H, t)`, and the resolvents
converge. The walk kernel `K_s = (λ - sS)⁻¹` is defined and continuous in `s` because `|λ - 1/2| > 1/2` (`|m| < 1` for `η > 0`,
`|m| = 1` and `|E| < 2` for `η = 0`).
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- `λ - sS` is invertible when `|λ - 1/2| > 1/2`, for `S = (1 + B)/2`, `‖B‖ ≤ 1`, `0 ≤ s ≤ 1`. -/
lemma isUnit_lam_sub {S B : Matrix σ σ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {lam : ℂ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 1 / 2 < ‖lam - 1 / 2‖) : IsUnit (lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S) := by
  have eS' : lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S = (lam - (s : ℂ) * 2⁻¹) • (1 : Matrix σ σ ℂ) -
      ((s : ℂ) * 2⁻¹) • B := by
    rw [hSB]; module
  have hsB : ‖((s : ℂ) * 2⁻¹) • B‖ ≤ s / 2 := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, norm_inv, Complex.norm_ofNat]
    nlinarith
  have hfar : s / 2 < ‖lam - (s : ℂ) * 2⁻¹‖ := by
    have e : lam - (s : ℂ) * 2⁻¹ = (lam - 1 / 2) + (((1 - s) / 2 : ℝ) : ℂ) := by push_cast; ring
    have := norm_sub_norm_le (lam - 1 / 2) (-(((1 - s) / 2 : ℝ) : ℂ))
    rw [sub_neg_eq_add, ← e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
    linarith
  rw [eS']
  exact (QD.Lib.Walk.isUnit_and_norm_inv_le hsB hfar).1

/-- The parameter `λ = m⁻²` satisfies `|λ - 1/2| > 1/2` when `|m| < 1`. -/
lemma lam_far_of_norm_lt {m : ℂ} (hm0 : m ≠ 0) (hm : ‖m‖ < 1) : 1 / 2 < ‖(m * m)⁻¹ - 1 / 2‖ := by
  have h1 : 1 < ‖(m * m)⁻¹‖ := by
    rw [norm_inv, norm_mul]
    have hp : 0 < ‖m‖ := norm_pos_iff.2 hm0
    rw [lt_inv_comm₀ one_pos (by positivity), inv_one]
    nlinarith
  have := norm_sub_norm_le (m * m)⁻¹ (1 / 2)
  rw [norm_div, norm_one, Complex.norm_ofNat] at this
  linarith

/-- The walk kernel is continuous in the time where it is defined. -/
lemma continuousAt_walkKernel {S : Matrix σ σ ℂ} {lam : ℂ} {t : ℝ}
    (h : IsUnit (lam • (1 : Matrix σ σ ℂ) - (t : ℂ) • S)) :
    ContinuousAt (fun s : ℝ => (lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S)⁻¹) t := by
  have h1 : ContinuousAt Ring.inverse (lam • (1 : Matrix σ σ ℂ) - (t : ℂ) • S) := by
    obtain ⟨u, hu⟩ := h
    rw [← hu]
    exact (contDiffAt_ringInverse ℂ (n := 1) u).continuousAt
  have e : (fun s : ℝ => (lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S)⁻¹) =
      Ring.inverse ∘ fun s : ℝ => lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S := by
    funext s; simp only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_apply]
  rw [e]
  refine ContinuousAt.comp (g := Ring.inverse) h1 ?_
  exact (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)).continuousAt

omit [Fintype σ] [DecidableEq σ] in
lemma continuous_twoRes : Continuous fun G : Matrix (σ × Fin M) (σ × Fin M) ℂ => twoRes G G := by
  unfold twoRes
  refine continuous_pi fun x => continuous_pi fun y => ?_
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
  fun_prop

omit [Fintype σ] [DecidableEq σ] in
lemma continuous_block (x y : σ) : Continuous fun G : Matrix (σ × Fin M) (σ × Fin M) ℂ => block G x y := by
  unfold block
  exact continuous_pi fun a => continuous_pi fun b => (continuous_apply _).comp (continuous_apply _)

lemma continuous_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun A : Matrix n n ℂ => matOpNorm A := by
  have e : (fun A : Matrix n n ℂ => matOpNorm A) = fun A => ‖A‖ := funext matOpNorm_eq_norm
  rw [e]
  exact continuous_norm

/-- The facts on the walk matrix used here: `S = (1 + B)/2`, `‖B‖ ≤ 1`, nonnegative entries, positive diagonal. -/
lemma walk_facts {c : Cond} {Λ : Finset (Fin 3 → ℤ)} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    ∃ B : Matrix Λ Λ ℂ, cplx (walkMatrix c Λ) = (2⁻¹ : ℂ) • (1 + B) ∧ ‖B‖ ≤ 1 ∧
      (∀ x y, 0 ≤ walkMatrix c Λ x y) ∧ ∀ x, 0 < walkMatrix c Λ x x := by
  obtain ⟨B, hSB, hB, -⟩ := QD.Lib.Walk.walkMatrix_facts hc hdeg
  exact ⟨B, hSB, hB, QD.Lib.Walk.walkMatrix_nonneg hc hdeg, fun x =>
    lt_of_lt_of_le (by norm_num) (QD.Lib.Walk.half_le_walkMatrix_diag hc hdeg x)⟩

/-- **The branch at a limit.** -/
theorem exists_branch_limit {c : Cond} {Λ : Finset (Fin 3 → ℤ)} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4)
    (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t)) (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1)
    {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H))
    (hHerm : H.IsHermitian) {gn : ℕ → Λ → ℂ}
    (hbr : ∀ k, M4.IsStabilityBranch (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k))
    (hblock : ∀ k x, matOpNorm (block (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k)) x x) ≤ R ^ 2)
    (him : ∀ k x, (R ^ 2)⁻¹ ≤ (gn k x).im)
    (hX : η = 0 → ∀ k, matOpNorm (twoRes (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k))
        (shiftedResolvent (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ (gn k)) -
        walkKernel (walkMatrix c Λ) (q k) (mscBoundary E) (mscBoundary E)) ≤ ε₂ * heightLength (1 - q k) η ^ 2) :
    ∃ g : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => gn (φ k)) atTop (𝓝 g) ∧
        Tendsto (fun k => shiftedResolvent (Hn (φ k)) (walkMatrix c Λ) (q (φ k)) ⟨E, η⟩ (gn (φ k))) atTop
          (𝓝 (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ g)) := by
  set S := walkMatrix c Λ with hS
  set z : ℂ := ⟨E, η⟩ with hz
  obtain ⟨B, hSB, hB, hSnn, hdiag⟩ := walk_facts (Λ := Λ) hc hdeg
  -- the solutions along the sequence
  have hsol : ∀ k, SolvesShifted (Hn k) S (q k) z (gn k) := by
    intro k
    rcases hbr k with h | ⟨h0, h⟩
    · exact h.2.1
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
      have := h.2.1
      rwa [e] at this
  -- the trace fields are bounded
  have hbd : ∀ k, gn k ∈ Metric.closedBall (0 : Λ → ℂ) (R ^ 2) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [(hsol k).2 x]
    exact (norm_siteTrace_le hM _ x).trans (hblock k x)
  obtain ⟨g, -, φ, hφ, hgφ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have hgφ' : Tendsto (fun k => gn (φ k)) atTop (𝓝 g) := hgφ
  have himg : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im := by
    intro x
    have ht : Tendsto (fun k => (gn (φ k) x).im) atTop (𝓝 (g x).im) :=
      (Complex.continuous_im.tendsto _).comp (((continuous_apply x).tendsto g).comp hgφ')
    exact ge_of_tendsto' ht fun k => him (φ k) x
  have hqφ : Tendsto (fun k => q (φ k)) atTop (𝓝 t) := hq.comp hφ.tendsto_atTop
  have hHφ : Tendsto (fun k => Hn (φ k)) atTop (𝓝 H) := hH.comp hφ.tendsto_atTop
  have ht01 : 0 ≤ t ∧ t ≤ 1 :=
    ⟨ge_of_tendsto' hq fun k => (hq01 k).1, le_of_tendsto' hq fun k => (hq01 k).2⟩
  have hRpos : 0 < (R ^ 2)⁻¹ := by positivity
  -- positivity of `Im g` and the invertibility at the limit
  have himpos : ∀ x, 0 < (g x).im := fun x => hRpos.trans_le (himg x)
  have hw : ∀ x, 0 < z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x := by
    intro x
    have hSg := walk_im_pos hSnn hdiag himpos x
    rcases hη.eq_or_lt with h0 | hpos
    · have ht : t < 1 := ht1 h0.symm
      have : z.im = 0 := by simp [hz, ← h0]
      rw [this, zero_add]
      exact mul_pos (by linarith) hSg
    · have : z.im = η := by simp [hz]
      rw [this]
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (by linarith [ht01.2]) hSg.le)
  have hunit : IsUnit (shiftedArg H S t z g) := QD.Lib.Resolvent.isUnit_arg hHerm t z g hw
  obtain ⟨hsolg, hG⟩ := solvesShifted_of_tendsto hHφ hqφ hgφ' (fun k => hsol (φ k)) hunit
  refine ⟨g, ?_, himg, φ, hφ, hgφ', hG⟩
  rcases hη.eq_or_lt with h0 | hpos
  · -- the positive branch, with the bound of the evolution at the limit
    right
    have hzim : z.im = 0 := by simp [hz, ← h0]
    have hzE : z = (E : ℂ) := Complex.ext (by simp [hz]) (by simp [hz, ← h0])
    refine ⟨hzim, ?_⟩
    have hzre : z.re = E := by simp [hz]
    rw [hzre]
    have ht : t < 1 := ht1 h0.symm
    have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
    have hK : ContinuousAt (fun s : ℝ => walkKernel S s (mscBoundary E) (mscBoundary E)) t :=
      continuousAt_walkKernel (isUnit_lam_sub hSB hB ht01.1 ht01.2 hlam')
    have hL : Tendsto (fun k => matOpNorm (twoRes (shiftedResolvent (Hn (φ k)) S (q (φ k)) z (gn (φ k)))
        (shiftedResolvent (Hn (φ k)) S (q (φ k)) z (gn (φ k))) -
        walkKernel S (q (φ k)) (mscBoundary E) (mscBoundary E))) atTop
        (𝓝 (matOpNorm (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) -
          walkKernel S t (mscBoundary E) (mscBoundary E)))) := by
      refine (continuous_matOpNorm.tendsto _).comp ?_
      exact ((continuous_twoRes.tendsto _).comp hG).sub (hK.tendsto.comp hqφ)
    have hhc : ContinuousAt (fun s : ℝ => ε₂ * heightLength (1 - s) η ^ 2) t := by
      unfold heightLength
      refine continuousAt_const.mul (ContinuousAt.pow ?_ 2)
      refine ContinuousAt.rpow_const ((continuousAt_const.sub continuousAt_id).add continuousAt_const) ?_
      left; rw [← h0]; linarith
    have hle := le_of_tendsto_of_tendsto' hL (hhc.tendsto.comp hqφ) fun k => hX h0.symm (φ k)
    rw [← h0] at hle
    rw [hzE] at hsolg hle
    exact isPositiveBranch_of_near hSB hB hSnn hdiag ht01.1 ht hE hδ hlam hε hsolg himpos hle
  · left
    exact ⟨by simp [hz, hpos], hsolg, fun x => (himpos x).le⟩

end QD.Lib.BranchRegularity
