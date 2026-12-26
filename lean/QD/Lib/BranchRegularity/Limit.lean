module

public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.Resolvent

/-!
# Persistence: limits of solutions of the shifted equation stay on the branch

Proposition 8.11, Definition 8.10, with the argument of Lemma 5.3 ("At an
endpoint of the continuation, every limit point solves (5.1), since the same lower bound keeps the inverse defined. The
second inequality passes to the limit"). The shifted resolvent is continuous in `(H', s, g)` where the matrix is invertible; a limit
of solutions whose imaginary parts stay bounded below solves the equation at the limit; at a real energy the conditions of the
evolution with `ε₂` small keep the Jacobian invertible (`QD.Lib.BranchRegularity.isUnit_one_sub_of_near`), so the limit is the positive branch.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- `matOpNorm` is the Euclidean operator norm. -/
lemma matOpNorm_eq_norm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ :=
  (Matrix.cstar_norm_def A).symm

lemma continuous_shiftedArg (S : Matrix σ σ ℝ) (z : ℂ) :
    Continuous fun q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ) => shiftedArg q.1 S q.2.1 z q.2.2 := by
  have h : Continuous fun q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ) =>
      (orbDiag (cplx S *ᵥ q.2.2) : Matrix (σ × Fin M) (σ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun y _ => continuous_const.mul ((continuous_apply y).comp
      (continuous_snd.comp continuous_snd))
  unfold shiftedArg
  exact (continuous_fst.sub continuous_const).sub
    ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.comp continuous_snd))).smul h)

lemma continuousAt_shiftedResolvent {S : Matrix σ σ ℝ} {z : ℂ} {q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ)}
    (h : IsUnit (shiftedArg q.1 S q.2.1 z q.2.2)) :
    ContinuousAt (fun q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ) => shiftedResolvent q.1 S q.2.1 z q.2.2) q := by
  have h1 : ContinuousAt Ring.inverse (shiftedArg q.1 S q.2.1 z q.2.2) := by
    obtain ⟨u, hu⟩ := h
    rw [← hu]
    exact (contDiffAt_ringInverse ℂ (n := 1) u).continuousAt
  have e : (fun q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ) => shiftedResolvent q.1 S q.2.1 z q.2.2) =
      Ring.inverse ∘ fun q : Matrix (σ × Fin M) (σ × Fin M) ℂ × ℝ × (σ → ℂ) => shiftedArg q.1 S q.2.1 z q.2.2 := by
    funext q; simp only [shiftedResolvent, Matrix.nonsing_inv_eq_ringInverse, Function.comp_apply]
  rw [e]
  exact ContinuousAt.comp (g := Ring.inverse) h1 (continuous_shiftedArg S z).continuousAt

/-- **Limits of solutions solve the equation**, where the limit matrix is invertible; the resolvents converge. -/
lemma solvesShifted_of_tendsto {S : Matrix σ σ ℝ} {z : ℂ} {Hn : ℕ → Matrix (σ × Fin M) (σ × Fin M) ℂ} {u : ℕ → ℝ}
    {gn : ℕ → σ → ℂ} {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} {t : ℝ} {g : σ → ℂ} (hH : Tendsto Hn atTop (𝓝 H))
    (hu : Tendsto u atTop (𝓝 t)) (hg : Tendsto gn atTop (𝓝 g)) (hsol : ∀ k, SolvesShifted (Hn k) S (u k) z (gn k))
    (hunit : IsUnit (shiftedArg H S t z g)) :
    SolvesShifted H S t z g ∧
      Tendsto (fun k => shiftedResolvent (Hn k) S (u k) z (gn k)) atTop (𝓝 (shiftedResolvent H S t z g)) := by
  have hq : Tendsto (fun k => (Hn k, u k, gn k)) atTop (𝓝 (H, t, g)) := hH.prodMk_nhds (hu.prodMk_nhds hg)
  have hG : Tendsto (fun k => shiftedResolvent (Hn k) S (u k) z (gn k)) atTop (𝓝 (shiftedResolvent H S t z g)) := by
    have hc := continuousAt_shiftedResolvent (S := S) (z := z) (q := (H, t, g)) hunit
    have := hc.tendsto.comp hq
    exact this
  refine ⟨⟨hunit, fun x => ?_⟩, hG⟩
  have hc : Continuous fun Z : Matrix (σ × Fin M) (σ × Fin M) ℂ => siteTrace Z x := by
    unfold siteTrace
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_apply _).comp (continuous_apply _))
  have h1 : Tendsto (fun k => gn k x) atTop (𝓝 (siteTrace (shiftedResolvent H S t z g) x)) := by
    have e : (fun k => gn k x) = fun k => siteTrace (shiftedResolvent (Hn k) S (u k) z (gn k)) x :=
      funext fun k => (hsol k).2 x
    rw [e]
    exact (hc.tendsto _).comp hG
  exact tendsto_nhds_unique ((continuous_apply x).continuousAt.tendsto.comp hg) h1

omit [Fintype σ] [DecidableEq σ] in
/-- The trace at a site is bounded by the operator norm of the diagonal block. -/
lemma norm_siteTrace_le (hM : 0 < M) (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ‖siteTrace Z x‖ ≤ matOpNorm (block Z x x) := by
  rw [matOpNorm_eq_norm]
  unfold siteTrace
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [inv_mul_le_iff₀ hM']
  calc ‖∑ a : Fin M, Z (x, a) (x, a)‖ ≤ ∑ a : Fin M, ‖Z (x, a) (x, a)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin M, ‖block Z x x‖ := Finset.sum_le_sum fun a _ =>
        QD.Lib.Walk.norm_entry_le_norm (block Z x x) a a
    _ = M * ‖block Z x x‖ := by simp

omit [DecidableEq σ] in
/-- `S Im g > 0` when `Im g > 0`: the walk matrix has nonnegative entries and positive diagonal. -/
lemma walk_im_pos {S : Matrix σ σ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hdiag : ∀ x, 0 < S x x) {g : σ → ℂ}
    (hg : ∀ x, 0 < (g x).im) (x : σ) : 0 < (S *ᵥ fun y => (g y).im) x := by
  simp only [Matrix.mulVec, dotProduct]
  calc 0 < S x x * (g x).im := mul_pos (hdiag x) (hg x)
    _ ≤ ∑ y, S x y * (g y).im :=
        Finset.single_le_sum (f := fun y => S x y * (g y).im) (fun y _ => mul_nonneg (hS x y) (hg y).le)
          (Finset.mem_univ x)

/-- `h² τ = 1` at `η = 0`: `heightLength τ 0 ^ 2 = τ⁻¹`. -/
lemma heightLength_zero_sq {τ : ℝ} (hτ : 0 < τ) : heightLength τ 0 ^ 2 = τ⁻¹ := by
  unfold heightLength
  rw [add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  norm_num [Real.rpow_neg_one]

/-- **The positive branch at a real energy**, from the conditions of the evolution with `ε₂` small: a solution with `Im g > 0`
and `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂ h²` is on the positive branch when `2ε₂ < δ ≤ |λ - 1/2| - 1/2`. -/
lemma isPositiveBranch_of_near {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (hS : ∀ x y, 0 ≤ S x y) (hdiag : ∀ x, 0 < S x x) {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} {t E δ ε₂ : ℝ}
    {g : σ → ℂ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    (hsol : SolvesShifted H S t (E : ℂ) g) (hg : ∀ x, 0 < (g x).im)
    (hX : matOpNorm (twoRes (shiftedResolvent H S t (E : ℂ) g) (shiftedResolvent H S t (E : ℂ) g) -
      walkKernel S t (mscBoundary E) (mscBoundary E)) ≤ ε₂ * heightLength (1 - t) 0 ^ 2) :
    IsPositiveBranch H S t E g := by
  refine ⟨ht1, hsol, walk_im_pos hS hdiag hg, ?_⟩
  have hτ : 0 < 1 - t := by linarith
  have hm := norm_mscBoundary hE
  have hlam1 : ‖(mscBoundary E * mscBoundary E)⁻¹‖ ≤ 1 := by rw [norm_inv, norm_mul, hm]; norm_num
  rw [heightLength_zero_sq hτ, matOpNorm_eq_norm] at hX
  refine isUnit_one_sub_of_near (S := cplx S) hSB hB hδ hlam hlam1 ht0 ht1.le ?_ hε
  have e : walkKernel S t (mscBoundary E) (mscBoundary E) =
      ((mscBoundary E * mscBoundary E)⁻¹ • (1 : Matrix σ σ ℂ) - (t : ℂ) • cplx S)⁻¹ := rfl
  rw [← e]
  calc (1 - t) * ‖_‖ ≤ (1 - t) * (ε₂ * (1 - t)⁻¹) := mul_le_mul_of_nonneg_left hX hτ.le
    _ = ε₂ := by field_simp

end QD.Lib.BranchRegularity
