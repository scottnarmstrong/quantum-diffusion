module

public import QD.Proofs.Propagation.BadNorm
public import QD.Proofs.Propagation.BadStep2Data
public import QD.Proofs.Propagation.Workaround
public import QD.Proofs.Propagation.Exponents
public import QD.Lib.MomentDuhamel
public import QD.Lib.MomentKernel
public import QD.Lib.SiteFacts
public import QD.Lib.ProfileBounds
public import QD.Lib.Semicircle

/-!
# Proposition 11.1: the bounds of the common stop at `s_J`, pointwise

The conditions of the common stop at a single time `s` from the data at that time: the
bounds of Definition 8.9 from the crude bounds and the distances (`h^{-2}‖X - K‖` is the distance, `‖K⁺‖ ≤ h²`), the moment
condition (8.10) from a displacement error at most one, and the basic bounds at the start (no change of the diagonal blocks).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

lemma norm_specGap_conj (z : ℂ) : ‖specGap z (conj z)‖ = |z.im| := by
  have e : specGap z (conj z) = (z.im : ℂ) := by
    rw [specGap, Complex.sub_conj]
    push_cast
    field_simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- The weighted difference in `dist_τ` for opposite signs is at most the distance. -/
lemma mul_norm_le_of_distOpp {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : Λ → ℂ}
    {X X' : Matrix Λ Λ ℂ} {e : ℝ} (he : 0 ≤ e) (h : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal e) :
    (τ + ‖Δ‖) * matOpNorm (X - X') ≤ e := by
  refine (ENNReal.ofReal_le_ofReal_iff he).1 (le_trans ?_ h)
  exact le_add_right (le_add_left le_rfl)

/-- `(τ + η) ‖Y‖ ≤ e` gives `‖Y‖ ≤ e h²`. -/
lemma norm_le_mul_sq {s η e : ℝ} (hpos : 0 < 1 - s + η) {Y : Matrix Λ Λ ℂ} (h : (1 - s + η) * matOpNorm Y ≤ e) :
    matOpNorm Y ≤ e * heightLength (1 - s) η ^ 2 := by
  rw [QD.Lib.Moment.heightLength_sq hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- **The bounds of Definition 8.9** from the crude bounds and the distances. -/
lemma evolutionCore_of {S : Matrix Λ Λ ℝ} {s η : ℝ} {m : ℂ} {n : ℕ} {R ε₂ Cpr q J : ℝ} (hM : 0 < M) (hR : 1 ≤ R)
    (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hg : ∀ x, g x = siteTrace G x) (hcr : CrudeBoundsCore Cpr q J R H G)
    (hK : matOpNorm (walkKernel S s m (conj m)) ≤ heightLength (1 - s) η ^ 2)
    (hp : matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ ε₂ * heightLength (1 - s) η ^ 2)
    (hpp : matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * heightLength (1 - s) η ^ 2) (hε : ε₂ ≤ 3)
    (hn : heightLength (1 - s) η ≤ n) : M4.EvolutionCore S s η m n R ε₂ G g := by
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hh : 0 ≤ heightLength (1 - s) η ^ 2 := sq_nonneg _
  refine ⟨fun x y => ?_, fun x => ?_, ?_, hpp, hn, hp⟩
  · refine (hcr.2.2 x y).trans (le_trans ?_ hR2)
    have := QD.Lib.ProfileBounds.profile_le_one hC hq hJ x.1 y.1
    nlinarith
  · have hb := QD.Lib.SiteFacts.im_siteTrace_bounds (M := M) hM (block G x x) (hcr.2.1 x).1 (hcr.2.1 x).2
    rw [hg x]
    have hi : (R ^ 2)⁻¹ ≤ R⁻¹ := inv_anti₀ (by linarith) hR2
    exact ⟨hi.trans hb.1, hb.2.trans hR2⟩
  · have h1 := norm_sub_norm_le (twoRes G Gᴴ) (walkKernel S s m (conj m))
    rw [QD.Lib.Moment.matOpNorm_eq_norm] at hp hK ⊢
    nlinarith

/-- **The moment condition (8.10)** from displacement errors at most one. -/
lemma momentHyp_of_disp {S : Matrix Λ Λ ℝ} {s η : ℝ} {m : ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hpos : 0 < 1 - s + η)
    (h : ∀ i, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ 1) :
    M4.MomentHyp S s η m G := by
  intro i
  have hl := QD.Lib.Moment.heightLength_pos hpos
  have hi := h i
  rw [QD.Lib.Moment.displacementError_eq hpos, inv_mul_le_iff₀ (by positivity), mul_one] at hi
  have e : matOpNorm (siteDisplace (Pi.single i 200) (twoRes G Gᴴ - walkKernel S s m (conj m))) =
      ‖QD.Lib.Moment.dsp i 200 (twoRes G Gᴴ - walkKernel S s m (conj m))‖ := rfl
  rw [e, inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ heightLength (1 - s) η ^ 202 := hi
    _ = heightLength (1 - s) η ^ 200 * heightLength (1 - s) η ^ 2 := by ring

/-- **The basic bounds at the start** (no change of the diagonal blocks). -/
lemma basicBounds_start {n : ℕ} {L R h Cpr q J : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hlog : Real.log ((n : ℝ) + M) ≤ R) (hL : L / 2 ≤ h) (hcr : CrudeBoundsCore Cpr q J R H G) :
    M4.BasicBounds n L R h G G := by
  refine ⟨hlog, hL, fun x => ⟨(hcr.2.1 x).1, (hcr.2.1 x).2, ?_⟩⟩
  rw [sub_self, QD.Lib.Moment.matOpNorm_eq_norm, norm_zero]
  positivity

lemma blockChange_self {ε : ℝ} (hε : 0 ≤ ε) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : M7.BlockChangeBound ε G G := by
  intro x y
  have e : block (G - G) x y = 0 := by
    ext a b
    simp [block]
  rw [e, QD.Lib.Moment.matOpNorm_eq_norm, norm_zero]
  exact hε

/-- The root mean square of the imaginary parts is at most that of the values. -/
lemma cellRmsIm_le (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) :
    √(boxMean Q (fun x => ‖(g x).im - m.im‖ ^ 2)) ≤ rmsDeviation Q g m := by
  refine Real.sqrt_le_sqrt ?_
  unfold boxMean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  have h1 : ‖(g x).im - m.im‖ ≤ ‖g x - m‖ := by
    rw [Real.norm_eq_abs, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end QD.Propagation
