module

public import QD.Proofs.M6Rows.Rows
public import QD.Lib.CoeffContinuity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Lattice

/-!
# Lemma 10.11, Step 1: Gronwall's inequality in the maximum row norm

`gronwall_integral`: Gronwall's inequality in integral form with a constant rate. `rowNorm_integral_le`: the row norm of an
integral is at most the integral of the row norms. `step_one`: for a path `P` (here `X⁺` or its transpose) with the forcing
estimate `‖P_u - P_a - ∫ P S P‖ ≤ e` entry by entry, and the deterministic continuation `Q` (`Q_u - Q_a = ∫ Q S Q`, `Q_a = P_a`),
the difference `P - Q` solves `dZ' = (P S Z' + Z' S Q) du` up to the forcing, so Gronwall bounds its maximum row norm
(proof of Lemma 10.11: "In the maximum row norm the first product is bounded using … and the second using …").
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Rows

/-- **Gronwall's inequality** in integral form: `φ ≤ c + K ∫_a^u φ` on `[a, b]` gives `φ(b) ≤ c e^{K(b - a)}`. -/
lemma gronwall_integral {φ : ℝ → ℝ} {a b c K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hφ : ContinuousOn φ (Icc a b))
    (h : ∀ u ∈ Icc a b, φ u ≤ c + K * ∫ v in a..u, φ v) : φ b ≤ c * Real.exp (K * (b - a)) := by
  set ψ : ℝ → ℝ := fun x => φ (max a (min b x)) with hψ
  have hmem : ∀ x, max a (min b x) ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hψc : Continuous ψ := hφ.comp_continuous (by fun_prop) hmem
  have hψe : ∀ x ∈ Icc a b, ψ x = φ x := by
    intro x hx
    simp only [hψ, min_eq_right hx.2, max_eq_right hx.1]
  set F : ℝ → ℝ := fun u => c + K * ∫ v in a..u, ψ v with hF
  have hFd : ∀ u, HasDerivAt F (K * ψ u) u := fun u =>
    (((hψc.integral_hasStrictDerivAt a u).hasDerivAt).const_mul K).const_add c
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun u => (hFd u).continuousAt
  have hle : ∀ u ∈ Icc a b, ψ u ≤ F u := by
    intro u hu
    have e : ∫ v in a..u, ψ v = ∫ v in a..u, φ v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hu.1] at hv
      exact hψe v ⟨hv.1, hv.2.trans hu.2⟩
    rw [hψe u hu]
    simp only [hF, e]
    exact h u hu
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := F) (f' := fun u => K * ψ u) (δ := c) (K := K) (ε := 0)
    hFc.continuousOn (fun x _ r hr => by simpa [slope, smul_eq_mul] using
      ((hFd x).hasDerivWithinAt (s := Ici x)).liminf_right_slope_le hr)
    (by simp [hF]) (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hle x (Ico_subset_Icc_self hx)) hK
      simpa using this) b ⟨hab, le_rfl⟩
  rw [gronwallBound_ε0] at hg
  rw [← hψe b ⟨hab, le_rfl⟩]
  exact (hle b ⟨hab, le_rfl⟩).trans hg

section Rows

variable {m n : Type*} [Fintype n]

/-- The row norm of an integral is at most the integral of the row norms. -/
lemma rowNorm_integral_le {F : ℝ → Matrix m n ℂ} {a u : ℝ} (hau : a ≤ u)
    (hF : ∀ p q, ContinuousOn (fun v => F v p q) (Icc a u)) (x : m) :
    rowNorm (fun p q => ∫ v in a..u, F v p q) x ≤ ∫ v in a..u, rowNorm (F v) x := by
  set G : ℝ → EuclideanSpace ℂ n := fun v => WithLp.toLp 2 (F v x) with hG
  have hGc : ContinuousOn G (Icc a u) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun q => hF x q)
  have hGi : IntervalIntegrable G volume a u := hGc.intervalIntegrable_of_Icc hau
  have e : (WithLp.toLp 2 (fun q => ∫ v in a..u, F v x q) : EuclideanSpace ℂ n) = ∫ v in a..u, G v := by
    ext q
    have h := (EuclideanSpace.proj (𝕜 := ℂ) q).intervalIntegral_comp_comm hGi
    simpa [hG] using h
  have h1 : rowNorm (fun p q => ∫ v in a..u, F v p q) x =
      ‖(WithLp.toLp 2 (fun q => ∫ v in a..u, F v x q) : EuclideanSpace ℂ n)‖ := by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [h1, e]
  refine (intervalIntegral.norm_integral_le_integral_norm hau).trans_eq ?_
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [hG, ← rowNorm_eq_norm]

lemma continuousOn_rowNorm {F : ℝ → Matrix m n ℂ} {s : Set ℝ} (hF : ∀ p q, ContinuousOn (fun v => F v p q) s) (x : m) :
    ContinuousOn (fun v => rowNorm (F v) x) s :=
  (continuousOn_finsetSum _ fun w _ => ((hF x w).norm).pow 2).sqrt

end Rows

section StepOne

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [DecidableEq n] [Nonempty n] in
lemma continuousOn_mul_entries {P Q : ℝ → Matrix n n ℂ} {s : Set ℝ} (hP : ∀ p q, ContinuousOn (fun v => P v p q) s)
    (hQ : ∀ p q, ContinuousOn (fun v => Q v p q) s) (S : Matrix n n ℂ) :
    ∀ p q, ContinuousOn (fun v => (P v * S * Q v) p q) s := by
  have hP' := QD.Lib.CoeffContinuity.continuousOn_of_entries hP
  have hQ' := QD.Lib.CoeffContinuity.continuousOn_of_entries hQ
  exact QD.Lib.CoeffContinuity.continuousOn_entry ((hP'.mul continuousOn_const).mul hQ')

/-- **Step 1 of the proof of Lemma 10.11**, for a path `P` with the forcing estimate and its deterministic
continuation `Q`: Gronwall's inequality in the maximum row norm. -/
lemma step_one {P Q : ℝ → Matrix n n ℂ} {S : Matrix n n ℂ} {a b B₁ B₂ c₀ : ℝ} {e : ℝ → n → n → ℝ} (hab : a ≤ b)
    (hP : ∀ p q, ContinuousOn (fun v => P v p q) (Icc a b)) (hQ : ∀ p q, ContinuousOn (fun v => Q v p q) (Icc a b))
    (hS1 : ∀ y, ∑ w, ‖S y w‖ ≤ 1) (hS2 : ‖S‖ ≤ 1) (hB₁0 : 0 ≤ B₁) (hB₂0 : 0 ≤ B₂)
    (hB₁ : ∀ u ∈ Icc a b, ∀ p, ∑ w, ‖P u p w‖ ≤ B₁) (hB₂ : ∀ u ∈ Icc a b, ‖Q u‖ ≤ B₂)
    (hPint : ∀ u ∈ Icc a b, ∀ p q, ‖(P u - P a) p q - ∫ v in a..u, (P v * S * P v) p q‖ ≤ e u p q)
    (hQint : ∀ u ∈ Icc a b, ∀ p q, (Q u - Q a) p q = ∫ v in a..u, (Q v * S * Q v) p q) (hQa : Q a = P a)
    (he : ∀ u ∈ Icc a b, ∀ p, √(∑ w, e u p w ^ 2) ≤ c₀) (x : n) :
    rowNorm (P b - Q b) x ≤ c₀ * Real.exp ((B₁ + B₂) * (b - a)) := by
  set Y : ℝ → Matrix n n ℂ := fun v => P v - Q v with hY
  have hYc : ∀ p q, ContinuousOn (fun v => Y v p q) (Icc a b) := fun p q => (hP p q).sub (hQ p q)
  set φ : ℝ → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty fun p => rowNorm (Y v) p with hφ
  have hφc : ContinuousOn φ (Icc a b) :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun p _ => continuousOn_rowNorm hYc p
  have hφr : ∀ v p, rowNorm (Y v) p ≤ φ v := fun v p => Finset.le_sup' (fun p => rowNorm (Y v) p) (Finset.mem_univ p)
  set F : ℝ → Matrix n n ℂ := fun v => P v * S * P v - Q v * S * Q v with hFdef
  have hFc : ∀ p q, ContinuousOn (fun v => F v p q) (Icc a b) := fun p q =>
    (continuousOn_mul_entries hP hP S p q).sub (continuousOn_mul_entries hQ hQ S p q)
  have hFb : ∀ v ∈ Icc a b, ∀ p, rowNorm (F v) p ≤ (B₁ + B₂) * φ v := by
    intro v hv p
    have e1 : F v = P v * S * Y v + Y v * S * Q v := by
      simp only [hFdef, hY]
      noncomm_ring
    have h1 : rowNorm (P v * S * Y v) p ≤ B₁ * φ v := by
      refine (rowNorm_mul_le_rows _ _ p fun y => hφr v y).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact (sum_norm_mul_le _ _ p hS1).trans (by rw [mul_one]; exact hB₁ v hv p)
      · exact (rowNorm_nonneg _ p).trans (hφr v p)
    have h2 : rowNorm (Y v * S * Q v) p ≤ B₂ * φ v := by
      refine (rowNorm_mul_le_op _ _ p).trans ?_
      have h3 := rowNorm_mul_le_op (Y v) S p
      have h4 : rowNorm (Y v * S) p ≤ φ v := h3.trans (by
        have := mul_le_mul (hφr v p) hS2 (norm_nonneg _) ((rowNorm_nonneg _ p).trans (hφr v p))
        rwa [mul_one] at this)
      rw [mul_comm B₂]
      exact mul_le_mul h4 (hB₂ v hv) (norm_nonneg _) ((rowNorm_nonneg _ p).trans (hφr v p))
    rw [e1]
    refine (rowNorm_add_le _ _ p).trans ?_
    linarith
  have key : ∀ u ∈ Icc a b, φ u ≤ c₀ + (B₁ + B₂) * ∫ v in a..u, φ v := by
    intro u hu
    have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl hu.2
    refine Finset.sup'_le _ _ fun p _ => ?_
    set R : Matrix n n ℂ := fun p q => (P u - P a) p q - ∫ v in a..u, (P v * S * P v) p q with hR
    set I : Matrix n n ℂ := fun p q => ∫ v in a..u, F v p q with hI
    have hsplit : Y u = R + I := by
      ext p q
      have hi1 := ((continuousOn_mul_entries hP hP S p q).mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.1
      have hi2 := ((continuousOn_mul_entries hQ hQ S p q).mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.1
      have hq : Q u p q - P a p q = ∫ v in a..u, (Q v * S * Q v) p q := by
        rw [← hQa]
        exact hQint u hu p q
      have e2 : I p q = (∫ v in a..u, (P v * S * P v) p q) - ∫ v in a..u, (Q v * S * Q v) p q :=
        intervalIntegral.integral_sub hi1 hi2
      have eR : R p q = (P u p q - P a p q) - ∫ v in a..u, (P v * S * P v) p q := rfl
      have eY : Y u p q = P u p q - Q u p q := rfl
      rw [Matrix.add_apply, eY, eR, e2, ← hq]
      ring
    have hRb : rowNorm R p ≤ c₀ :=
      (rowNorm_le_of_le R p (e u p) fun w => hPint u hu p w).trans (he u hu p)
    have hIb : rowNorm I p ≤ (B₁ + B₂) * ∫ v in a..u, φ v := by
      refine (rowNorm_integral_le hu.1 (fun p q => (hFc p q).mono hsub) p).trans ?_
      rw [← intervalIntegral.integral_const_mul (B₁ + B₂) φ]
      refine intervalIntegral.integral_mono_on hu.1 ((continuousOn_rowNorm (fun p q => (hFc p q).mono hsub) p
        ).intervalIntegrable_of_Icc hu.1) ((continuousOn_const.mul (hφc.mono hsub)).intervalIntegrable_of_Icc hu.1)
        fun v hv => hFb v (hsub hv) p
    rw [hsplit]
    exact (rowNorm_add_le _ _ p).trans (add_le_add hRb hIb)
  have hg := gronwall_integral hab (add_nonneg hB₁0 hB₂0) hφc key
  exact (hφr b x).trans hg

end StepOne

end QD.M6Rows
