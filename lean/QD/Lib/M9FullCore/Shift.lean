module

public import QD.Lib.M9FullCore.Kernel
public import QD.Lib.M9FullCore.PairNear
public import QD.Lib.MomentKernel
public import QD.Lib.Semicircle
public import QD.Lib.PropagationShared

/-!
# Lemma 14.20: from `E` to `z₀ = E + iJ^{-10}` (Steps 1-2)

Lemma 14.19 on the subcubes passes to `z₀ = E + iJ^{-10}`. The reference objects
change with the parameter: `mOf z₀ = msc(z₀)` lies within `κ = η/(2√((4-A²)/64))` of `msc(E + i0)`, so
* `upper_eq`: `E + ηi = ⟨E, η⟩`;
* `norm_scStieltjes_le_one`, `half_le_norm_scStieltjes`: `1/2 ≤ ‖msc(E + iη)‖ ≤ 1` for small `η`;
* `kernel_shift_le`: both walk kernels at `msc(z₀)` lie within `32κ(1-s)⁻²` of those at `msc(E + i0)`;
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

/-- The upper parameter `E + ηi` in coordinates. -/
lemma upper_eq (E η : ℝ) : (E : ℂ) + ((η : ℝ) : ℂ) * Complex.I = ⟨E, η⟩ := by
  apply Complex.ext <;> simp

/-- `‖msc(z)‖ ≤ 1` on the bulk. -/
lemma norm_scStieltjes_le_one {A : ℝ} {z : ℂ} (hre : |z.re| ≤ A) (hA : A < 2) (hz : 0 < z.im) (hz1 : z.im ≤ 1) :
    ‖scStieltjes z‖ ≤ 1 := by
  have hm0 := QD.Lib.PropagationShared.im_scStieltjes_pos' hz
  obtain ⟨hroot, -⟩ := QD.Lib.Semicircle.scStieltjes_equation hz
  exact (QD.Lib.Semicircle.root_bounds hroot hre hA (by rw [abs_of_pos hz]; exact hz1)
    (mul_nonneg hz.le hm0.le) hm0.ne').1

/-- `1/2 ≤ ‖msc(E + iη)‖` once `msc(E + iη)` is within `1/2` of `msc(E + i0)`. -/
lemma half_le_norm_scStieltjes {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1)
    (hκ : η / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) : 1 / 2 ≤ ‖scStieltjes ⟨E, η⟩‖ := by
  have h := norm_scStieltjes_sub_msc_le hE hA hη hη1
  have h1 : ‖mscBoundary E‖ = 1 := norm_mscBoundary_eq_one (hE.trans hA.le)
  have h2 : ‖mscBoundary E‖ ≤ ‖scStieltjes ⟨E, η⟩‖ + ‖scStieltjes ⟨E, η⟩ - mscBoundary E‖ := by
    have := norm_sub_le (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩ - mscBoundary E)
    rwa [sub_sub_cancel] at this
  linarith

/-- **The change of both walk kernels from `msc(E + i0)` to `msc(E + iη)`.** -/
theorem kernel_shift_le {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1)
    (hκ : η / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) :
    ‖walkKernel S s (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩)) -
        walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 32 * (η / (2 * √((4 - A ^ 2) / 64))) * (1 - s)⁻¹ ^ 2 ∧
      ‖walkKernel S s (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩) - walkKernel S s (mscBoundary E) (mscBoundary E)‖ ≤
        32 * (η / (2 * √((4 - A ^ 2) / 64))) * (1 - s)⁻¹ ^ 2 := by
  set κ := η / (2 * √((4 - A ^ 2) / 64)) with hκdef
  set m := scStieltjes ⟨E, η⟩
  have hd : ‖mscBoundary E - m‖ ≤ κ := by
    rw [norm_sub_rev]
    exact norm_scStieltjes_sub_msc_le hE hA hη hη1
  have hdc : ‖conj (mscBoundary E) - conj m‖ ≤ κ := by
    rw [← map_sub, Complex.norm_conj]
    exact hd
  have hm1 : ‖m‖ ≤ 1 := norm_scStieltjes_le_one (by simpa using hE) hA (by simpa using hη) (by simpa using hη1)
  have hm2 : 1 / 2 ≤ ‖m‖ := half_le_norm_scStieltjes hE hA hη hη1 hκ
  have he1 : ‖mscBoundary E‖ = 1 := norm_mscBoundary_eq_one (hE.trans hA.le)
  have hinv0 : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (by linarith)
  have hκ0 : 0 ≤ κ := le_trans (norm_nonneg _) hd
  have key : ∀ m₂ m₂' : ℂ, 1 / 2 ≤ ‖m₂‖ → ‖m₂‖ ≤ 1 → ‖m₂'‖ = 1 → ‖m₂' - m₂‖ ≤ κ →
      ‖walkKernel S s m m₂ - walkKernel S s (mscBoundary E) m₂'‖ ≤ 32 * κ * (1 - s)⁻¹ ^ 2 := by
    intro m₂ m₂' h2 h2' h3 h4
    obtain ⟨hK, hK', hdiff⟩ := walkKernel_change hS hs0 hs1 hm2 h2 (by rw [he1]; norm_num) (by rw [h3]; norm_num)
      hm1 h2' he1.le h3.le
    refine hdiff.trans ?_
    have hprod : ‖walkKernel S s m m₂‖ * ‖walkKernel S s (mscBoundary E) m₂'‖ ≤ (1 - s)⁻¹ ^ 2 := by
      rw [sq]
      exact mul_le_mul hK hK' (norm_nonneg _) hinv0
    have hsum : ‖mscBoundary E - m‖ + ‖m₂' - m₂‖ ≤ 2 * κ := by linarith
    calc 16 * (‖mscBoundary E - m‖ + ‖m₂' - m₂‖) *
          (‖walkKernel S s m m₂‖ * ‖walkKernel S s (mscBoundary E) m₂'‖)
        ≤ 16 * (2 * κ) * (1 - s)⁻¹ ^ 2 := by
          apply mul_le_mul (by linarith) hprod (by positivity) (by positivity)
      _ = 32 * κ * (1 - s)⁻¹ ^ 2 := by ring
  refine ⟨key _ _ (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj]) (by rw [Complex.norm_conj, he1]) hdc,
    key _ _ hm2 hm1 he1 hd⟩

end QD.Lib.M9FullCore
