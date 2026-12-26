module

public import QD.Lib.ResolventLimit
public import QD.Lib.HermitianResolvent

/-!
# Library: the lattice resolvent entries are Lipschitz in the spectral parameter

The resolvent identity `(H - z)⁻¹ - (H - z')⁻¹ = (z - z') (H - z)⁻¹ (H - z')⁻¹` and `‖(H - z)⁻¹‖ ≤ |Im z|⁻¹` for a Hermitian
matrix give `‖(H - z)⁻¹ - (H - z')⁻¹‖ ≤ |z - z'| |Im z|⁻¹ |Im z'|⁻¹`, uniformly in the truncation; the bound passes to the entries
`QD.Lib.ResolventLimit.res` of the lattice resolvent on the good matrices. In particular these entries are continuous off the
real axis, which lets a condition at all spectral parameters of a region be checked at countably many of them (measurability the
paper leaves implicit).
Generalizes `norm_truncRes_sub_le` and `norm_res_sub_le` of `QD.Proofs.PLimit.Setup`.
-/

@[expose] public section

open Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResolventLipschitz

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

/-- **The resolvent identity bound** for a Hermitian matrix. -/
lemma norm_inv_sub_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T.IsHermitian) {z z' : ℂ}
    (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) :
    ‖(T - z • (1 : Matrix ι ι ℂ))⁻¹ - (T - z' • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ ‖z - z'‖ * (|z.im|⁻¹ * |z'.im|⁻¹) := by
  set X := (T - z • (1 : Matrix ι ι ℂ))⁻¹
  set Y := (T - z' • (1 : Matrix ι ι ℂ))⁻¹
  have hXi : X * (T - z • 1) = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hT hz))
  have hYi : (T - z' • 1) * Y = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.HermitianResolvent.isUnit_sub_smul_one hT hz'))
  have e : (T - z' • (1 : Matrix ι ι ℂ)) - (T - z • 1) = (z - z') • 1 := by
    rw [sub_sub_sub_cancel_left, sub_smul]
  have hid : X - Y = (z - z') • (X * Y) :=
    calc X - Y = X * ((T - z' • 1) * Y) - (X * (T - z • 1)) * Y := by rw [hXi, hYi, mul_one, one_mul]
      _ = X * ((T - z' • 1) - (T - z • 1)) * Y := by noncomm_ring
      _ = (z - z') • (X * Y) := by rw [e, mul_smul_comm, mul_one, smul_mul_assoc]
  rw [hid, norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    (QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hT hz)
    (QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hT hz') (norm_nonneg _) (inv_nonneg.2 (abs_nonneg _))))
    (norm_nonneg _)

variable {M : ℕ}

/-- The entries of the resolvent of a truncation are Lipschitz in the spectral parameter, uniformly in the truncation. -/
lemma norm_truncRes_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0)
    (a b : Site × Fin M) (k : ℕ) :
    ‖truncRes z a b k h - truncRes z' a b k h‖ ≤ ‖z - z'‖ * (|z.im|⁻¹ * |z'.im|⁻¹) := by
  classical
  by_cases hk : a ∈ ball M k ∧ b ∈ ball M k
  swap
  · rw [truncRes, truncRes, dite_eq_right fun c => hk c.2, dite_eq_right fun c => hk c.2, sub_zero, norm_zero]
    positivity
  have hherm : (trunc h k).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change starRingEnd ℂ (h j.1 i.1) = h i.1 j.1
    rw [g.herm i.1 j.1, Complex.conj_conj]
  rw [truncRes, truncRes, dite_eq_left ⟨g, hk⟩, dite_eq_left ⟨g, hk⟩, ← Matrix.sub_apply]
  exact (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (norm_inv_sub_inv_le hherm hz hz')

/-- **The entries of the lattice resolvent are Lipschitz in the spectral parameter** on the good matrices. -/
lemma norm_res_sub_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (a b : Site × Fin M) :
    ‖res z a b h - res z' a b h‖ ≤ ‖z - z'‖ * (|z.im|⁻¹ * |z'.im|⁻¹) := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have key : ∀ w : ℂ, w.im ≠ 0 → Tendsto (fun k => truncRes w a b k h) atTop (𝓝 (res w a b h)) := fun w hw => by
    rw [res_eq g hΦ hw]
    exact tendsto_truncRes g hΦ hw a b
  exact le_of_tendsto ((key z hz).sub (key z' hz')).norm
    (Eventually.of_forall fun k => norm_truncRes_sub_le g hz hz' a b k)

/-- On the good matrices the entries of the lattice resolvent are continuous in the spectral parameter off the real axis. -/
lemma continuousOn_res {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (a b : Site × Fin M) :
    ContinuousOn (fun z => res z a b h) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  have hz0 : z.im ≠ 0 := hz
  have hpos : 0 < |z.im| := abs_pos.2 hz0
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  refine ⟨min (|z.im| / 2) (ε * |z.im| ^ 2 / 4), by positivity, fun {w} hw hwz => ?_⟩
  have hw0 : w.im ≠ 0 := hw
  have hd1 : dist w z < |z.im| / 2 := hwz.trans_le (min_le_left _ _)
  have hd2 : dist w z < ε * |z.im| ^ 2 / 4 := hwz.trans_le (min_le_right _ _)
  have him : |z.im| / 2 ≤ |w.im| := by
    have k1 : |z.im - w.im| ≤ dist w z := by
      rw [Complex.dist_eq, ← Complex.sub_im, ← norm_neg (w - z), neg_sub]
      exact Complex.abs_im_le_norm _
    have k2 : |z.im| ≤ |z.im - w.im| + |w.im| := by
      calc |z.im| = |(z.im - w.im) + w.im| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  rw [dist_eq_norm]
  refine (norm_res_sub_le g hw0 hz0 a b).trans_lt ?_
  have hwpos : 0 < |w.im| := abs_pos.2 hw0
  have hinv : |w.im|⁻¹ ≤ 2 * |z.im|⁻¹ := by
    rw [inv_le_comm₀ hwpos (by positivity), mul_inv, inv_inv]
    linarith
  calc ‖w - z‖ * (|w.im|⁻¹ * |z.im|⁻¹) ≤ ‖w - z‖ * (2 * |z.im|⁻¹ * |z.im|⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (inv_nonneg.2 hpos.le)) (norm_nonneg _)
    _ < ε * |z.im| ^ 2 / 4 * (2 * |z.im|⁻¹ * |z.im|⁻¹) := by
        rw [← dist_eq_norm]
        exact mul_lt_mul_of_pos_right hd2 (by positivity)
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

end QD.Lib.ResolventLipschitz
