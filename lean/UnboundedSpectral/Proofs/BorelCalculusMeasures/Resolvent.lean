module

public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Proofs.BorelCalculusExists.Cayley
import UnboundedSpectral.Proofs.BorelCalculusAlgebra.Circle

/-!
# The Borel calculus at `(s - z)⁻¹` is the resolvent

At `z = i`: for a self-adjoint `A` the map `A - i` is a bijection of `dom A` onto `E` (`shiftEquiv`), its inverse is bounded,
and the spectral measure of `ψ` gives `⟪ψ, Φ((s - i)⁻¹) ψ⟫ = ⟪ψ, (A - i)⁻¹ ψ⟫`; polarization gives `Φ((s - i)⁻¹) = (A - i)⁻¹`.
At a general non-real `z`: the pointwise identity `(s - z)⁻¹ = (s - i)⁻¹ + (z - i) (s - i)⁻¹ (s - z)⁻¹` and multiplicativity
of the calculus give the resolvent identity, from which `Φ((s - z)⁻¹)` inverts `A - z` on both sides.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnboundedSpectral.BorelCalculusMeasures

open UnboundedSpectral.BorelCalculusExists UnboundedSpectral.BorelCalculusAlgebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

lemma measurable_inv_sub (z : ℂ) : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
  (Complex.measurable_ofReal.sub_const z).inv

lemma sub_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) : (s : ℂ) - z ≠ 0 := by
  refine sub_ne_zero.mpr fun h => hz ?_
  rw [← h, Complex.ofReal_im]

lemma norm_inv_sub_le {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) : ‖((s : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have h := Complex.abs_im_le_norm ((s : ℂ) - z)
  rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h

lemma bounded_inv_sub {z : ℂ} (hz : z.im ≠ 0) : ∃ C : ℝ, ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ C :=
  ⟨_, norm_inv_sub_le hz⟩

lemma I_im_ne_zero : Complex.I.im ≠ 0 := by simp

/-- `Φ((s - i)⁻¹)` inverts `A - i` on `dom A`. -/
theorem apply_sub_I (hΦ : IsBorelCalculus A Φ) (x : A.domain) :
    Φ (fun s : ℝ => ((s : ℂ) - Complex.I)⁻¹) (A x - Complex.I • (x : E)) = x := by
  set e := shiftEquiv hΦ.1 neg_I_re norm_neg_I
  have he : ∀ y : A.domain, e y = A y - Complex.I • (y : E) := fun y => by
    change A y + (-Complex.I) • (y : E) = _
    rw [neg_smul, ← sub_eq_add_neg]
  set R : E →L[ℂ] E := (A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous 1 fun y => by
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply, one_mul]
    exact norm_le_norm_apply_add hΦ.1 neg_I_re norm_neg_I y
  have hR : ∀ y : E, R y = e.symm y := fun _ => rfl
  have hT : Φ (fun s : ℝ => ((s : ℂ) - Complex.I)⁻¹) = R := by
    refine ext_of_inner_self fun ψ => ?_
    obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
    rw [hint _ (measurable_inv_sub _) (bounded_inv_sub I_im_ne_zero), hR]
    refine hμ.2 Complex.I I_im_ne_zero (e.symm ψ) ?_
    rw [← he, LinearEquiv.apply_symm_apply]
  rw [hT, hR, ← he, LinearEquiv.symm_apply_apply]

/-- **The resolvent clause**: `Φ((s - z)⁻¹)` is the resolvent of `A` at every non-real `z`. -/
theorem isResolvent (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {z : ℂ} (hz : z.im ≠ 0) :
    IsResolvent A z (Φ fun s : ℝ => ((s : ℂ) - z)⁻¹) := by
  set ri : ℝ → ℂ := fun s => ((s : ℂ) - Complex.I)⁻¹
  set rz : ℝ → ℂ := fun s => ((s : ℂ) - z)⁻¹
  have hmi : Measurable ri := measurable_inv_sub _
  have hmz : Measurable rz := measurable_inv_sub _
  have hbi : ∃ C : ℝ, ∀ s, ‖ri s‖ ≤ C := bounded_inv_sub I_im_ne_zero
  have hbz : ∃ C : ℝ, ∀ s, ‖rz s‖ ≤ C := bounded_inv_sub hz
  have hbiz : ∃ C : ℝ, ∀ s, ‖(ri * rz) s‖ ≤ C := by
    refine ⟨|Complex.I.im|⁻¹ * |z.im|⁻¹, fun s => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (norm_inv_sub_le I_im_ne_zero s) (norm_inv_sub_le hz s) (norm_nonneg _)
      (inv_nonneg.mpr (abs_nonneg _))
  have hpt : rz = ri + (z - Complex.I) • (ri * rz) := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ri, rz]
    have h1 := sub_ne_zero_of_im_ne_zero hz s
    have h2 := sub_ne_zero_of_im_ne_zero I_im_ne_zero s
    field_simp
    ring
  have hA := hAlg E A Φ hΦ
  have hmul := (hA.2 ri rz hmi hbi hmz hbz).2.2.1
  have hcomm : Φ rz * Φ ri = Φ ri * Φ rz := by
    rw [← hmul, ← (hA.2 rz ri hmz hbz hmi hbi).2.2.1, mul_comm]
  have hres : ∀ v : E, Φ rz v = Φ ri v + (z - Complex.I) • Φ ri (Φ rz v) := by
    intro v
    have h := (hA.2 ri ((z - Complex.I) • (ri * rz)) hmi hbi ((hmi.mul hmz).const_smul _) ?_).1
    · rw [← hpt, (hA.2 (ri * rz) (ri * rz) (hmi.mul hmz) hbiz (hmi.mul hmz) hbiz).2.1, hmul] at h
      exact congrArg (fun T : E →L[ℂ] E => T v) h
    · obtain ⟨C, hC⟩ := hbiz
      refine ⟨‖z - Complex.I‖ * C, fun s => ?_⟩
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)
  have hsurj := shift_surjective hΦ.1 neg_I_re norm_neg_I
  have hshift : ∀ x : A.domain, shift A (-Complex.I) x = A x - Complex.I • (x : E) := fun x => by
    rw [shift_apply, neg_smul, ← sub_eq_add_neg]
  refine ⟨fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (y + (z - Complex.I) • Φ rz y)
    rw [hshift] at hx
    have hxe : Φ rz y = x := by
      rw [hres, ← map_smul, ← map_add, ← hx]
      exact apply_sub_I hΦ x
    refine ⟨hxe ▸ x.2, ?_⟩
    have hx' : (⟨Φ rz y, hxe ▸ x.2⟩ : A.domain) = x := Subtype.ext hxe
    rw [hx', hxe]
    calc A x - z • (x : E) = (A x - Complex.I • (x : E)) - (z - Complex.I) • (x : E) := by
          rw [sub_smul]; abel
      _ = y := by rw [hx, ← hxe]; abel
  · set y := A x - Complex.I • (x : E) with hy
    have hxi : Φ ri y = x := apply_sub_I hΦ x
    have hsplit : A x - z • (x : E) = y - (z - Complex.I) • (x : E) := by
      rw [hy, sub_smul]; abel
    have hc : Φ rz (x : E) = Φ ri (Φ rz y) := by
      rw [← hxi]
      change (Φ rz * Φ ri) y = (Φ ri * Φ rz) y
      rw [hcomm]
    calc Φ rz (A x - z • (x : E)) = Φ rz y - (z - Complex.I) • Φ ri (Φ rz y) := by
          rw [hsplit, map_sub, map_smul, hc]
      _ = Φ ri y := by rw [sub_eq_iff_eq_add]; exact hres y
      _ = x := hxi
