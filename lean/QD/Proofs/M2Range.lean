module

public import QD.Statements.M2.M2Range
public import QD.Statements.M2.M2Boxes
public import QD.Proofs.M2Range.Mesh
import QD.Lib.RelNormForms
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Proof of Lemma 6.12, matrices of finite range

`M2Range/Mesh.lean` cuts the cube into boxes of side comparable to `n'`,
`M2Range/Cells.lean` proves the estimates in terms of the square deviations of `f` on the enlarged boxes, and here
(6.25) (lemma Lemma 6.8) bounds these deviations by `(n'/r)² ⟨f, ℰ f⟩`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M2Range

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A spectral function of `1 - S` for a real symmetric `S` has real entries. -/
lemma exists_real_of_floor {S : Matrix Λ Λ ℝ} {ℰ : Matrix Λ Λ ℂ} {r c₁ : ℝ} (h : IsEnergyFloor S ℰ r c₁) :
    ∃ E : Matrix Λ Λ ℝ, ℰ = cplx E := by
  obtain ⟨hS, ⟨φ, hφ⟩, -⟩ := h
  set g : AlgHom ℝ (Matrix Λ Λ ℝ) (Matrix Λ Λ ℂ) := Complex.ofRealAm.mapMatrix with hg
  have hA : (1 - cplx S : Matrix Λ Λ ℂ) = g (1 - S) := by
    rw [map_sub, map_one]
    rfl
  have hsa : IsSelfAdjoint (1 - cplx S) := by
    refine (IsSelfAdjoint.one _).sub (Matrix.IsHermitian.ext fun i j => ?_)
    simp [cplx, hS.apply i j]
  have hfin : (spectrum ℝ (1 - cplx S)).Finite := Matrix.finite_real_spectrum
  set p := Lagrange.interpolate hfin.toFinset id φ with hp
  have hcfc : cfc φ (1 - cplx S) = cfc p.eval (1 - cplx S) := by
    refine cfc_congr fun u hu => ?_
    exact (Lagrange.eval_interpolate_at_node φ Function.injective_id.injOn (hfin.mem_toFinset.2 hu)).symm
  refine ⟨Polynomial.aeval (1 - S) p, ?_⟩
  rw [hφ, hcfc, cfc_polynomial p _ hsa, hA, Polynomial.aeval_algHom_apply]
  rfl

/-- The form of a real matrix at a complex vector is the sum of the forms at the real and imaginary parts. -/
lemma re_form_eq (E : Matrix Λ Λ ℝ) (f : Λ → ℂ) :
    (star f ⬝ᵥ (cplx E *ᵥ f)).re =
      (star (fun x => ((f x).re : ℂ)) ⬝ᵥ (cplx E *ᵥ fun x => ((f x).re : ℂ))).re +
        (star (fun x => ((f x).im : ℂ)) ⬝ᵥ (cplx E *ᵥ fun x => ((f x).im : ℂ))).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [cplx, Complex.mul_re, Complex.mul_im]

/-- The square deviation of a complex function on a box, through its real and imaginary parts. -/
lemma sum_norm_sq_sub_mean {S : Finset Λ} {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ) (hS : ∀ x : Λ, x.1 ∈ Q ↔ x ∈ S)
    (f : Λ → ℂ) :
    ∑ x ∈ S, ‖f x - mean S f‖ ^ 2 =
      ∑ x : Λ with x.1 ∈ Q, ((f x).re - boxMean Q fun y => (f y).re) ^ 2 +
        ∑ x : Λ with x.1 ∈ Q, ((f x).im - boxMean Q fun y => (f y).im) ^ 2 := by
  have hfil : ({x : Λ | x.1 ∈ Q} : Finset Λ) = S := by
    ext x
    simp [hS]
  have hcard : S.card = Q.card := by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (hS x).2 hx) (fun _ _ _ _ h => Subtype.ext h)
      fun z hz => ?_
    exact ⟨⟨z, hQ hz⟩, (hS _).1 hz, rfl⟩
  have hre : (mean S f).re = boxMean Q fun y => (f y).re := by
    rw [mean, boxMean, hfil, hcard, Complex.div_natCast_re, Complex.re_sum]
  have him : (mean S f).im = boxMean Q fun y => (f y).im := by
    rw [mean, boxMean, hfil, hcard, Complex.div_natCast_im, Complex.im_sum]
  rw [hfil, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
  ring

/-- A matrix of range less than one with zero column sums vanishes. -/
lemma eq_zero_of_range_lt_one {n' : ℝ} (hn : n' < 1) {Z : Matrix Λ Λ ℂ} (hZ : SiteHasRange n' Z)
    (hcol : ∀ y, ∑ x, Z x y = 0) : Z = 0 := by
  have hoff : ∀ x y : Λ, x ≠ y → Z x y = 0 := by
    intro x y hxy
    refine hZ x y (hn.trans_le ?_)
    have h : supDist x.1 y.1 ≠ 0 := by
      intro h0
      refine hxy (Subtype.ext (funext fun i => ?_))
      have h1 := (Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)).trans h0.le
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have h := hcol x
    rw [Finset.sum_eq_single x (fun z _ hz => hoff z x hz) fun h' => (h' (Finset.mem_univ _)).elim] at h
    exact h
  · exact hoff x y hxy

theorem proof : QD.M2Boxes.Stmt → QD.M2Range.Stmt := by
  intro hB cstar c₁ hc0 hc12 hc₁
  obtain ⟨C₀, hC₀, hB⟩ := hB cstar c₁ hc0 hc12 hc₁
  set K := C₀ * 27 * 16 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨√K + 15000 * K, add_pos (Real.sqrt_pos.2 hK0) (mul_pos (by norm_num) hK0), ?_⟩
  intro n Λ hΛ c hc hdeg ℰ r hr hE n' Z hn hZ h1Z
  have hn' : 0 < n' := hr.trans_le hn
  have ht : 0 ≤ n' / r := (div_pos hn' hr).le
  have hcol : ∀ y, ∑ x, Z x y = 0 := fun y => by
    simpa [Matrix.vecMul, dotProduct] using congrFun h1Z y
  have hC1 : √K ≤ √K + 15000 * K := le_add_of_nonneg_right (mul_nonneg (by norm_num) hK0.le)
  have hC2 : 15000 * K ≤ √K + 15000 * K := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hC : 0 ≤ √K + 15000 * K := (Real.sqrt_nonneg _).trans hC1
  rcases lt_or_ge n' 1 with h1 | h1
  · have h0 := eq_zero_of_range_lt_one h1 hZ hcol
    subst h0
    refine ⟨fun f g => ?_, fun _ => QD.Lib.RelNormForms.relNorm_le_of_norm_form_le ?_ fun f w => ?_⟩
    · rw [Matrix.zero_mulVec, dotProduct_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC ht) (norm_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    · exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (norm_nonneg _)
    · rw [Matrix.zero_mulVec, dotProduct_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (norm_nonneg _))
        (QD.Lib.RelNormForms.formLen_nonneg _ _)) (QD.Lib.RelNormForms.formLen_nonneg _ _)
  · set k := ⌊n'⌋₊ with hk
    have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast h1)
    have hkn : (k : ℝ) ≤ n' := Nat.floor_le hn'.le
    have hnk : n' ≤ 4 * (k : ℝ) := by
      have h2 : n' < k + 1 := Nat.lt_floor_add_one n'
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    obtain ⟨a, rfl⟩ := hΛ
    obtain ⟨ι, _, _, κ, nb, Q, hmesh, hnear, hbox, hover, hmem⟩ := exists_mesh a n k hk1
    have hZnb : ∀ x y, Z x y ≠ 0 → κ y ∈ nb (κ x) := fun x y hxy =>
      hnear x y (Nat.le_floor (le_of_not_gt fun h => hxy (hZ x y h)))
    have hP := (hB n (cube a n) ⟨a, rfl⟩ c hc hdeg ℰ r hr hE (4 * k) (hn.trans hnk) 27 ι Q hbox hover).1
    obtain ⟨E, hEℰ⟩ := exists_real_of_floor hE
    set t := n' / r with htdef
    have hdev : ∀ f : cube a n → ℂ, ∑ q, dev κ nb q f ≤ K * t ^ 2 * (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
      intro f
      have hre := hP fun x => (f x).re
      have him := hP fun x => (f x).im
      have hsum := add_le_add hre him
      rw [← Finset.sum_add_distrib, ← mul_add, hEℰ, ← re_form_eq, ← hEℰ] at hsum
      have hform : 0 ≤ (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
        have h0 : 0 ≤ ∑ q, (∑ x : cube a n with x.1 ∈ Q q, ((f x).re - boxMean (Q q) fun y => (f y).re) ^ 2 +
            ∑ x : cube a n with x.1 ∈ Q q, ((f x).im - boxMean (Q q) fun y => (f y).im) ^ 2) :=
          Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        exact nonneg_of_mul_nonneg_right (h0.trans hsum) (by positivity)
      have h4 : (4 * (k : ℝ) / r) ^ 2 ≤ 16 * t ^ 2 := by
        have h5 : 4 * (k : ℝ) / r ≤ 4 * t := by
          rw [htdef, mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkn (by norm_num)) hr.le
        refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hr.le) h5 2).trans_eq ?_
        ring
      calc ∑ q, dev κ nb q f
          = ∑ q, (∑ x : cube a n with x.1 ∈ Q q, ((f x).re - boxMean (Q q) fun y => (f y).re) ^ 2 +
              ∑ x : cube a n with x.1 ∈ Q q, ((f x).im - boxMean (Q q) fun y => (f y).im) ^ 2) :=
            Finset.sum_congr rfl fun q _ => sum_norm_sq_sub_mean (hbox q).2 (hmem q) f
        _ ≤ C₀ * (27 : ℕ) * (4 * (k : ℝ) / r) ^ 2 * (star f ⬝ᵥ (ℰ *ᵥ f)).re := hsum
        _ ≤ C₀ * 27 * (16 * t ^ 2) * (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
            push_cast
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC₀.le (by norm_num))) hform
        _ = K * t ^ 2 * (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
            rw [hK]
            ring
    have hsq : ∀ f : cube a n → ℂ, √(∑ q, dev κ nb q f) ≤ √K * t * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) := by
      intro f
      refine (Real.sqrt_le_sqrt (hdev f)).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg hK0.le (sq_nonneg _)), Real.sqrt_mul hK0.le, Real.sqrt_sq ht]
    refine ⟨fun f g => ?_, fun hsymm => QD.Lib.RelNormForms.relNorm_le_of_norm_form_le
      (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (norm_nonneg _)) fun f w => ?_⟩
    · change _ ≤ (√K + 15000 * K) * t * ‖Z‖ * _ * _
      refine (norm_pairing_le_dev hcol hZnb hmesh f g).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq f) (norm_nonneg _))
        (Real.sqrt_nonneg _)).trans ?_
      have h0 : 0 ≤ t * ‖Z‖ * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) * √(∑ x, ‖g x‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht (norm_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      linear_combination mul_le_mul_of_nonneg_right hC1 h0
    · have hsym : ∀ x y, Z y x = Z x y := fun x y => congrFun (congrFun hsymm x) y
      have hrow : ∀ x, ∑ y, Z x y = 0 := fun x => by
        simp_rw [hsym _ x]
        exact hcol x
      change _ ≤ (√K + 15000 * K) * t ^ 2 * ‖Z‖ * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) * √((star w ⬝ᵥ (ℰ *ᵥ w)).re)
      refine (norm_pairing_le_dev_symm hsym hrow hZnb hmesh f w).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hsq f) (mul_nonneg (by norm_num) (norm_nonneg _))) (hsq w)
        (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht) (Real.sqrt_nonneg _)))).trans ?_
      have h0 : 0 ≤ t ^ 2 * ‖Z‖ * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) * √((star w ⬝ᵥ (ℰ *ᵥ w)).re) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      have hKK := Real.mul_self_sqrt hK0.le
      refine le_of_eq_of_le ?_ (le_of_le_of_eq (mul_le_mul_of_nonneg_right hC2 h0) (by ring))
      linear_combination (15000 * t ^ 2 * ‖Z‖ * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) * √((star w ⬝ᵥ (ℰ *ᵥ w)).re)) * hKK

end QD.M2Range
