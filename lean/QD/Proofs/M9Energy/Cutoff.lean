module

public import QD.Proofs.M9Energy.Global
public import QD.Lib.SmoothEnergy

/-!
# Cutoffs and the energies of the test vectors

proof of Lemma 14.11: the cutoffs `ψ`, `φ`, the lower bound for `Re z^* Φ w` with `z = ψ(w - u_r)`, and the bound of
the `Φ` energies of the cut off vectors by `ℰ_w(Q_{6r})`.
-/

public section

open scoped Matrix ComplexConjugate

open QD.Lib.RelNormForms
open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {cstar J Jp D η : ℝ} {S : Matrix Λ Λ ℝ}
  {T Y : Matrix Λ Λ ℂ} {f w : Λ → ℂ}

/-- The parts of the local energy. -/
lemma Setup.parts_le (h : Setup cstar a n J Jp D η S T Y f w) (Q : Finset (Fin 3 → ℤ)) :
    siteNormSqOn Q (w - smo J S *ᵥ w) + J ^ 2 * gradNormSqOn Q (smo J S *ᵥ w) ≤
      localEnergy J (smoothingRatio J Jp) S w Q :=
  QD.Lib.Smooth.parts_le h.bp_pos.le J S w Q

/-- The bound for the `Φ` energies of the test vectors. -/
lemma Setup.cutoff_energy (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : 1 ≤ r) (u₀ : ℂ)
    (hu : nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w - fun _ => u₀) ≤
      2000 * r * √(gradNormSqOn (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)))
    (χ : Λ → ℝ) (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) (hlip : ∀ p ∈ bonds Λ, |χ p.2 - χ p.1| ≤ 1 / r)
    (hsupp : ∀ y, χ y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ 5 * r) :
    formLen (phi J S) (mulc χ (w - fun _ => u₀)) ^ 2 ≤
      2 * 10 ^ 7 * localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 (6 * r)) :=
  QD.Lib.Smooth.cutoff_energy h.walk (fun p hp => (h.bond p hp).2) J h.bp_pos.le w x hr u₀ hu χ h0 h1 hlip hsupp

/-- The real part of `z^* Φ w`, `z = ψ(w - u_r)`, controls the mismatch and the gradient on `Q_r`. -/
lemma Setup.lower (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : 2 ≤ r) (u₀ : ℂ)
    (hu : nrm (boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r) (smo J S *ᵥ w - fun _ => u₀) ≤
      200000 * r * √(gradNormSqOn (boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r) (smo J S *ᵥ w))) :
    siteNormSqOn (boxAbout Λ x.1 r) (w - smo J S *ᵥ w) +
        cstar * J ^ 2 * gradNormSqOn (boxAbout Λ x.1 r) (smo J S *ᵥ w) -
        10 ^ 11 * localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r) ≤
      (star (mulc (cut 3 r x) (w - fun _ => u₀)) ⬝ᵥ (phi J S *ᵥ w)).re := by
  set Q := boxAbout Λ x.1 r with hQ
  set A := boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r with hA
  set w' := smo J S *ᵥ w with hw'
  set k : Λ → ℂ := w' - fun _ => u₀ with hk
  set ψ : Λ → ℝ := cut 3 r x with hψ
  have hr0 : 0 < r := by linarith
  have hE := h.parts_le A
  rw [← hw'] at hE
  have hB := siteNormSqOn_nonneg A (w - w')
  have hG := gradNormSqOn_nonneg A w'
  -- the identity
  have hsplit : (star (mulc ψ (w - fun _ => u₀)) ⬝ᵥ (phi J S *ᵥ w)).re =
      (∑ y, ψ y * ‖w y - w' y‖ ^ 2) + J ^ 2 * (star (mulc ψ k) ⬝ᵥ ((1 - cplx S) *ᵥ w')).re := by
    have e1 : mulc ψ (w - fun _ => u₀) = mulc ψ (w - w') + mulc ψ k := by
      funext y
      simp only [mulc, hk, Pi.sub_apply, Pi.add_apply]
      ring
    rw [phi_mulVec, ← hw', e1, star_add, add_dotProduct, Complex.add_re]
    congr 1
    · rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply, mulc, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
        Complex.re_ofReal_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Pi.sub_apply]
      ring
    · have e2 : w - w' = ((J ^ 2 : ℝ) : ℂ) • ((1 - cplx S) *ᵥ w') := phi_mulVec_eq h.walk J w
      rw [e2, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hmass : siteNormSqOn Q (w - w') ≤ ∑ y, ψ y * ‖w y - w' y‖ ^ 2 := by
    rw [siteNormSqOn, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with hy
    · have h1 : ψ y = 1 := cut_eq_one hr0 ((supDist_le_of_mem hy).trans (by linarith))
      rw [h1, one_mul, Pi.sub_apply]
    · exact mul_nonneg (cut_nonneg _ _ _ _) (_root_.sq_nonneg _)
  have hbond : ∀ p ∈ bonds Λ,
      (if p.1.1 ∈ Q ∧ p.2.1 ∈ Q then cstar * ‖w' p.2 - w' p.1‖ ^ 2 else 0) -
        (if p.1.1 ∈ A ∧ p.2.1 ∈ A then
          1 / 4 * ‖w' p.2 - w' p.1‖ ^ 2 + 1 / (4 * r ^ 2) * ‖k p.1‖ ^ 2 + 1 / (4 * r ^ 2) * ‖k p.2‖ ^ 2 else 0) ≤
      ((S p.1 p.2 : ℂ) * (conj (mulc ψ k p.2 - mulc ψ k p.1) * (w' p.2 - w' p.1))).re := by
    intro p hp
    have hS := h.bond p hp
    have hS0 : 0 ≤ S p.1 p.2 := h.cs0.le.trans hS.1
    set δ : ℂ := w' p.2 - w' p.1 with hδ
    set m : ℂ := (k p.1 + k p.2) / 2 with hm
    have hkδ : k p.2 - k p.1 = δ := by
      simp only [hk, hδ, Pi.sub_apply]
      ring
    have e1 : mulc ψ k p.2 - mulc ψ k p.1 =
        (((ψ p.1 + ψ p.2) / 2 : ℝ) : ℂ) * δ + ((ψ p.2 - ψ p.1 : ℝ) : ℂ) * m := by
      simp only [mulc, hm, ← hkδ]
      push_cast
      ring
    have e2 : ((S p.1 p.2 : ℂ) * (conj (mulc ψ k p.2 - mulc ψ k p.1) * δ)).re =
        S p.1 p.2 * ((ψ p.1 + ψ p.2) / 2 * ‖δ‖ ^ 2) + S p.1 p.2 * ((ψ p.2 - ψ p.1) * (conj m * δ).re) := by
      rw [Complex.re_ofReal_mul, e1, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, add_mul,
        mul_assoc, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have : (conj δ * δ).re = ‖δ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [this]
      ring
    rw [e2]
    refine sub_le_sub ?_ (neg_le.1 ?_) |>.trans_eq (sub_neg_eq_add _ _)
    · split_ifs with hQQ
      · have h1 : ψ p.1 = 1 := cut_eq_one hr0 ((supDist_le_of_mem hQQ.1).trans (by linarith))
        have h2 : ψ p.2 = 1 := cut_eq_one hr0 ((supDist_le_of_mem hQQ.2).trans (by linarith))
        rw [h1, h2, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
        exact mul_le_mul_of_nonneg_right hS.1 (_root_.sq_nonneg _)
      · exact mul_nonneg hS0 (mul_nonneg (div_nonneg (add_nonneg (cut_nonneg _ _ _ _) (cut_nonneg _ _ _ _))
          (by norm_num)) (_root_.sq_nonneg _))
    by_cases heq : ψ p.2 = ψ p.1
    · rw [heq, sub_self, zero_mul, mul_zero]
      refine neg_nonpos.2 ?_
      split_ifs
      · positivity
      · exact le_rfl
    have hmem : p.1.1 ∈ A ∧ p.2.1 ∈ A := by
      have hd := abs_le.1 (dist_bond x hp)
      have h3 : ¬ ((supDist x.1 p.1.1 : ℝ) ≤ 2 * r ∧ (supDist x.1 p.2.1 : ℝ) ≤ 2 * r) := by
        rintro ⟨h1, h2⟩
        have e1 : ψ p.1 = 1 := cut_eq_one hr0 (h1.trans (by linarith))
        have e2 : ψ p.2 = 1 := cut_eq_one hr0 (h2.trans (by linarith))
        exact heq (e2.trans e1.symm)
      have h4 : (supDist x.1 p.1.1 : ℝ) < 3 * r ∨ (supDist x.1 p.2.1 : ℝ) < 3 * r := by
        by_cases h5 : ψ p.1 = 0
        · exact Or.inr (lt_of_cut_ne_zero hr0 fun h6 => heq (h6.trans h5.symm))
        · exact Or.inl (lt_of_cut_ne_zero hr0 h5)
      have h7 : r + 1 < (supDist x.1 p.1.1 : ℝ) ∧ r + 1 < (supDist x.1 p.2.1 : ℝ) + 1 - 1 + 0 ∨
          r < (supDist x.1 p.1.1 : ℝ) ∧ r < (supDist x.1 p.2.1 : ℝ) := by
        refine Or.inr ?_
        rcases not_and_or.1 h3 with h8 | h8
        · constructor <;> linarith [hd.1]
        · constructor <;> linarith [hd.2]
      have h9 : r < (supDist x.1 p.1.1 : ℝ) ∧ r < (supDist x.1 p.2.1 : ℝ) := by
        rcases h7 with h7 | h7
        · exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
        · exact h7
      have h10 : (supDist x.1 p.1.1 : ℝ) ≤ 4 * r ∧ (supDist x.1 p.2.1 : ℝ) ≤ 4 * r := by
        rcases h4 with h4 | h4
        · constructor <;> linarith [hd.2]
        · constructor <;> linarith [hd.1]
      refine ⟨?_, ?_⟩
      · exact Finset.mem_sdiff.2 ⟨mem_of_supDist_le h10.1, fun h => absurd (supDist_le_of_mem h) (not_le.2 h9.1)⟩
      · exact Finset.mem_sdiff.2 ⟨mem_of_supDist_le h10.2, fun h => absurd (supDist_le_of_mem h) (not_le.2 h9.2)⟩
    rw [ite_eq_left hmem]
    have h1 : |(ψ p.2 - ψ p.1) * (conj m * δ).re| ≤ 1 / r * (‖m‖ * ‖δ‖) := by
      rw [abs_mul]
      refine mul_le_mul (cut_lipschitz 3 hr0 x hp) ?_ (abs_nonneg _) (by positivity)
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]
    have h2 : ‖m‖ ≤ (‖k p.1‖ + ‖k p.2‖) / 2 := by
      rw [hm, norm_div, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
    have h3 : 1 / r * (‖m‖ * ‖δ‖) ≤
        1 / 2 * ‖δ‖ ^ 2 + 1 / (4 * r ^ 2) * ‖k p.1‖ ^ 2 + 1 / (4 * r ^ 2) * ‖k p.2‖ ^ 2 := by
      have h4 := two_mul_le_add_sq ((‖k p.1‖ + ‖k p.2‖) / (2 * r)) ‖δ‖
      have h5 : ((‖k p.1‖ + ‖k p.2‖) / (2 * r)) ^ 2 ≤
          1 / (2 * r ^ 2) * ‖k p.1‖ ^ 2 + 1 / (2 * r ^ 2) * ‖k p.2‖ ^ 2 := by
        rw [div_pow, ← mul_add, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (add_sq_le (a := ‖k p.1‖) (b := ‖k p.2‖))
          (show (0 : ℝ) ≤ 2 * r ^ 2 by positivity)]
      have h6 : 1 / r * (‖m‖ * ‖δ‖) ≤ (‖k p.1‖ + ‖k p.2‖) / (2 * r) * ‖δ‖ := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)).trans_eq ?_
        ring
      have e3 : 1 / (4 * r ^ 2) = 1 / 2 * (1 / (2 * r ^ 2)) := by ring
      rw [e3]
      nlinarith
    have h7 := mul_le_mul hS.2 (h1.trans h3) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h8 := neg_abs_le (S p.1 p.2 * ((ψ p.2 - ψ p.1) * (conj m * δ).re))
    rw [abs_mul (S p.1 p.2), abs_of_nonneg hS0] at h8
    have h9 : 0 ≤ 1 / (4 * r ^ 2) * ‖k p.1‖ ^ 2 := by positivity
    have h10 : 0 ≤ 1 / (4 * r ^ 2) * ‖k p.2‖ ^ 2 := by positivity
    linarith
  have hgrad : cstar * gradNormSqOn Q w' - (1 / 4 * gradNormSqOn A w' + 1 / (4 * r ^ 2) * (3 * siteNormSqOn A k) +
      1 / (4 * r ^ 2) * (3 * siteNormSqOn A k)) ≤ (star (mulc ψ k) ⬝ᵥ ((1 - cplx S) *ᵥ w')).re := by
    rw [walk_form h.walk, Complex.re_sum]
    refine le_trans ?_ (Finset.sum_le_sum hbond)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← gradNormSqOn_eq_bonds, ← gradNormSqOn_eq_bonds]
    refine sub_le_sub le_rfl (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (sum_bonds_fst_le A (fun y => ‖k y‖ ^ 2) fun y => _root_.sq_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left (sum_bonds_snd_le A (fun y => ‖k y‖ ^ 2) fun y => _root_.sq_nonneg _) (by positivity)
  have hk2 : siteNormSqOn A k ≤ (200000 * r) ^ 2 * gradNormSqOn A w' :=
    siteNormSqOn_le_of_nrm hu
  have h1 : 1 / (4 * r ^ 2) * (3 * siteNormSqOn A k) ≤ 30000000000 * gradNormSqOn A w' := by
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk2 (by norm_num : (0 : ℝ) ≤ 3))
      (show (0 : ℝ) ≤ 1 / (4 * r ^ 2) by positivity)
    refine h2.trans_eq ?_
    field_simp
    ring
  rw [hsplit]
  have h3 := mul_le_mul_of_nonneg_left hgrad (_root_.sq_nonneg J)
  have h4 := mul_le_mul_of_nonneg_left h1 (_root_.sq_nonneg J)
  have h5 := mul_nonneg (_root_.sq_nonneg J) hG
  nlinarith

end QD.M9Energy
